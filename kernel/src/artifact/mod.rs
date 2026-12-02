//! Kernel-owned committed module sections. A section is replayed over its
//! exact accepted import closure using the normal kernel stores.

mod arena;
mod decls;
mod io;
mod lazy;
mod manifest;
mod wire;

use self::arena::{Encoder, Rows, Table};
pub(crate) use self::io::{decode_bootstrap_registry, encode_bootstrap_registry};
pub use self::lazy::{LazyIndex, LazySectionSpec, build_index as build_lazy_index, load_index as load_lazy_index, section_references};
pub use self::manifest::{Digest, Import, Provenance};
use self::wire::{Reader, Row, Writer, index32};
use super::{Checkpoint, Input, ModuleIdentity};
use crate::check::Result;
use crate::storage::packed::MappedArtifactRows;
use crate::term::{NAT_LITERAL_NAMES, Name, STRING_LITERAL_NAMES};
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[cfg(test)]
use self::io::section_hash;

trait SectionHasher {
    fn hash(&self, bytes: &[u8]) -> Digest;
}

/// The native build's stable identity and resolved import plan for a module.
pub struct Module<'a> {
    pub index: u32,
    pub name: &'a str,
    pub toolchain: Digest,
    /// Direct imports in source order, including repeated occurrences.
    pub imports: &'a [Import],
    /// Imported partial definitions seen as unsafe axioms, by owner and structural display name.
    pub partial_axioms: &'a [(u32, Name)],
}

impl Module<'_> {
    fn resolve_imports(&self, input: &Input) -> Result<ResolvedImports> {
        ResolvedImports::new(input, self.index, self.toolchain, self.imports)
    }
}

/// The bytes and content hash of a committed kernel section.
pub struct Section {
    pub bytes: Vec<u8>,
    pub hash: Digest,
}

/// An entered native module, the toolchain it was entered with, and the enclosing checkpoint for its publication.
pub struct ModuleCheckpoint {
    module: Checkpoint,
    publication: Checkpoint,
    toolchain: Digest,
}

pub(super) struct Installed {
    name: Arc<str>,
    hash: Digest,
    toolchain: Digest,
    provenance: Provenance,
    direct: Vec<u32>,
    rows: InstalledRows,
}

impl Installed {
    pub(in crate::parse) fn is_deferred(&self) -> bool {
        matches!(self.rows, InstalledRows::Deferred)
    }
}

enum InstalledRows {
    Owned { rows: Rows, addresses: Vec<Address> },
    Mapped(MappedArtifactRows),
    /// Verified header, hash, direct/referenced imports, and declared names; terms and bodies replay on demand.
    Deferred,
}

impl InstalledRows {
    fn get(&self, table: Table, index: usize) -> Option<u32> {
        match self {
            Self::Owned { rows, .. } => rows.table(table).get(index).copied(),
            Self::Mapped(rows) => match table {
                Table::Names => rows.name(index),
                Table::Levels => rows.level(index).map(|(level, _)| level),
                Table::Terms => rows.term(index),
                Table::Declarations => rows.declaration(index),
            },
            Self::Deferred => None,
        }
    }

    fn level(&self, index: usize) -> Option<(u32, bool)> {
        match self {
            Self::Owned { rows, .. } => rows.level(index),
            Self::Mapped(rows) => rows.level(index),
            Self::Deferred => None,
        }
    }

    fn address(&self, index: usize) -> Option<Address> {
        match self {
            Self::Owned { addresses, .. } => addresses.get(index).copied(),
            Self::Mapped(rows) => rows.address(index),
            Self::Deferred => None,
        }
    }
}

struct ResolvedImports {
    modules: Vec<Arc<Installed>>,
    direct: Vec<u32>,
}

impl ResolvedImports {
    fn new(
        input: &Input,
        module: u32,
        toolchain: Digest,
        entries: &[Import],
    ) -> Result<Self> {
        let mut modules = Vec::with_capacity(entries.len());
        let mut direct = Vec::with_capacity(entries.len());
        let mut i = 0;
        while i < entries.len() {
            let entry = entries[i];
            if entry.module == module {
                return Err("kernel artifact manifest imports its own module".into());
            }
            modules.push(installed_import(input, entry, toolchain)?);
            direct.push(entry.module);
            i += 1;
        }
        Ok(Self { modules, direct })
    }
}

fn imported_declaration(
    input: &Input,
    importing: u32,
    name: Name,
) -> Option<(u32, u32, &Arc<Installed>)> {
    let identity = input.declaration_identity(name)?;
    let ModuleIdentity::Native(name_of_module) = identity.module else {
        return None;
    };
    let module = input.native_module_index(name_of_module)?;
    if !input.artifact_imports(importing, module) {
        return None;
    }
    let installed = input.views.artifacts.get(&module)?;
    let row = identity.row;
    if installed.rows.get(Table::Declarations, row as usize) != Some(name) {
        return None;
    }
    Some((module, row, installed))
}

fn installed_import(input: &Input, entry: Import, toolchain: Digest) -> Result<Arc<Installed>> {
    let artifact = input
        .views
        .artifacts
        .get(&entry.module)
        .ok_or("kernel artifact import is not installed")?;
    if artifact.hash != entry.hash || artifact.toolchain != toolchain {
        return Err("kernel artifact import identity mismatch".into());
    }
    Ok(artifact.clone())
}

impl Input {
    /// Enter a native module over the committed artifacts in its resolved import closure.
    pub fn begin_module_artifact(&mut self, module: &Module<'_>) -> Result<ModuleCheckpoint> {
        self.ensure_publishes()?;
        let imports = module.resolve_imports(self)?;
        self.open_module_artifact(module, &imports)
    }

    fn open_module_artifact(
        &mut self,
        module: &Module<'_>,
        imports: &ResolvedImports,
    ) -> Result<ModuleCheckpoint> {
        self.transaction_ready()?;
        if self.in_module() {
            return Err("kernel artifact entry requires no active module".into());
        }
        if self.native_module_name(module.index) != Some(module.name) {
            return Err("kernel artifact entry requires its registered module name".into());
        }
        if self.has_unowned_declarations() {
            return Err("kernel artifact input contains unowned declarations; import a bootstrap section first".into());
        }
        let publication = self.checkpoint()?;
        let module_checkpoint = match self.checkpoint() {
            Ok(checkpoint) => checkpoint,
            Err(error) => {
                self.rollback(publication)?;
                return Err(error);
            }
        };
        let checkpoint = ModuleCheckpoint {
            module: module_checkpoint,
            publication,
            toolchain: module.toolchain,
        };
        if let Err(error) = self.enter_module_view(module.index, module.name, &imports.direct, module.partial_axioms) {
            self.rollback_module_artifact(checkpoint)?;
            return Err(error);
        }
        Ok(checkpoint)
    }

    /// Discard an open native module and its enclosing transaction.
    pub fn rollback_module_artifact(&mut self, checkpoint: ModuleCheckpoint) -> Result<()> {
        self.rollback(checkpoint.module)?;
        self.rollback(checkpoint.publication)
    }

    fn commit_artifact_checkpoint(&mut self, checkpoint: Checkpoint) -> Result<()> {
        if let Err(error) = self.commit_checkpoint(&checkpoint) {
            self.rollback(checkpoint)?;
            return Err(error);
        }
        Ok(())
    }

    fn commit_hashed_artifact<H: SectionHasher>(
        &mut self,
        checkpoint: ModuleCheckpoint,
        module: &Module<'_>,
        provenance: Provenance,
        hasher: &H,
    ) -> Result<Section> {
        self.owns_checkpoint(&checkpoint.module)?;
        // A module without imports has no import whose toolchain pins its own: its section carries the one it was entered with.
        if module.toolchain != checkpoint.toolchain {
            self.rollback_module_artifact(checkpoint)?;
            return Err("kernel artifact toolchain differs from the entered module".into());
        }
        let imports = match self.artifact_commit_imports(module) {
            Ok(imports) => imports,
            Err(error) => {
                self.rollback_module_artifact(checkpoint)?;
                return Err(error);
            }
        };
        let blocks = std::mem::take(&mut self.views.installed_blocks);
        if let Err(error) = self.commit_artifact_checkpoint(checkpoint.module) {
            self.rollback(checkpoint.publication)?;
            return Err(error);
        }
        let (section, rows, addresses) =
            match encode(self, module, provenance, &imports, &blocks, hasher) {
                Ok(encoded) => encoded,
                Err(error) => {
                    self.rollback(checkpoint.publication)?;
                    return Err(error);
                }
            };
        self.views.artifacts.insert(
            module.index,
            Arc::new(Installed {
                name: Arc::from(module.name),
                hash: section.hash,
                toolchain: module.toolchain,
                provenance,
                direct: imports.direct,
                rows: InstalledRows::Owned { rows, addresses },
            }),
        );
        self.commit_artifact_checkpoint(checkpoint.publication)?;
        Ok(section)
    }

    fn artifact_commit_imports(&self, module: &Module<'_>) -> Result<ResolvedImports> {
        if !self.current_module_is(module.index)
            || self.native_module_name(module.index) != Some(module.name)
        {
            return Err("kernel artifact module differs from the entered module".into());
        }
        let imports = module.resolve_imports(self)?;
        if imports.direct != self.views.direct_imports {
            return Err("kernel artifact direct imports differ from the accepted module".into());
        }
        Ok(imports)
    }

    fn import_hashed_artifact<H: SectionHasher>(
        &mut self,
        module: &Module<'_>,
        bytes: &[u8],
        expected_hash: Digest,
        hasher: &H,
    ) -> Result<Provenance> {
        if hasher.hash(bytes) != expected_hash {
            return Err("kernel artifact section hash mismatch".into());
        }
        let imports = module.resolve_imports(self)?;
        let mut reader = Reader::new(bytes);
        let provenance = manifest::read(&mut reader, module, &imports.modules)?;
        let checkpoint = self.open_module_artifact(module, &imports)?;
        let result = replay(self, reader, module, provenance);
        let (rows, addresses) = match result {
            Ok(result) => result,
            Err(error) => {
                self.rollback_module_artifact(checkpoint)?;
                return Err(error);
            }
        };
        if let Err(error) = self.commit_artifact_checkpoint(checkpoint.module) {
            self.rollback(checkpoint.publication)?;
            return Err(error);
        }
        self.views.artifacts.insert(
            module.index,
            Arc::new(Installed {
                name: Arc::from(module.name),
                hash: expected_hash,
                toolchain: module.toolchain,
                provenance,
                direct: imports.direct,
                rows: InstalledRows::Owned { rows, addresses },
            }),
        );
        self.commit_artifact_checkpoint(checkpoint.publication)?;
        Ok(provenance)
    }

    /// Whether `module` is installed with materialized rows (not deferred).
    pub fn is_artifact_materialized(&self, module: u32) -> bool {
        match self.views.artifacts.get(&module) {
            Some(a) => !a.is_deferred(),
            None => false,
        }
    }

    pub(super) fn replay_deferred_hashed<H: SectionHasher>(
        &mut self,
        module: &Module<'_>,
        bytes: &[u8],
        expected_hash: Digest,
        hasher: &H,
    ) -> Result<Provenance> {
        self.transaction_ready()?;
        if !self.jobs.is_empty() || !self.pending.is_empty() {
            return Err("replaying a deferred artifact requires earlier checks to be finished".into());
        }
        if hasher.hash(bytes) != expected_hash {
            return Err("kernel artifact section hash mismatch".into());
        }
        let existing = self.views.artifacts.get(&module.index)
            .ok_or("deferred kernel artifact is not registered")?
            .clone();
        if existing.name.as_ref() != module.name
            || existing.hash != expected_hash
            || existing.toolchain != module.toolchain
        {
            return Err("deferred kernel artifact identity mismatch".into());
        }
        let imports = module.resolve_imports(self)?;
        if imports.direct != existing.direct {
            return Err("deferred kernel artifact direct imports mismatch".into());
        }
        if !existing.is_deferred() {
            return Ok(existing.provenance);
        }
        let mut reader = Reader::new(bytes);
        let provenance = manifest::read(&mut reader, module, &imports.modules)?;
        if provenance != existing.provenance {
            return Err("deferred kernel artifact provenance mismatch".into());
        }
        let checkpoint = self.checkpoint()?;
        let mut saved = self.suspend_active_view();
        let replay_res = self.replay_in_deferred_view(module, reader, provenance);
        self.leave_deferred_replay_view();
        let (rows, addresses) = match replay_res {
            Ok(res) => res,
            Err(error) => {
                self.rollback_suspended_view(checkpoint, saved)?;
                return Err(error);
            }
        };
        self.views.artifacts.insert(
            module.index,
            Arc::new(Installed {
                name: existing.name.clone(),
                hash: expected_hash,
                toolchain: module.toolchain,
                provenance,
                direct: imports.direct,
                rows: InstalledRows::Owned { rows, addresses },
            }),
        );
        if let Some(ref mut saved_view) = saved {
            if let Err(error) = self.resume_active_view(saved_view) {
                self.rollback_suspended_view(checkpoint, saved)?;
                return Err(error);
            }
        }
        if let Err(error) = self.commit_checkpoint(&checkpoint) {
            self.rollback_suspended_view(checkpoint, saved)?;
            return Err(error);
        }
        Ok(provenance)
    }

    fn replay_in_deferred_view(
        &mut self,
        module: &Module<'_>,
        reader: Reader<'_>,
        provenance: Provenance,
    ) -> Result<(Rows, Vec<Address>)> {
        self.enter_deferred_replay_view(module.index, module.partial_axioms)?;
        replay(self, reader, module, provenance)
    }
}

type Address = (Digest, u32);

fn append_references(
    block: &[Name],
    references: &mut FxHashMap<Name, Row>,
    names: &mut Vec<Name>,
) -> Result<()> {
    let mut i = 0;
    while i < block.len() {
        let name = block[i];
        references.insert(name, Row::local(names.len())?);
        names.push(name);
        i += 1;
    }
    Ok(())
}

fn append_addresses(
    block: &[Name],
    address: Digest,
    known: &mut FxHashMap<Name, Address>,
    addresses: &mut Vec<Address>,
) -> Result<()> {
    let mut row = 0;
    while row < block.len() {
        let member = (address, index32(row)?);
        known.insert(block[row], member);
        addresses.push(member);
        row += 1;
    }
    Ok(())
}

fn encode<H: SectionHasher>(
    input: &Input,
    module: &Module<'_>,
    provenance: Provenance,
    imports: &ResolvedImports,
    blocks: &[Vec<Name>],
    hasher: &H,
) -> Result<(Section, Rows, Vec<Address>)> {
    let mut references = FxHashMap::default();
    let mut known_addresses = FxHashMap::default();
    let mut names = Vec::new();
    let mut i = 0;
    while i < blocks.len() {
        append_references(&blocks[i], &mut references, &mut names)?;
        i += 1;
    }
    let mut encoder = Encoder::new(input, references, module.index);
    let mut directory = Writer::default();
    let mut payload = Writer::default();
    let mut addresses = Vec::new();
    directory.count(blocks.len())?;
    i = 0;
    while i < blocks.len() {
        let block = &blocks[i];
        let address = block_address(
            input,
            module,
            block,
            &known_addresses,
            hasher,
        )?;
        decls::write_block(
            input,
            block,
            &address,
            &mut encoder,
            &mut directory,
            &mut payload,
        )?;
        append_addresses(block, address, &mut known_addresses, &mut addresses)?;
        i += 1;
    }
    let mut writer = Writer::default();
    manifest::write(
        &mut writer,
        module.name,
        &module.toolchain,
        provenance,
        &imports.modules,
        &encoder.imported,
    )?;
    encoder.write_tables(&mut writer)?;
    writer.bytes.extend_from_slice(&directory.bytes);
    encoder.write_terms(&mut writer)?;
    writer.bytes.extend_from_slice(&payload.bytes);
    encoder.rows.declarations = names;
    let hash = hasher.hash(&writer.bytes);
    Ok((
        Section {
            bytes: writer.bytes,
            hash,
        },
        encoder.rows,
        addresses,
    ))
}

fn block_address<H: SectionHasher>(
    input: &Input,
    module: &Module<'_>,
    block: &[Name],
    known: &FxHashMap<Name, Address>,
    hasher: &H,
) -> Result<Digest> {
    let mut members = FxHashMap::default();
    let mut row = 0;
    while row < block.len() {
        members.insert(block[row], Row::local(row)?);
        row += 1;
    }
    let mut encoder = Encoder::for_address(input, members, module.index, known);
    let mut declarations = Writer::default();
    declarations.count(block.len())?;
    row = 0;
    while row < block.len() {
        let name = block[row];
        declarations.row(encoder.name(input.committed_display_name(name))?);
        decls::write_decl(&mut encoder, &mut declarations, input.env.get(name)?)?;
        row += 1;
    }
    let mut content = Writer::default();
    content
        .bytes
        .extend_from_slice(b"leap kernel declaration block v1");
    content.bytes.extend_from_slice(&module.toolchain);
    content.count(encoder.referenced_addresses.len())?;
    row = 0;
    while row < encoder.referenced_addresses.len() {
        let (digest, member) = &encoder.referenced_addresses[row];
        content.bytes.extend_from_slice(digest);
        content.u32(*member);
        row += 1;
    }
    encoder.write_tables(&mut content)?;
    encoder.write_terms(&mut content)?;
    content.bytes.extend_from_slice(&declarations.bytes);
    Ok(hasher.hash(&content.bytes))
}

fn replay(
    input: &mut Input,
    mut reader: Reader<'_>,
    module: &Module<'_>,
    provenance: Provenance,
) -> Result<(Rows, Vec<Address>)> {
    let imports = manifest::read_references(&mut reader, input, module)?;
    let mut imported = Vec::with_capacity(imports.len());
    let mut i = 0;
    while i < imports.len() {
        imported.push(&imports[i].rows);
        i += 1;
    }
    let mut rows = Rows::default();
    arena::read_tables(input, &mut reader, &imported, &mut rows)?;
    let directory = decls::read_directory(input, &mut reader, &imported, &mut rows, provenance)?;
    let (needs, literals) = arena::read_terms(
        input,
        &mut reader,
        &imported,
        &mut rows,
        &directory.blocks,
        &directory.arities,
    )?;
    decls::read_blocks(input, &mut reader, &imported, &rows, &directory, &needs)?;
    reader.end()?;
    // Later artifacts can share every row. Check literal support in the completed
    // view, including support declarations installed by this artifact.
    if literals.string {
        input.literal_dependencies(&STRING_LITERAL_NAMES)?;
    } else if literals.nat {
        input.literal_dependencies(&NAT_LITERAL_NAMES)?;
    }
    Ok((rows, directory.addresses))
}

#[cfg(test)]
mod tests;
