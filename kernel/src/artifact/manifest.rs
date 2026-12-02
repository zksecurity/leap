use super::{Input, Installed, Module};
use super::wire::{MAGIC, Reader, VERSION, Writer};
use crate::check::Result;
use rustc_hash::FxHashSet;
use std::sync::Arc;

pub type Digest = [u8; 32];

/// An exact direct import of a section.
#[derive(Clone, Copy)]
pub struct Import {
    pub module: u32,
    pub hash: Digest,
}

/// How the accepted submissions were obtained.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub enum Provenance {
    Source,
    StandIn,
    StockBootstrap,
}

pub(super) fn write(
    writer: &mut Writer,
    name: &str,
    toolchain: &Digest,
    provenance: Provenance,
    direct: &[Arc<Installed>],
    referenced: &[Arc<Installed>],
) -> Result<()> {
    writer.bytes.extend_from_slice(MAGIC);
    writer.u32(VERSION);
    writer.bytes.extend_from_slice(toolchain);
    writer.byte(match provenance {
        Provenance::Source => 0,
        Provenance::StandIn => 1,
        Provenance::StockBootstrap => 2,
    });
    writer.blob(name.as_bytes())?;
    write_imports(writer, direct)?;
    write_imports(writer, referenced)
}

fn write_imports(writer: &mut Writer, imports: &[Arc<Installed>]) -> Result<()> {
    writer.count(imports.len())?;
    let mut i = 0;
    while i < imports.len() {
        let import = imports[i].as_ref();
        writer.blob(import.name.as_bytes())?;
        writer.bytes.extend_from_slice(&import.hash);
        i += 1;
    }
    Ok(())
}

pub(super) fn read(
    reader: &mut Reader<'_>,
    module: &Module<'_>,
    direct: &[Arc<Installed>],
) -> Result<Provenance> {
    if reader.bytes(MAGIC.len())? != MAGIC || reader.u32()? != VERSION {
        return Err("unrecognized kernel artifact version".into());
    }
    if reader.bytes(32)? != module.toolchain.as_slice() {
        return Err("kernel artifact toolchain mismatch".into());
    }
    let provenance = match reader.byte()? {
        0 => Provenance::Source,
        1 => Provenance::StandIn,
        2 => Provenance::StockBootstrap,
        _ => return Err("invalid kernel artifact provenance".into()),
    };
    if reader.text()? != module.name {
        return Err("kernel artifact module name mismatch".into());
    }
    if reader.count(36)? != direct.len() {
        return Err("kernel artifact direct import count mismatch".into());
    }
    let mut i = 0;
    while i < direct.len() {
        let import = direct[i].as_ref();
        if reader.text()? != import.name.as_ref() || reader.bytes(32)? != import.hash.as_slice() {
            return Err("kernel artifact direct import identity or order mismatch".into());
        }
        i += 1;
    }
    Ok(provenance)
}

/// Resolve the section's sparse slots to the committed rows selected by its
/// direct imports. A direct digest binds that section's direct digests in turn.
pub(super) fn read_references(
    reader: &mut Reader<'_>,
    input: &Input,
    module: &Module<'_>,
) -> Result<Vec<Arc<Installed>>> {
    let count = reader.count(36)?;
    let mut references = Vec::with_capacity(count);
    let mut seen = FxHashSet::default();
    let mut i = 0;
    while i < count {
        let name = reader.text()?;
        let hash = reader.bytes(32)?;
        let dependency = input.native_module_index(name)
            .ok_or("kernel artifact reference module is not registered")?;
        if !input.artifact_imports(module.index, dependency) {
            return Err("kernel artifact reference module is outside its imports".into());
        }
        if !seen.insert(dependency) {
            return Err("kernel artifact reference module is repeated".into());
        }
        let artifact = input.views.artifacts.get(&dependency)
            .ok_or("kernel artifact reference module is not installed")?;
        if matches!(artifact.rows, super::InstalledRows::Deferred) {
            return Err("kernel artifact reference module is not materialized".into());
        }
        if artifact.toolchain != module.toolchain || hash != artifact.hash.as_slice() {
            return Err("kernel artifact reference import identity mismatch".into());
        }
        references.push(artifact.clone());
        i += 1;
    }
    Ok(references)
}
