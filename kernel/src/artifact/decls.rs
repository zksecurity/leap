use super::InstalledRows;
use super::arena::{self, Encoder, Needs, Rows, Table};
use super::manifest::{Digest, Provenance};
use super::wire::{Reader, Row, SELF_SLOT, Writer, index32};
use crate::check::Result;
use crate::env::{Decl, Hints, Identity, Kind, NameKey, Rule};
use crate::parse::Input;
use crate::term::{Expr, NAT_LITERAL_NAMES, Name, STRING_LITERAL_NAMES, Univ};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Group {
    Single,
    Inductive,
    Unsafe,
    Partial,
    BootstrapInductive,
}

impl Group {
    fn of(kind: &Kind, unsafe_: bool, partial: bool) -> Self {
        match kind {
            Kind::Inductive { .. } => Self::Inductive,
            Kind::Definition { .. } if unsafe_ => Self::Unsafe,
            Kind::Definition { .. } if partial => Self::Partial,
            _ => Self::Single,
        }
    }

    fn read(reader: &mut Reader<'_>, provenance: Provenance) -> Result<Self> {
        match reader.byte()? {
            0 => Ok(Self::Single),
            1 => Ok(Self::Inductive),
            2 => Ok(Self::Unsafe),
            3 => Ok(Self::Partial),
            4 if provenance == Provenance::StockBootstrap => Ok(Self::BootstrapInductive),
            _ => Err("invalid kernel artifact declaration block".into()),
        }
    }
}

pub(super) fn write_block(
    input: &Input,
    names: &[Name],
    address: &Digest,
    encoder: &mut Encoder<'_>,
    directory: &mut Writer,
    payload: &mut Writer,
) -> Result<()> {
    let first = input.env.get(names[0])?;
    let group = if matches!(&first.kind, Kind::Axiom)
        && matches!(first.identity.as_deref(), Some(Identity::Inductive { unsafe_: true, .. }))
    {
        Group::BootstrapInductive
    } else {
        Group::of(&first.kind, first.unsafe_, first.partial)
    };
    directory.byte(group as u8);
    directory.count(names.len())?;
    directory.bytes.extend_from_slice(address);
    let mut earlier = FxHashMap::default();
    let mut i = 0;
    while i < names.len() {
        let name = names[i];
        let decl = input.env.get(name)?;
        let display = input.committed_display_name(name);
        check_relocation(input, display, name)?;
        directory.row(encoder.name(display)?);
        let parent = if matches!(decl.kind, Kind::Recursor { .. }) {
            let NameKey::Str(parent, _) = input.env.name_key(name) else {
                return Err("kernel artifact recursor has no generated name parent".into());
            };
            Some(
                *earlier
                    .get(parent)
                    .ok_or("kernel artifact recursor parent is outside its block")?,
            )
        } else {
            None
        };
        directory.flag(parent.is_some());
        if let Some(parent) = parent {
            directory.u32(index32(parent)?);
        }
        directory.count(decl.params.len())?;
        write_decl(encoder, payload, decl)?;
        earlier.insert(name, i);
        i += 1;
    }
    Ok(())
}

fn write_names(
    writer: &mut Writer,
    list: &[Name],
    encoder: &mut Encoder<'_>,
    declarations: bool,
) -> Result<()> {
    writer.count(list.len())?;
    let mut i = 0;
    while i < list.len() {
        let name = list[i];
        let row = if declarations {
            encoder.declaration(name)?
        } else {
            encoder.name(name)?
        };
        writer.row(row);
        i += 1;
    }
    Ok(())
}

pub(super) fn write_decl(
    encoder: &mut Encoder<'_>,
    writer: &mut Writer,
    decl: &Decl,
) -> Result<()> {
    writer.flag(decl.unsafe_);
    writer.flag(decl.partial);
    write_names(writer, &decl.params, encoder, false)?;
    writer.row(encoder.term(decl.ty)?);
    match &decl.kind {
        Kind::Axiom => writer.byte(0),
        Kind::Definition { value, hints } => {
            writer.byte(1);
            writer.row(encoder.term(*value)?);
            match hints {
                Hints::Opaque => writer.byte(0),
                Hints::Abbrev => writer.byte(1),
                Hints::Regular(priority) => {
                    writer.byte(2);
                    writer.u32(*priority);
                }
            }
        }
        Kind::Opaque => writer.byte(2),
        Kind::Inductive {
            params,
            indices,
            ctors,
            recursive,
            nested,
            all,
            result,
            index,
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
        } => {
            writer.byte(3);
            writer.count(*params)?;
            writer.count(*indices)?;
            write_names(writer, ctors, encoder, true)?;
            writer.flag(*recursive);
            writer.count(*nested)?;
            write_names(writer, all, encoder, true)?;
            writer.row(encoder.level(*result)?);
            writer.row(encoder.level(*index)?);
            writer.flag(*is_impredicative);
            writer.flag(*is_k);
            writer.flag(*has_projections);
            writer.flag(*has_eta);
            writer.flag(*has_large_elim);
        }
        Kind::Constructor {
            induct,
            params,
            fields,
        } => {
            writer.byte(4);
            writer.row(encoder.declaration(*induct)?);
            writer.count(*params)?;
            writer.count(*fields)?;
        }
        Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } => {
            writer.byte(5);
            writer.count(*params)?;
            writer.count(*indices)?;
            writer.count(*motives)?;
            writer.count(*minors)?;
            writer.flag(*k);
            writer.row(encoder.declaration(*induct)?);
            writer.count(rules.len())?;
            let mut i = 0;
            while i < rules.len() {
                let rule = &rules[i];
                writer.row(encoder.declaration(rule.ctor)?);
                writer.count(rule.nfields)?;
                writer.row(encoder.term(rule.rhs)?);
                i += 1;
            }
        }
        Kind::Quot(kind) => {
            writer.byte(6);
            writer.blob(kind.as_str().as_bytes())?;
        }
    }
    match decl.identity.as_deref() {
        None => writer.byte(0),
        Some(Identity::Body {
            value,
            theorem: false,
        }) => {
            writer.byte(1);
            writer.row(encoder.term(*value)?);
        }
        Some(Identity::Theorem { fingerprint }) => {
            writer.byte(2);
            writer.bytes.extend_from_slice(&fingerprint.to_le_bytes());
        }
        Some(Identity::Body { theorem: true, .. }) => {
            return Err("theorem is missing its structural fingerprint".into());
        }
        Some(Identity::Inductive {
            params,
            indices,
            ctors,
            all,
            nested,
            recursive,
            unsafe_,
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
        }) => {
            writer.byte(3);
            writer.count(*params)?;
            writer.count(*indices)?;
            write_names(writer, ctors, encoder, true)?;
            write_names(writer, all, encoder, true)?;
            writer.count(*nested)?;
            writer.flag(*recursive);
            writer.flag(*unsafe_);
            writer.flag(*is_impredicative);
            writer.flag(*is_k);
            writer.flag(*has_projections);
            writer.flag(*has_eta);
            writer.flag(*has_large_elim);
        }
        Some(Identity::Constructor {
            induct,
            params,
            fields,
            unsafe_,
        }) => {
            writer.byte(4);
            writer.row(encoder.declaration(*induct)?);
            writer.count(*params)?;
            writer.count(*fields)?;
            writer.flag(*unsafe_);
        }
    }
    Ok(())
}

pub(super) struct Directory {
    groups: Vec<Group>,
    sizes: Vec<usize>,
    pub(super) blocks: Vec<u32>,
    pub(super) arities: Vec<usize>,
    pub(super) addresses: Vec<(Digest, u32)>,
    display: Vec<Name>,
    generated: Vec<bool>,
}

pub(super) fn read_directory(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&InstalledRows],
    rows: &mut Rows,
    provenance: Provenance,
) -> Result<Directory> {
    let count = reader.count(37)?;
    let mut directory = Directory {
        groups: Vec::new(),
        sizes: Vec::new(),
        blocks: Vec::new(),
        arities: Vec::new(),
        addresses: Vec::new(),
        display: Vec::new(),
        generated: Vec::new(),
    };
    let mut reserved = FxHashSet::default();
    let mut block = 0;
    while block < count {
        block += 1;
        directory.read_block(
            input,
            reader,
            imported,
            rows,
            &mut reserved,
            index32(block)?,
            provenance,
        )?;
    }
    Ok(directory)
}

impl Directory {
    fn read_block(
        &mut self,
        input: &mut Input,
        reader: &mut Reader<'_>,
        imported: &[&InstalledRows],
        rows: &mut Rows,
        reserved: &mut FxHashSet<Name>,
        block: u32,
        provenance: Provenance,
    ) -> Result<()> {
        let group = Group::read(reader, provenance)?;
        let size = reader.count(13)?;
        if size == 0 || (group == Group::Single && size != 1) {
            return Err("incorrect kernel artifact block size".into());
        }
        let address: Digest = reader
            .bytes(32)?
            .try_into()
            .map_err(|_| "invalid kernel artifact block address")?;
        self.groups.push(group);
        self.sizes.push(size);
        let start = rows.declarations.len();
        let mut index = 0;
        while index < size {
            let display = arena::resolve(reader.row()?, rows, imported, Table::Names)?;
            if display == 0 || input.artifact_has_copy_component(display) {
                return Err("invalid kernel artifact display name".into());
            }
            index32(input.env.names().len())?;
            let generated = reader.flag()?;
            let name = if generated {
                let parent = reader.u32()? as usize;
                if parent >= index {
                    return Err("kernel artifact name parent must precede its child".into());
                }
                let actual_parent = rows.declarations[start + parent];
                let display_parent = self.display[start + parent];
                match input.env.name_key(display).clone() {
                    NameKey::Str(prefix, suffix) if prefix == display_parent => {
                        input.env.str_name(actual_parent, &suffix)
                    }
                    _ => {
                        return Err(
                            "kernel artifact generated name does not extend its parent".into()
                        );
                    }
                }
            } else {
                input.replay_declaration_name(display)
            };
            check_relocation(input, display, name)?;
            if input.env.decls().contains_key(&name) || !reserved.insert(name) {
                return Err("duplicate kernel artifact declaration".into());
            }
            rows.declarations.push(name);
            self.display.push(display);
            self.generated.push(generated);
            self.blocks.push(block);
            self.arities.push(reader.u32()? as usize);
            self.addresses.push((address, index32(index)?));
            index += 1;
        }
        Ok(())
    }
}

fn check_relocation(input: &Input, display: Name, name: Name) -> Result<()> {
    if name != display {
        let display = input.env.names()[display as usize].as_ref();
        if crate::builtins::fixed_artifact_name(display) {
            return Err(format!(
                "kernel artifact cannot relocate a reserved or builtin declaration '{display}'"
            ).into());
        }
    }
    Ok(())
}

struct BlockReader<'a> {
    imported: &'a [&'a InstalledRows],
    rows: &'a Rows,
    needs: &'a [Needs],
    directory: &'a Directory,
    block: u32,
}

impl BlockReader<'_> {
    fn decl(&self, row: Row, local_block: bool) -> Result<Name> {
        let name = arena::resolve(row, self.rows, self.imported, Table::Declarations)?;
        if row.slot == SELF_SLOT {
            let scope = self.block - u32::from(!local_block);
            if self.directory.blocks[row.index as usize] > scope {
                return Err("kernel artifact declaration uses a later block".into());
            }
        }
        Ok(name)
    }

    fn term(&self, input: &Input, row: Row, local_block: bool) -> Result<Expr> {
        let expr = arena::resolve(row, self.rows, self.imported, Table::Terms)?;
        if row.slot == SELF_SLOT {
            let need = self.needs[row.index as usize];
            let scope = self.block - u32::from(!local_block);
            if need.block > scope {
                return Err("kernel artifact term uses a later declaration block".into());
            }
            if need.nat {
                input.literal_dependencies(&NAT_LITERAL_NAMES)?;
            }
            if need.byte_array {
                input.literal_dependencies(&crate::term::BYTE_ARRAY_LITERAL_NAMES)?;
            }
            if need.string {
                input.literal_dependencies(&STRING_LITERAL_NAMES)?;
            }
        }
        let metadata = input.t.meta_at(expr);
        if metadata.free != 0 || metadata.loose() != 0 {
            return Err("kernel artifact declaration contains an unbound variable".into());
        }
        Ok(expr)
    }

    fn names(&self, reader: &mut Reader<'_>, declarations: bool) -> Result<Vec<Name>> {
        let count = reader.count(8)?;
        let mut names = Vec::new();
        let mut i = 0;
        while i < count {
            let row = reader.row()?;
            names.push(if declarations {
                self.decl(row, true)?
            } else {
                arena::resolve(row, self.rows, self.imported, Table::Names)?
            });
            i += 1;
        }
        Ok(names)
    }

    fn declaration(
        &self,
        input: &Input,
        reader: &mut Reader<'_>,
        group: Group,
        index: usize,
    ) -> Result<Decl> {
        let unsafe_ = reader.flag()?;
        let partial = reader.flag()?;
        if unsafe_ && partial {
            return Err("invalid kernel artifact safety flags".into());
        }
        let params = self.names(reader, false)?;
        if params.len() != self.directory.arities[index] || super::super::has_duplicates(&params) {
            return Err("invalid kernel artifact universe parameters".into());
        }
        let ty_ref = reader.row()?;
        let tag = reader.byte()?;
        if self.directory.generated[index] != (tag == 5) {
            return Err("kernel artifact name parent does not match its declaration kind".into());
        }
        let ty = self.term(
            input,
            ty_ref,
            (matches!(tag, 4 | 5) && group == Group::Inductive)
                || (tag == 0 && group == Group::BootstrapInductive),
        )?;
        let kind = match tag {
            0 => Kind::Axiom,
            1 => {
                let value = self.term(input, reader.row()?, unsafe_ || partial)?;
                let hints = match reader.byte()? {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    2 => Hints::Regular(reader.u32()?),
                    _ => return Err("invalid kernel artifact reducibility hint".into()),
                };
                Kind::Definition { value, hints }
            }
            2 => Kind::Opaque,
            3 => Kind::Inductive {
                params: reader.u32()? as usize,
                indices: reader.u32()? as usize,
                ctors: self.names(reader, true)?,
                recursive: reader.flag()?,
                nested: reader.u32()? as usize,
                all: self.names(reader, true)?,
                result: arena::resolve(reader.row()?, self.rows, self.imported, Table::Levels)?,
                index: arena::resolve(reader.row()?, self.rows, self.imported, Table::Levels)?,
                is_impredicative: reader.flag()?,
                is_k: reader.flag()?,
                has_projections: reader.flag()?,
                has_eta: reader.flag()?,
                has_large_elim: reader.flag()?,
            },
            4 => Kind::Constructor {
                induct: self.decl(reader.row()?, true)?,
                params: reader.u32()? as usize,
                fields: reader.u32()? as usize,
            },
            5 => {
                let params = reader.u32()? as usize;
                let indices = reader.u32()? as usize;
                let motives = reader.u32()? as usize;
                let minors = reader.u32()? as usize;
                let k = reader.flag()?;
                let induct = self.decl(reader.row()?, true)?;
                let count = reader.count(20)?;
                let mut rules = Vec::new();
                let mut i = 0;
                while i < count {
                    let ctor = self.decl(reader.row()?, true)?;
                    let nfields = reader.u32()? as usize;
                    let rhs = self.term(input, reader.row()?, true)?;
                    rules.push(Rule { ctor, nfields, rhs });
                    i += 1;
                }
                Kind::Recursor {
                    params,
                    indices,
                    motives,
                    minors,
                    rules,
                    k,
                    induct,
                }
            }
            6 => {
                let kind = reader.text()?;
                if !matches!(kind, "type" | "ctor" | "lift" | "ind") {
                    return Err("invalid kernel artifact quotient kind".into());
                }
                Kind::Quot(kind.into())
            }
            _ => return Err("invalid kernel artifact declaration kind".into()),
        };
        let identity = match reader.byte()? {
            0 => None,
            1 => Some(Identity::Body {
                value: self.term(input, reader.row()?, false)?,
                theorem: false,
            }),
            2 => {
                let bytes = reader
                    .bytes(16)?
                    .try_into()
                    .map_err(|_| "invalid kernel artifact theorem fingerprint")?;
                Some(Identity::Theorem {
                    fingerprint: u128::from_le_bytes(bytes),
                })
            }
            3 => Some(Identity::Inductive {
                params: reader.u32()? as usize,
                indices: reader.u32()? as usize,
                ctors: self.names(reader, true)?,
                all: self.names(reader, true)?,
                nested: reader.u32()? as usize,
                recursive: reader.flag()?,
                unsafe_: reader.flag()?,
                is_impredicative: reader.flag()?,
                is_k: reader.flag()?,
                has_projections: reader.flag()?,
                has_eta: reader.flag()?,
                has_large_elim: reader.flag()?,
            }),
            4 => Some(Identity::Constructor {
                induct: self.decl(reader.row()?, true)?,
                params: reader.u32()? as usize,
                fields: reader.u32()? as usize,
                unsafe_: reader.flag()?,
            }),
            _ => return Err("invalid kernel artifact declaration identity".into()),
        };
        let allowed = match (&kind, identity.as_ref()) {
            (
                Kind::Axiom,
                None | Some(Identity::Inductive { unsafe_: true, .. } | Identity::Constructor { unsafe_: true, .. }),
            ) if group == Group::BootstrapInductive => unsafe_ && !partial,
            (Kind::Axiom, None) => group == Group::Single && !partial,
            (Kind::Definition { .. }, None) => group == Group::of(&kind, unsafe_, partial),
            (Kind::Opaque, Some(Identity::Body { .. })) => group == Group::Single && !partial,
            (Kind::Opaque, Some(Identity::Theorem { .. })) => {
                group == Group::Single && !partial && !unsafe_
            }
            (
                Kind::Inductive {
                    recursive: k_rec,
                    is_impredicative: k_imp,
                    is_k: k_k,
                    has_projections: k_projs,
                    has_eta: k_eta,
                    has_large_elim: k_large,
                    ..
                },
                Some(Identity::Inductive {
                    recursive: i_rec,
                    is_impredicative: i_imp,
                    is_k: i_k,
                    has_projections: i_projs,
                    has_eta: i_eta,
                    has_large_elim: i_large,
                    ..
                }),
            ) => {
                group == Group::Inductive
                    && !partial
                    && k_rec == i_rec
                    && k_imp == i_imp
                    && k_k == i_k
                    && k_projs == i_projs
                    && k_eta == i_eta
                    && k_large == i_large
            }
            (Kind::Constructor { .. }, None | Some(Identity::Constructor { .. })) => {
                group == Group::Inductive && !partial
            }
            (Kind::Recursor { .. }, None) => group == Group::Inductive && !partial,
            (Kind::Quot(_), None) => group == Group::Single && !partial && !unsafe_,
            _ => false,
        };
        if !allowed {
            return Err("kernel artifact declaration doesn't match its block or identity".into());
        }
        if !valid_universes(input, &params, ty, &kind, identity.as_ref()) {
            return Err("kernel artifact declaration contains a foreign universe parameter".into());
        }
        Ok(Decl {
            name: self.rows.declarations[index],
            params,
            ty,
            kind,
            unsafe_,
            partial,
            identity: identity.map(|value| Arc::new(value)),
        })
    }
}

fn valid_universes(
    input: &Input,
    params: &[Name],
    ty: Expr,
    kind: &Kind,
    identity: Option<&Identity>,
) -> bool {
    let mut terms = vec![ty];
    let mut levels = Vec::new();
    match kind {
        Kind::Definition { value, .. } => terms.push(*value),
        Kind::Recursor { rules, .. } => {
            let mut i = 0;
            while i < rules.len() {
                terms.push(rules[i].rhs);
                i += 1;
            }
        }
        Kind::Inductive { result, index, .. } => levels.extend_from_slice(&[*result, *index]),
        _ => {}
    }
    if let Some(Identity::Body { value, .. }) = identity {
        terms.push(*value);
    }
    let mut visited = FxHashSet::default();
    while let Some(expr) = terms.pop() {
        if !input.t.polymorphic_at(expr) || !visited.insert(expr) {
            continue;
        }
        match input.t.view_node(expr) {
            crate::term::NodeView::Sort(level) => levels.push(level),
            crate::term::NodeView::Const(_, false) => {
                levels.extend_from_slice(&input.t.const_universe_args(expr));
            }
            crate::term::NodeView::App(a, b)
            | crate::term::NodeView::Lam(a, b)
            | crate::term::NodeView::Pi(a, b) => terms.extend_from_slice(&[a, b]),
            crate::term::NodeView::Let(a, b, c) => terms.extend_from_slice(&[a, b, c]),
            crate::term::NodeView::Proj(_, _, child) => terms.push(child),
            _ => {}
        }
    }
    let mut allowed = FxHashSet::default();
    let mut i = 0;
    while i < params.len() {
        allowed.insert(params[i]);
        i += 1;
    }
    let mut visited = FxHashSet::default();
    while let Some(level) = levels.pop() {
        if !visited.insert(level) {
            continue;
        }
        match input.t.u.levels[level as usize] {
            Univ::Param(name) if !allowed.contains(&name) => return false,
            Univ::Succ(child) => levels.push(child),
            Univ::Max(a, b) | Univ::IMax(a, b) => levels.extend_from_slice(&[a, b]),
            _ => {}
        }
    }
    true
}

pub(super) fn read_blocks(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&InstalledRows],
    rows: &Rows,
    directory: &Directory,
    needs: &[Needs],
) -> Result<()> {
    let mut index = 0;
    let mut block = 0;
    while block < directory.groups.len() {
        let group = directory.groups[block];
        let size = directory.sizes[block];
        let scope = BlockReader {
            imported,
            rows,
            needs,
            directory,
            block: index32(block + 1)?,
        };
        scope.read_block(input, reader, group, size, index)?;
        index += size;
        block += 1;
    }
    Ok(())
}

impl BlockReader<'_> {
    fn read_block(
        &self,
        input: &mut Input,
        reader: &mut Reader<'_>,
        group: Group,
        size: usize,
        start: usize,
    ) -> Result<()> {
        let mut declarations = Vec::new();
        let mut i = 0;
        while i < size {
            declarations.push(self.declaration(input, reader, group, start + i)?);
            i += 1;
        }
        if group == Group::Partial && input.has_partial_axioms() {
            // An imported unsafe axiom is forbidden in partial definitions. Recheck blocks
            // against this view before publishing records from an accepted section.
            let names: Vec<_> = declarations.iter().map(|d| d.name).collect();
            let definitions = declarations.into_iter().map(|d| {
                let Kind::Definition { value, .. } = d.kind else {
                    unreachable!("partial block member is a definition");
                };
                (d, value)
            }).collect();
            input.mutual_definitions(definitions)?;
            for (i, name) in names.into_iter().enumerate() {
                input.register_artifact_declaration(name, self.directory.display[start + i]);
            }
            return Ok(());
        }
        if group == Group::Inductive {
            if !matches!(declarations[0].kind, Kind::Inductive { .. }) {
                return Err("kernel artifact inductive block does not start with a former".into());
            }
            validate_inductive_links(input, &declarations)?;
        }
        if group == Group::BootstrapInductive
            && !matches!(declarations[0].identity.as_deref(), Some(Identity::Inductive { .. }))
        {
            return Err("kernel bootstrap inductive block does not start with a former".into());
        }
        if group == Group::Single && matches!(declarations[0].kind, Kind::Quot(_)) {
            crate::quotient::check_replayed(input, &declarations[0], self.directory.display[start])?;
        }
        input.count = input
            .count
            .checked_add(if matches!(group, Group::Inductive | Group::BootstrapInductive) { 1 } else { size })
            .ok_or("kernel artifact declaration count overflow")?;
        declarations.reverse();
        i = 0;
        while let Some(mut declaration) = declarations.pop() {
            let name = declaration.name;
            let display = self.directory.display[start + i];
            input.share_replayed_type(&mut declaration, display);
            input.insert_decl(declaration)?;
            input.register_artifact_declaration(name, display);
            i += 1;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum InductiveMember {
    Former(usize),
    Constructor(Name),
    Other,
}

impl InductiveMember {
    fn from_kind(kind: &Kind) -> Self {
        match kind {
            Kind::Inductive { params, .. } => Self::Former(*params),
            Kind::Constructor { induct, .. } => Self::Constructor(*induct),
            _ => Self::Other,
        }
    }
}

fn validate_inductive_links(input: &Input, declarations: &[Decl]) -> Result<()> {
    let mut local = FxHashMap::default();
    let mut listed_constructors = FxHashSet::default();
    let mut former_count = 0;
    let mut i = 0;
    while i < declarations.len() {
        let declaration = &declarations[i];
        local.insert(
            declaration.name,
            InductiveMember::from_kind(&declaration.kind),
        );
        if let Kind::Inductive { ctors, .. } = &declaration.kind {
            former_count += 1;
            add_constructors(ctors, &mut listed_constructors);
        }
        i += 1;
    }
    i = 0;
    while i < declarations.len() {
        let declaration = &declarations[i];
        match &declaration.kind {
            Kind::Inductive { all, ctors, .. } => {
                validate_family(&local, all, ctors, declaration.name, former_count)?;
            }
            Kind::Constructor { induct, params, .. } => {
                let former = local.get(induct).copied();
                if !listed_constructors.contains(&declaration.name)
                    || !matches!(former, Some(InductiveMember::Former(former_params)) if former_params == *params)
                {
                    return Err("kernel artifact constructor has no matching former".into());
                }
            }
            Kind::Recursor { induct, rules, .. } => {
                validate_rules(input, &local, *induct, rules)?;
            }
            _ => return Err("invalid member of kernel artifact inductive block".into()),
        }
        i += 1;
    }
    Ok(())
}

fn add_constructors(ctors: &[Name], listed: &mut FxHashSet<Name>) {
    let mut i = 0;
    while i < ctors.len() {
        listed.insert(ctors[i]);
        i += 1;
    }
}

fn validate_family(
    local: &FxHashMap<Name, InductiveMember>,
    all: &[Name],
    ctors: &[Name],
    name: Name,
    former_count: usize,
) -> Result<()> {
    if all.len() != former_count
        || super::super::has_duplicates(all)
        || super::super::has_duplicates(ctors)
    {
        return Err("invalid kernel artifact inductive family".into());
    }
    let mut i = 0;
    while i < all.len() {
        let former = local.get(&all[i]).copied();
        if !matches!(former, Some(InductiveMember::Former(_))) {
            return Err("kernel artifact family member is not a local former".into());
        }
        i += 1;
    }
    i = 0;
    while i < ctors.len() {
        let constructor = local.get(&ctors[i]).copied();
        if !matches!(constructor, Some(InductiveMember::Constructor(induct)) if induct == name) {
            return Err("kernel artifact constructor belongs to another former".into());
        }
        i += 1;
    }
    Ok(())
}

fn resolve_member(
    input: &Input,
    local: &FxHashMap<Name, InductiveMember>,
    name: Name,
) -> InductiveMember {
    if let Some(member) = local.get(&name).copied() {
        member
    } else if let Ok(declaration) = input.get_dependency(name) {
        InductiveMember::from_kind(&declaration.kind)
    } else {
        InductiveMember::Other
    }
}

fn validate_rules(
    input: &Input,
    local: &FxHashMap<Name, InductiveMember>,
    induct: Name,
    rules: &[Rule],
) -> Result<()> {
    if !matches!(
        resolve_member(input, local, induct),
        InductiveMember::Former(_)
    ) {
        return Err("kernel artifact recursor has no inductive former".into());
    }
    let mut i = 0;
    while i < rules.len() {
        if !matches!(resolve_member(input, local, rules[i].ctor), InductiveMember::Constructor(parent) if parent == induct)
        {
            return Err("kernel artifact recursor rule has no matching constructor".into());
        }
        i += 1;
    }
    Ok(())
}
