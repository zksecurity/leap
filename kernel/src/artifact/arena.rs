use super::{Installed, InstalledRows, imported_declaration};
use super::manifest::Digest;
use super::wire::{Reader, Row, SELF_SLOT, Writer, index32};
use crate::check::Result;
use crate::env::NameKey;
use crate::parse::Input;
use crate::term::{Expr, Level, Name, Node, Univ, universe_args};
use num_bigint::BigUint;
use rustc_hash::FxHashMap;
use std::sync::Arc;

#[derive(Default)]
pub(super) struct Rows {
    pub(super) names: Vec<Name>,
    pub(super) levels: Vec<Level>,
    pub(super) level_parameters: Vec<bool>,
    pub(super) terms: Vec<Expr>,
    pub(super) declarations: Vec<Name>,
}

#[derive(Clone, Copy)]
pub(super) enum Table {
    Names,
    Levels,
    Terms,
    Declarations,
}

impl Rows {
    pub(super) fn table(&self, table: Table) -> &[u32] {
        match table {
            Table::Names => &self.names,
            Table::Levels => &self.levels,
            Table::Terms => &self.terms,
            Table::Declarations => &self.declarations,
        }
    }

    pub(super) fn level(&self, index: usize) -> Option<(Level, bool)> {
        Some((*self.levels.get(index)?, *self.level_parameters.get(index)?))
    }
}

/// Maps the declaration-rooted DAG to first-use row order. Equivalent term
/// nodes share a row even when the producer kept both source handles.
pub(super) struct Encoder<'a> {
    input: &'a Input,
    pub(super) rows: Rows,
    pub(super) declarations: FxHashMap<Name, Row>,
    module: u32,
    pub(super) imported: Vec<Arc<Installed>>,
    import_slots: FxHashMap<u32, u32>,
    addresses: Option<&'a FxHashMap<Name, (Digest, u32)>>,
    pub(super) referenced_addresses: Vec<(Digest, u32)>,
    name_ids: FxHashMap<Name, u32>,
    level_ids: FxHashMap<Level, u32>,
    term_ids: FxHashMap<Expr, u32>,
    term_keys: FxHashMap<Node, u32>,
    names: Writer,
    levels: Writer,
    terms: Writer,
}

impl<'a> Encoder<'a> {
    pub(super) fn new(
        input: &'a Input,
        declarations: FxHashMap<Name, Row>,
        module: u32,
    ) -> Self {
        Self {
            input,
            declarations,
            module,
            imported: Vec::new(),
            import_slots: FxHashMap::default(),
            addresses: None,
            referenced_addresses: Vec::new(),
            rows: Rows::default(),
            name_ids: FxHashMap::default(),
            level_ids: FxHashMap::default(),
            term_ids: FxHashMap::default(),
            term_keys: FxHashMap::default(),
            names: Writer::default(),
            levels: Writer::default(),
            terms: Writer::default(),
        }
    }

    pub(super) fn for_address(
        input: &'a Input,
        members: FxHashMap<Name, Row>,
        module: u32,
        addresses: &'a FxHashMap<Name, (Digest, u32)>,
    ) -> Self {
        let mut encoder = Self::new(input, members, module);
        encoder.addresses = Some(addresses);
        encoder
    }

    pub(super) fn declaration(&mut self, name: Name) -> Result<Row> {
        if let Some(&row) = self.declarations.get(&name) {
            return Ok(row);
        }
        let row = if let Some(addresses) = self.addresses {
            let address = if let Some(&address) = addresses.get(&name) {
                address
            } else {
                let (_, row, artifact) = imported_declaration(self.input, self.module, name)
                    .ok_or("declaration outside artifact imports")?;
                artifact.rows.address(row as usize)
                    .ok_or("declaration outside artifact imports")?
            };
            let row = Row {
                slot: 0,
                index: index32(self.referenced_addresses.len())?,
            };
            self.referenced_addresses.push(address);
            row
        } else {
            let (module, index, artifact) = imported_declaration(self.input, self.module, name)
                .ok_or("declaration outside artifact imports")?;
            let slot = if let Some(&slot) = self.import_slots.get(&module) {
                slot
            } else {
                let slot = index32(self.imported.len())?;
                self.import_slots.insert(module, slot);
                self.imported.push(artifact.clone());
                slot
            };
            Row { slot, index }
        };
        self.declarations.insert(name, row);
        Ok(row)
    }

    pub(super) fn name(&mut self, root: Name) -> Result<Row> {
        let mut name = root;
        let mut pending = Vec::new();
        while !self.name_ids.contains_key(&name) {
            pending.push(name);
            match self.input.env.name_key(name) {
                NameKey::Root => break,
                NameKey::Str(prefix, _) | NameKey::Num(prefix, _) => name = *prefix,
            }
        }
        while let Some(name) = pending.pop() {
            match self.input.env.name_key(name) {
                NameKey::Root => self.names.byte(0),
                NameKey::Str(prefix, part) => {
                    self.names.byte(1);
                    self.names.row(local(self.name_ids[prefix]));
                    self.names.blob(part.as_bytes())?;
                }
                NameKey::Num(prefix, part) => {
                    self.names.byte(2);
                    self.names.row(local(self.name_ids[prefix]));
                    write_nat(&mut self.names, part)?;
                }
            }
            let id = index32(self.rows.names.len())?;
            self.rows.names.push(name);
            self.name_ids.insert(name, id);
        }
        Ok(local(self.name_ids[&root]))
    }

    pub(super) fn level(&mut self, root: Level) -> Result<Row> {
        let mut pending = vec![(root, false)];
        while let Some((level, ready)) = pending.pop() {
            if self.level_ids.contains_key(&level) {
                continue;
            }
            let node = self.input.t.u.levels[level as usize];
            if !ready {
                pending.push((level, true));
                match node {
                    Univ::Succ(child) => pending.push((child, false)),
                    Univ::Max(left, right) | Univ::IMax(left, right) => {
                        pending.push((right, false));
                        pending.push((left, false));
                    }
                    Univ::Zero | Univ::Param(_) => {}
                }
                continue;
            }
            match node {
                Univ::Zero => self.levels.byte(0),
                Univ::Param(param) => {
                    let param = self.name(param)?;
                    self.levels.byte(1);
                    self.levels.row(param);
                }
                Univ::Succ(child) => {
                    self.levels.byte(2);
                    self.levels.row(local(self.level_ids[&child]));
                }
                Univ::Max(left, right) | Univ::IMax(left, right) => {
                    self.levels
                        .byte(if matches!(node, Univ::Max(..)) { 3 } else { 4 });
                    self.levels.row(local(self.level_ids[&left]));
                    self.levels.row(local(self.level_ids[&right]));
                }
            }
            let id = index32(self.rows.levels.len())?;
            let polymorphic = match node {
                Univ::Zero => false,
                Univ::Param(_) => true,
                Univ::Succ(child) => self.rows.level_parameters[self.level_ids[&child] as usize],
                Univ::Max(left, right) | Univ::IMax(left, right) => {
                    self.rows.level_parameters[self.level_ids[&left] as usize]
                        || self.rows.level_parameters[self.level_ids[&right] as usize]
                }
            };
            self.rows.level_parameters.push(polymorphic);
            self.rows.levels.push(level);
            self.level_ids.insert(level, id);
        }
        Ok(local(self.level_ids[&root]))
    }

    pub(super) fn term(&mut self, root: Expr) -> Result<Row> {
        let mut pending = vec![(root, false)];
        while let Some((expr, ready)) = pending.pop() {
            if self.term_ids.contains_key(&expr) {
                continue;
            }
            let view = self.input.t.view_node(expr);
            if !ready {
                pending.push((expr, true));
                match view {
                    crate::term::NodeView::App(a, b)
                    | crate::term::NodeView::Lam(a, b)
                    | crate::term::NodeView::Pi(a, b) => {
                        pending.push((b, false));
                        pending.push((a, false));
                    }
                    crate::term::NodeView::Let(a, b, c) => {
                        pending.push((c, false));
                        pending.push((b, false));
                        pending.push((a, false));
                    }
                    crate::term::NodeView::Proj(_, _, child) => pending.push((child, false)),
                    crate::term::NodeView::Bound(_)
                    | crate::term::NodeView::Sort(_)
                    | crate::term::NodeView::Const(..)
                    | crate::term::NodeView::Nat
                    | crate::term::NodeView::Str | crate::term::NodeView::ByteArray => {}
                    crate::term::NodeView::Free(_) => {
                        return Err("kernel artifact declaration reaches a free local".into());
                    }
                }
                continue;
            }
            let key = self.term_key(expr, view);
            let id = self.record_term(expr, key)?;
            self.term_ids.insert(expr, id);
        }
        Ok(local(self.term_ids[&root]))
    }

    fn record_term(&mut self, expr: Expr, key: Node) -> Result<u32> {
        if let Some(id) = self.term_keys.get(&key).copied() {
            return Ok(id);
        }
        let id = index32(self.rows.terms.len())?;
        self.write_term(&key)?;
        self.rows.terms.push(expr);
        self.term_keys.insert(key, id);
        Ok(id)
    }

    fn term_key(&self, expr: Expr, view: crate::term::NodeView) -> Node {
        let index = |expr| self.term_ids[&expr];
        match view {
            crate::term::NodeView::App(a, b) => Node::App(index(a), index(b)),
            crate::term::NodeView::Lam(a, b) => Node::Lam(index(a), index(b)),
            crate::term::NodeView::Pi(a, b) => Node::Pi(index(a), index(b)),
            crate::term::NodeView::Let(a, b, c) => Node::Let(index(a), index(b), index(c)),
            crate::term::NodeView::Proj(name, field, child) => Node::Proj(name, field, index(child)),
            _ => self.input.t.unpack(expr),
        }
    }

    fn write_term(&mut self, node: &Node) -> Result<()> {
        match node {
            Node::Bound(i) => {
                self.terms.byte(0);
                self.terms.u32(*i);
            }
            Node::Sort(level) => {
                let level = self.level(*level)?;
                self.terms.byte(1);
                self.terms.row(level);
            }
            Node::Const(name, levels) => {
                let name = self.declaration(*name)?;
                self.terms.byte(2);
                self.terms.row(name);
                self.terms.count(levels.len())?;
                let args = levels.as_slice();
                let mut i = 0;
                while i < args.len() {
                    let level = self.level(args[i])?;
                    self.terms.row(level);
                    i += 1;
                }
            }
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
                self.terms.byte(match node {
                    Node::App(..) => 3,
                    Node::Lam(..) => 4,
                    _ => 5,
                });
                self.terms.row(local(*a));
                self.terms.row(local(*b));
            }
            Node::Let(a, b, c) => {
                self.terms.byte(6);
                self.terms.row(local(*a));
                self.terms.row(local(*b));
                self.terms.row(local(*c));
            }
            Node::Proj(name, field, child) => {
                let name = self.declaration(*name)?;
                self.terms.byte(7);
                self.terms.row(name);
                self.terms.u32(*field);
                self.terms.row(local(*child));
            }
            Node::Nat(value) => {
                self.address_literal_support(&crate::term::NAT_LITERAL_NAMES)?;
                self.terms.byte(8);
                write_nat(&mut self.terms, value)?;
            }
            Node::ByteArray(value) => {
                self.address_literal_support(&crate::term::BYTE_ARRAY_LITERAL_NAMES)?;
                self.terms.byte(10);
                self.terms.blob(value.as_slice())?;
            }
            Node::Str(value) => {
                self.address_literal_support(&crate::term::STRING_LITERAL_NAMES)?;
                self.terms.byte(9);
                self.terms.blob(value.as_str().as_bytes())?;
            }
            Node::Free(_) => return Err("kernel artifact term contains a free local".into()),
        }
        Ok(())
    }

    fn address_literal_support(&mut self, names: &[&str]) -> Result<()> {
        if self.addresses.is_none() {
            return Ok(());
        }
        let mut i = 0;
        while i < names.len() {
            let id = *self.input.env.name_map().get(names[i]).ok_or("missing literal support for kernel artifact")?;
            self.declaration(id)?;
            i += 1;
        }
        Ok(())
    }

    pub(super) fn write_tables(&self, writer: &mut Writer) -> Result<()> {
        writer.count(self.rows.names.len())?;
        writer.bytes.extend_from_slice(&self.names.bytes);
        writer.count(self.rows.levels.len())?;
        writer.bytes.extend_from_slice(&self.levels.bytes);
        Ok(())
    }

    pub(super) fn write_terms(&self, writer: &mut Writer) -> Result<()> {
        writer.count(self.rows.terms.len())?;
        writer.bytes.extend_from_slice(&self.terms.bytes);
        Ok(())
    }
}

fn local(index: u32) -> Row {
    Row {
        slot: SELF_SLOT,
        index,
    }
}

fn write_nat(writer: &mut Writer, n: &BigUint) -> Result<()> {
    let words = n.to_u32_digits();
    writer.count(words.len())?;
    let mut i = 0;
    while i < words.len() {
        writer.u32(words[i]);
        i += 1;
    }
    Ok(())
}

fn read_nat(reader: &mut Reader<'_>) -> Result<BigUint> {
    let count = reader.count(4)?;
    let mut words = Vec::new();
    let mut i = 0;
    while i < count {
        words.push(reader.u32()?);
        i += 1;
    }
    if count != 0 && words[count - 1] == 0 {
        return Err("noncanonical natural literal in kernel artifact".into());
    }
    Ok(BigUint::new(words))
}

pub(super) fn resolve(
    row: Row,
    local: &Rows,
    imported: &[&InstalledRows],
    table: Table,
) -> Result<u32> {
    let index = row.index as usize;
    let selected = if row.slot == SELF_SLOT {
        local.table(table).get(index).copied()
    } else {
        imported_rows(row, imported)?.get(table, index)
    };
    selected.ok_or_else(|| "kernel artifact row out of bounds".into())
}

fn imported_rows<'a>(row: Row, imported: &[&'a InstalledRows]) -> Result<&'a InstalledRows> {
    imported
        .get(row.slot as usize)
        .copied()
        .ok_or_else(|| "kernel artifact import slot out of bounds".into())
}

fn read_level(
    reader: &mut Reader<'_>,
    rows: &Rows,
    imported: &[&InstalledRows],
) -> Result<(Level, bool)> {
    let row = reader.row()?;
    let index = row.index as usize;
    let selected = if row.slot == SELF_SLOT {
        rows.level(index)
    } else {
        imported_rows(row, imported)?.level(index)
    };
    selected.ok_or_else(|| "kernel artifact universe row out of bounds".into())
}

pub(super) fn read_tables(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&InstalledRows],
    rows: &mut Rows,
) -> Result<()> {
    let count = reader.count(1)?;
    let mut i = 0;
    while i < count {
        let tag = reader.byte()?;
        let name = match tag {
            0 => 0,
            1 | 2 => {
                let prefix = resolve(reader.row()?, rows, imported, Table::Names)?;
                index32(input.env.names().len())?;
                if tag == 1 {
                    input.env.str_name(prefix, reader.text()?)
                } else {
                    input.env.num_name(prefix, read_nat(reader)?)
                }
            }
            _ => return Err("invalid kernel artifact name tag".into()),
        };
        rows.names.push(name);
        i += 1;
    }
    let count = reader.count(1)?;
    i = 0;
    while i < count {
        let tag = reader.byte()?;
        let (node, polymorphic) = match tag {
            0 => (Univ::Zero, false),
            1 => (
                Univ::Param(resolve(reader.row()?, rows, imported, Table::Names)?),
                true,
            ),
            2 => {
                let (child, polymorphic) = read_level(reader, rows, imported)?;
                (Univ::Succ(child), polymorphic)
            }
            3 | 4 => {
                let (left, left_polymorphic) = read_level(reader, rows, imported)?;
                let (right, right_polymorphic) = read_level(reader, rows, imported)?;
                let node = if tag == 3 {
                    Univ::Max(left, right)
                } else {
                    Univ::IMax(left, right)
                };
                (node, left_polymorphic || right_polymorphic)
            }
            _ => return Err("invalid kernel artifact universe tag".into()),
        };
        let universe = &mut input.t.u;
        let id = crate::verified_level_store::intern(&mut universe.levels, &mut universe.map, node)
            .ok_or("invalid kernel artifact universe")?;
        rows.levels.push(id);
        rows.level_parameters.push(polymorphic);
        i += 1;
    }
    Ok(())
}

#[derive(Clone, Copy, Default)]
pub(super) struct Needs {
    /// The greatest local block required by this term, numbered from one.
    pub(super) block: u32,
    pub(super) nat: bool,
    pub(super) string: bool,
    pub(super) byte_array: bool,
}

impl Needs {
    fn merge(&mut self, other: Self) {
        self.block = self.block.max(other.block);
        self.nat |= other.nat;
        self.string |= other.string;
        self.byte_array |= other.byte_array;
    }
}

fn read_child(
    reader: &mut Reader<'_>,
    rows: &Rows,
    imported: &[&InstalledRows],
    needs: &[Needs],
    required: &mut Needs,
) -> Result<Expr> {
    let row = reader.row()?;
    let id = resolve(row, rows, imported, Table::Terms)?;
    if row.slot == SELF_SLOT {
        required.merge(needs[row.index as usize]);
    }
    Ok(id)
}

fn read_arguments(
    reader: &mut Reader<'_>,
    rows: &Rows,
    imported: &[&InstalledRows],
    arity: usize,
) -> Result<(Vec<Level>, bool)> {
    if reader.count(8)? != arity {
        return Err("kernel artifact universe arity mismatch".into());
    }
    let mut levels = Vec::new();
    let mut polymorphic = false;
    let mut i = 0;
    while i < arity {
        let (level, parameters) = read_level(reader, rows, imported)?;
        polymorphic |= parameters;
        levels.push(level);
        i += 1;
    }
    Ok((levels, polymorphic))
}

pub(super) fn read_terms(
    input: &mut Input,
    reader: &mut Reader<'_>,
    imported: &[&InstalledRows],
    rows: &mut Rows,
    declaration_blocks: &[u32],
    declaration_arities: &[usize],
) -> Result<(Vec<Needs>, Needs)> {
    let mut needs = Vec::new();
    let mut literals = Needs::default();
    let count = reader.count(1)?;
    let mut i = 0;
    while i < count {
        let tag = reader.byte()?;
        let mut required = Needs::default();
        let mut polymorphic = false;
        let node = match tag {
            0 => Node::Bound(reader.u32()?),
            1 => {
                let (level, parameters) = read_level(reader, rows, imported)?;
                polymorphic = parameters;
                Node::Sort(level)
            }
            2 => {
                let row = reader.row()?;
                let name = resolve(row, rows, imported, Table::Declarations)?;
                let arity = if row.slot == SELF_SLOT {
                    required.block = declaration_blocks[row.index as usize];
                    declaration_arities[row.index as usize]
                } else {
                    input.env.get(name)?.params.len()
                };
                let (levels, parameters) = read_arguments(reader, rows, imported, arity)?;
                polymorphic = parameters;
                Node::Const(name, universe_args(&levels))
            }
            3..=5 => {
                let left = read_child(reader, rows, imported, &needs, &mut required)?;
                let right = read_child(reader, rows, imported, &needs, &mut required)?;
                match tag {
                    3 => Node::App(left, right),
                    4 => Node::Lam(left, right),
                    _ => Node::Pi(left, right),
                }
            }
            6 => Node::Let(
                read_child(reader, rows, imported, &needs, &mut required)?,
                read_child(reader, rows, imported, &needs, &mut required)?,
                read_child(reader, rows, imported, &needs, &mut required)?,
            ),
            7 => {
                let row = reader.row()?;
                let name = resolve(row, rows, imported, Table::Declarations)?;
                let field = reader.u32()?;
                let child = read_child(reader, rows, imported, &needs, &mut required)?;
                if row.slot == SELF_SLOT {
                    required.block = required.block.max(declaration_blocks[row.index as usize]);
                }
                Node::Proj(name, field, child)
            }
            8 => {
                required.nat = true;
                literals.nat = true;
                Node::Nat(Arc::new(read_nat(reader)?))
            }
            9 => {
                required.string = true;
                literals.string = true;
                Node::Str(Arc::new(reader.text()?.into()))
            }
            10 => {
                required.byte_array = true;
                literals.byte_array = true;
                Node::ByteArray(Arc::new(reader.blob()?.to_vec()))
            }
            _ => return Err("invalid kernel artifact term tag".into()),
        };
        let id = input
            .t
            .scope
            .construct_artifact(node, polymorphic)
            .ok_or("invalid kernel artifact term")?;
        rows.terms.push(id);
        needs.push(required);
        i += 1;
    }
    Ok((needs, literals))
}
