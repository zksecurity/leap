//! A listing's terms against its kernel section's: the same but for what the kernel doesn't have, which is metadata, a
//! binder's name and kind, and whether a `let` is dependent.
use super::rows::ImportRows;
use super::{KernelSection, Names, Part, Row, Table, Term, Universe};
use crate::build::const_section::ConstSection;
use crate::env::{Const, Kind, Store};
use crate::expr::{E, Expr, ProjIndex};
use rustc_hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

/// The terms of a constant, as nodes or rows of the section that has it: its type, the value of a definition or an opaque
/// constant, and a recursor's rules, each its constructor's name and its right side.
#[derive(Debug)]
pub(crate) struct Terms<N> {
    pub(crate) ty: u32,
    pub(crate) value: Option<u32>,
    pub(crate) rules: Vec<(N, u32)>,
}

/// The modules a module's kernel section can refer to.
pub(crate) trait Imports {
    /// The rows of `module`, which is in the module's import closure, in the artifact it has there.
    fn rows(&mut self, module: &str) -> Result<Rc<ImportRows>, String>;
    /// The same of the module that is `module` in the build's order.
    fn rows_at(&mut self, module: u32) -> Result<Rc<ImportRows>, String>;
    /// The module's import closure in canonical order, as `rows_at` takes them.
    fn closure(&mut self) -> Vec<u32>;
    /// The modules that one of its import closure can refer to.
    fn of(&self, module: u32) -> Box<dyn Imports + '_>;
}

const NONE: u32 = u32::MAX;

/// The comparison of the terms of one module, which ends with its first difference. What was found the same is not looked at again: terms, universe levels and
/// constants, each by its pair. A node of the listing can stand for two terms of the kernel's, which differ in the module
/// a constant is of.
pub(super) struct Walk<'a, 's, F> {
    pub(super) listing: &'s ConstSection<'a>,
    pub(super) kernel: &'s KernelSection<'a>,
    pub(super) names: Names<'a>,
    /// The listing's names.
    pub(super) table: Table<F>,
    imports: &'s mut dyn Imports,
    /// The rows of the modules the kernel section refers to, as they are asked for.
    slots: Vec<Option<Rc<ImportRows>>>,
    /// By node, the first term it is the same as.
    first: Vec<u32>,
    others: FxHashSet<(u32, u32)>,
    /// The node under the metadata of each node that has some.
    bare: FxHashMap<u32, u32>,
    levels: FxHashSet<(u32, u32)>,
    constants: FxHashSet<(Row, u32)>,
    todo: Vec<(u32, u32)>,
}

impl<'a, 's, F: Fn(u32) -> (u32, Part<'a>)> Walk<'a, 's, F> {
    pub(super) fn new(listing: &'s ConstSection<'a>, kernel: &'s KernelSection<'a>, names: Names<'a>, table: Table<F>, imports: &'s mut dyn Imports) -> Self {
        Self {
            listing, kernel, names, table, imports, slots: vec![None; kernel.referenced.len()],
            first: vec![NONE; listing.non_proof_node_count()], others: FxHashSet::default(), bare: FxHashMap::default(),
            levels: FxHashSet::default(), constants: FxHashSet::default(), todo: Vec::new(),
        }
    }

    /// Which of the terms of the constant at `position` differs from those of the kernel's `row`, if one does; an error when the
    /// kernel's can't be read.
    pub(super) fn difference(&mut self, position: usize, row: u32) -> Result<Option<&'static str>, String> {
        let kernel = self.kernel;
        let (listed, recorded) = (self.listing.terms(position), &kernel.declared[row as usize].terms);
        if !self.same(listed.ty, recorded.ty)? { return Ok(Some("type")); }
        match (listed.value, recorded.value) {
            (None, None) => {}
            (Some(a), Some(b)) if self.same(a, b)? => {}
            _ => return Ok(Some("value")),
        }
        if listed.rules.len() != recorded.rules.len() { return Ok(Some("rule")); }
        for (&(name, a), &(row, b)) in listed.rules.iter().zip(&recorded.rules) {
            if !self.same_constant(name, row)? || !self.same(a, b)? { return Ok(Some("rule")); }
        }
        Ok(None)
    }

    /// The constants of imports the kernel's terms have, by the numbers of their names: the module and the row of each, none
    /// where there is more than one. A recursor's terms can have another one of a name than the module sees, as the kernel
    /// takes over an import's constructor's.
    pub(super) fn imported(&self) -> FxHashMap<u32, Option<(&'a str, u32)>> {
        let mut found = FxHashMap::default();
        for &(row, name) in &self.constants {
            if row.own().is_some() { continue; }
            let place = (self.kernel.referenced[row.slot as usize].0, row.index);
            found.entry(name).and_modify(|other| if *other != Some(place) { *other = None }).or_insert(Some(place));
        }
        found
    }

    /// The node `node` without the metadata on it; none when it, or the metadata, is among the nodes that end the listing,
    /// which only a theorem's proof has.
    fn bare(&mut self, node: u32) -> Option<u32> {
        let mut chain = smallvec::SmallVec::<[u32; 4]>::new();
        let mut at = node;
        let end = loop {
            if at as usize >= self.first.len() { return None; }
            let E::MData(_, inner) = self.listing.expr_view(at) else { break at };
            if let Some(&end) = self.bare.get(&at) { break end; }
            // A node is after those it has.
            if inner.0 >= at { return None; }
            chain.push(at);
            at = inner.0;
        };
        self.bare.extend(chain.into_iter().map(|at| (at, end)));
        Some(end)
    }

    /// Whether the listing's `node` is the kernel's `term`.
    pub(super) fn same(&mut self, node: u32, term: u32) -> Result<bool, String> {
        self.todo.clear();
        self.todo.push((node, term));
        while let Some((node, term)) = self.todo.pop() {
            let Some(node) = self.bare(node) else { return Ok(false) };
            let first = &mut self.first[node as usize];
            if *first == term { continue; }
            if *first == NONE { *first = term; } else if !self.others.insert((node, term)) { continue; }
            let kernel = self.kernel;
            let same = match (self.listing.expr_view(node), &kernel.terms[term as usize]) {
                (E::BVar(i), Term::Bound(j)) => i == *j,
                (E::Sort(a), Term::Sort(b)) => self.same_level(a.0, *b),
                (E::Const(name, levels), Term::Const(row, args)) => {
                    let (levels, args) = (self.listing.level_list(levels.0), &kernel.arguments[args.clone()]);
                    levels.len() == args.len() && levels.zip(args).all(|(a, &b)| self.same_level(a, b)) && self.same_constant(name.0, *row)?
                }
                (E::App(a, b), Term::App(c, d)) | (E::Lam(_, _, a, b), Term::Lam(c, d)) | (E::Pi(_, _, a, b), Term::Pi(c, d)) => {
                    self.todo.extend([(b.0, *d), (a.0, *c)]);
                    true
                }
                (E::Let(_, a, b, c, _), Term::Let(x, y, z)) => {
                    self.todo.extend([(c.0, *z), (b.0, *y), (a.0, *x)]);
                    true
                }
                (E::Proj(name, ProjIndex::Small(i), a), Term::Proj(row, j, b)) => {
                    self.todo.push((a.0, *b));
                    i == *j && self.same_constant(name.0, *row)?
                }
                (E::Nat(n), Term::Nat(digits)) => same_number(&n.to_le_bytes(), digits),
                (E::BigNat(n), Term::Nat(digits)) => same_number(self.listing.bignat(n), digits),
                (E::Str(s), Term::Str(bytes)) => self.listing.str_lit(s) == *bytes,
                _ => false,
            };
            if !same { return Ok(false); }
        }
        Ok(true)
    }

    fn same_level(&mut self, level: u32, universe: u32) -> bool {
        let mut todo = smallvec::SmallVec::<[(u32, u32); 8]>::new();
        todo.push((level, universe));
        while let Some((level, universe)) = todo.pop() {
            if !self.levels.insert((level, universe)) { continue; }
            use crate::level::LNode as L;
            match (self.listing.level_view(level), self.kernel.universes[universe as usize]) {
                (L::Zero, Universe::Zero) => {}
                (L::Param(a), Universe::Param(b)) if self.table.number(&mut self.names, a.0) == b => {}
                (L::Succ(a), Universe::Succ(b)) => todo.push((a.0, b)),
                (L::Max(a, b), Universe::Max(c, d)) | (L::IMax(a, b), Universe::IMax(c, d)) => todo.extend([(a.0, c), (b.0, d)]),
                _ => return false,
            }
        }
        true
    }

    /// Whether the listing's name `id` is that of the constant the kernel's `row` is of.
    fn same_constant(&mut self, id: u32, row: Row) -> Result<bool, String> {
        let name = self.table.number(&mut self.names, id);
        if self.constants.contains(&(row, name)) { return Ok(true); }
        let same = match row.own() {
            Some(i) => self.kernel.declared[i as usize].name == name,
            None => {
                let (module, hash) = self.kernel.referenced[row.slot as usize];
                let import = match &self.slots[row.slot as usize] {
                    Some(import) => import.clone(),
                    None => {
                        let import = self.imports.rows(module)?;
                        if import.kernel != *hash { return Err(format!("the kernel section refers to another kernel section of {module} than the build has")); }
                        self.slots[row.slot as usize] = Some(import.clone());
                        import
                    }
                };
                import.is(row.index, &self.names, name).ok_or_else(|| format!("the kernel section refers to row {} of {module}, which has no such row", row.index))?
            }
        };
        if same { self.constants.insert((row, name)); }
        Ok(same)
    }
}

/// Whether two numbers are the same, given by their bytes from the lowest.
fn same_number(a: &[u8], b: &[u8]) -> bool {
    let digits = |bytes: &[u8]| bytes.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1);
    a[..digits(a)] == b[..digits(b)]
}

/// Whether the terms of the listing's constant at `position`, but for a theorem's proof, have none of the nodes that end the
/// listing, which only a proof has: a partial artifact doesn't have them. Nor a node that is not after those it has.
pub(super) fn in_prefix(listing: &ConstSection<'_>, position: usize) -> bool {
    let Terms { ty, value, rules } = listing.terms(position);
    let mut todo: Vec<u32> = [ty].into_iter().chain(value).chain(rules.into_iter().map(|(_, side)| side)).collect();
    let mut seen = FxHashSet::default();
    while let Some(node) = todo.pop() {
        if node as usize >= listing.non_proof_node_count() { return false; }
        if !seen.insert(node) { continue; }
        let below = match listing.expr_view(node) {
            E::App(a, b) | E::Lam(_, _, a, b) | E::Pi(_, _, a, b) => smallvec::SmallVec::<[u32; 3]>::from_slice(&[a.0, b.0]),
            E::Let(_, a, b, c, _) => smallvec::smallvec![a.0, b.0, c.0],
            E::Proj(_, _, a) | E::MData(_, a) => smallvec::smallvec![a.0],
            _ => continue,
        };
        // A node is after those it has.
        if below.iter().any(|&child| child >= node) { return false; }
        todo.extend(below);
    }
    true
}

/// Which of the terms of two constants of `st`, of the same kind, differ but for what the kernel doesn't have, if one does. A
/// theorem's proof is not among them.
pub(super) fn different_terms(st: &Store, a: &Const, b: &Const) -> Option<&'static str> {
    let mut seen = FxHashSet::default();
    let mut same = |a: Expr, b: Expr| {
        let mut todo = vec![(a, b)];
        while let Some((mut a, mut b)) = todo.pop() {
            while let E::MData(_, inner) = st.ex.get(a) { a = inner; }
            while let E::MData(_, inner) = st.ex.get(b) { b = inner; }
            if a == b || !seen.insert((a, b)) { continue; }
            match (st.ex.get(a), st.ex.get(b)) {
                (E::App(a, b), E::App(c, d)) | (E::Lam(_, _, a, b), E::Lam(_, _, c, d)) | (E::Pi(_, _, a, b), E::Pi(_, _, c, d)) => todo.extend([(a, c), (b, d)]),
                (E::Let(_, a, b, c, _), E::Let(_, x, y, z, _)) => todo.extend([(a, x), (b, y), (c, z)]),
                (E::Proj(n, i, a), E::Proj(m, j, b)) if n == m && st.ex.proj_index_eq(i, j) => todo.push((a, b)),
                // Equal ones can be two, one of them decoded for good.
                (a, b) if st.same_leaf(a, b) => {}
                _ => return false,
            }
        }
        true
    };
    if !same(a.ty, b.ty) { return Some("type"); }
    match (&a.kind, &b.kind) {
        (Kind::Def { value: v, .. }, Kind::Def { value: w, .. }) | (Kind::Opaque { value: v, .. }, Kind::Opaque { value: w, .. }) => (!same(*v, *w)).then_some("value"),
        (Kind::Rec { rules: v, .. }, Kind::Rec { rules: w, .. }) => (!v.iter().zip(w).all(|(v, w)| same(v.rhs, w.rhs))).then_some("rule"),
        _ => None,
    }
}
