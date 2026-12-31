//! A module's constants as its artifact lists them against what its kernel section records of them.
//!
//! Importers and `#print axioms` go by the listing, and take each constant in it for what the kernel accepted. So the two
//! must have the same constants, each with the same kind, safety, universe parameters, structure, type, value and rules
//! ([`terms`]). A constant the kernel section has no row of must be the same as an import's ([`check`]). Of a theorem's proof
//! the kernel section, the import's for one without a row, has a fingerprint only, which must be that of the listed one
//! ([`proofs`]). It has each constant by its module, so where more than one import has a constant a proof names, it must be
//! that of the proof with one of them. A proof with more such constants than can be tried is counted, not refused.
//! The kernel records an unsafe or partial definition's value without having checked it.
mod proofs;
mod rows;
mod terms;

use super::worker::WireName;
use crate::artifact::{self, Hash, Hashed, Header, Section};
use crate::build::const_section::ConstSection;
use crate::env::{Const, Hints};
use crate::meta::Meta;
use rustc_hash::FxHashMap;
use proofs::{ById, Doubt, Nodes, Place};
use rows::Rows;
use terms::Walk;
use std::path::Path;
#[cfg(test)]
pub(crate) use rows::fixture as rows_fixture;
pub(crate) use rows::ImportRows;
pub(crate) use terms::{Imports, Terms};

/// A name's last component.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Part<'a> {
    Str(&'a str),
    Num(u64),
}

/// What is recorded of a constant but its terms. Names are numbers: of [`Names`] where two sections are compared, else the
/// elaborator's.
#[derive(Debug, PartialEq)]
pub(crate) struct Recorded {
    pub(crate) lparams: Vec<u32>,
    pub(crate) unsafe_: bool,
    pub(crate) kind: Kind,
}

#[derive(Debug, PartialEq)]
pub(crate) enum Kind {
    Axiom,
    Definition { partial: bool, hints: Hints },
    Theorem,
    Opaque,
    Quotient(u8),
    Inductive { params: u32, indices: u32, nested: u32, recursive: bool, flags: crate::env::InductFlags, all: Vec<u32>, constructors: Vec<u32> },
    Constructor { induct: u32, index: u32, params: u32, fields: u32 },
    Recursor { params: u32, indices: u32, motives: u32, minors: u32, k: bool, rules: Vec<(u32, u32)> },
}

impl Recorded {
    fn of(c: &Const) -> Self {
        use crate::env::Kind as K;
        let lparams = c.lparams.iter().map(|n| n.0).collect();
        let declaration = |n: crate::name::Name| n.0;
        let kind = match &c.kind {
            K::Axiom => Kind::Axiom,
            K::Def { partial, hints, .. } => Kind::Definition { partial: *partial, hints: *hints },
            K::Thm { .. } => Kind::Theorem,
            K::Opaque { .. } => Kind::Opaque,
            K::Quot(q) => Kind::Quotient(*q),
            K::Induct { nparams, nindices, all, ctors, is_rec, flags, nnested } => Kind::Inductive {
                params: *nparams, indices: *nindices, nested: *nnested, recursive: *is_rec, flags: *flags,
                all: all.iter().map(|&n| declaration(n)).collect(), constructors: ctors.iter().map(|&n| declaration(n)).collect(),
            },
            K::Ctor { induct, cidx, nparams, nfields } => Kind::Constructor { induct: declaration(*induct), index: *cidx, params: *nparams, fields: *nfields },
            K::Rec { nparams, nindices, nmotives, nminors, rules, k, .. } => Kind::Recursor {
                params: *nparams, indices: *nindices, motives: *nmotives, minors: *nminors, k: *k,
                rules: rules.iter().map(|r| (declaration(r.ctor), r.nfields)).collect(),
            },
        };
        Self { lparams, unsafe_: c.unsafe_, kind }
    }
}

/// Which name a [`Recorded`] has in a place.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Role {
    Parameter,
    Declaration,
}

/// A declaration of another module, whose name the kernel section doesn't have: a rule's constructor, which [`Walk`]
/// compares.
const IMPORTED: u32 = u32::MAX;
const NONE: u32 = u32::MAX;

/// The names of both sections under one numbering. 0 is the anonymous name.
struct Names<'a> {
    numbers: FxHashMap<(u32, Part<'a>), u32>,
    parts: Vec<(u32, Part<'a>)>,
}

/// The numbers of the names of one section's table, as they are asked for.
struct Table<F> {
    numbers: Vec<u32>,
    part: F,
}

impl<'a, F: Fn(u32) -> (u32, Part<'a>)> Table<F> {
    /// `part` gives a name's prefix, which is before it in the table, and its last component. Name 0 is the anonymous one.
    fn new(len: usize, part: F) -> Self {
        let mut numbers = vec![NONE; len.max(1)];
        numbers[0] = 0;
        Self { numbers, part }
    }

    fn number(&mut self, names: &mut Names<'a>, id: u32) -> u32 {
        let mut chain = smallvec::SmallVec::<[(u32, Part<'a>); 8]>::new();
        let mut at = id;
        while self.numbers[at as usize] == NONE {
            let (prefix, part) = (self.part)(at);
            chain.push((at, part));
            at = prefix;
        }
        let mut number = self.numbers[at as usize];
        while let Some((id, part)) = chain.pop() {
            number = names.number(number, part);
            self.numbers[id as usize] = number;
        }
        number
    }
}

impl<'a> Names<'a> {
    fn number(&mut self, prefix: u32, part: Part<'a>) -> u32 {
        let parts = &mut self.parts;
        *self.numbers.entry((prefix, part)).or_insert_with(|| {
            parts.push((prefix, part));
            parts.len() as u32 - 1
        })
    }

    fn display(&self, mut number: u32) -> String {
        let mut parts = Vec::new();
        while number != 0 {
            let (prefix, part) = self.parts[number as usize];
            parts.push(match part {
                Part::Str(s) => s.to_owned(),
                Part::Num(n) => n.to_string(),
            });
            number = prefix;
        }
        parts.reverse();
        parts.join(".")
    }
}

/// A kernel section's fields, as `kernel/src/artifact` writes them.
struct Reader<'a>(&'a [u8]);

/// A row of one of the section's own tables, or of the declarations of the module it refers to in `slot`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Row {
    slot: u32,
    index: u32,
}

impl Row {
    fn own(self) -> Option<u32> {
        (self.slot == u32::MAX).then_some(self.index)
    }
}

#[derive(Clone, Copy)]
enum Universe {
    Zero,
    /// A name's number.
    Param(u32),
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
}

enum Term<'a> {
    Bound(u32),
    Sort(u32),
    /// With its universe levels, among [`KernelSection::arguments`].
    Const(Row, std::ops::Range<usize>),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32, bool),
    Proj(Row, u32, u32),
    /// Its digits, from the lowest.
    Nat(&'a [u8]),
    Str(&'a [u8]),
    ByteArray(&'a [u8]),
}

struct Declared {
    name: u32,
    recorded: Recorded,
    terms: Terms<Row>,
    /// A theorem's proof, by its fingerprint.
    proof: Option<u128>,
}

/// A kernel section, its names as numbers. Each term and level is after those it has, and every row of a table of the
/// section, and every slot, is one it has. The row of a slot is looked up where [`Walk`] compares its constant; that of a
/// recursor's inductive type, which a nested recursor can have of an import, is not.
struct KernelSection<'a> {
    /// The module it is of.
    module: &'a str,
    /// The modules whose declarations it refers to, each with the hash of its kernel section.
    referenced: Vec<(&'a str, &'a Hash)>,
    universes: Vec<Universe>,
    arguments: Vec<u32>,
    terms: Vec<Term<'a>>,
    declared: Vec<Declared>,
}

const CUT: &str = "a kernel section that ends early";
const LAYOUT: &str = "a kernel section of another layout";

impl<'a> Reader<'a> {
    fn bytes(&mut self, len: usize) -> Result<&'a [u8], String> {
        let (field, rest) = self.0.split_at_checked(len).ok_or(CUT)?;
        self.0 = rest;
        Ok(field)
    }
    fn byte(&mut self) -> Result<u8, String> {
        Ok(self.bytes(1)?[0])
    }
    fn flag(&mut self) -> Result<bool, String> {
        match self.byte()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(LAYOUT.into()),
        }
    }
    fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(self.bytes(4)?.try_into().expect("four bytes")))
    }
    fn blob(&mut self) -> Result<&'a [u8], String> {
        let len = self.u32()? as usize;
        self.bytes(len)
    }
    fn row(&mut self) -> Result<Row, String> {
        Ok(Row { slot: self.u32()?, index: self.u32()? })
    }
    fn rows(&mut self) -> Result<Vec<Row>, String> {
        (0..self.u32()?).map(|_| self.row()).collect()
    }
    /// The section's own row, below `len`.
    fn own(&mut self, len: usize) -> Result<u32, String> {
        self.row()?.own().filter(|&i| (i as usize) < len).ok_or_else(|| LAYOUT.into())
    }

    fn name(&mut self, before: usize) -> Result<(u32, Part<'a>), String> {
        let tag = self.byte()?;
        if tag == 0 && before == 0 { return Ok((0, Part::Num(0))); }
        let prefix = self.own(before)?;
        let part = match tag {
            1 => Part::Str(std::str::from_utf8(self.blob()?).map_err(|_| LAYOUT)?),
            2 => {
                let words = self.u32()?;
                if words > 2 { return Err("a kernel section with a name component above 64 bits".into()); }
                let mut value = 0;
                for i in 0..words { value |= u64::from(self.u32()?) << (32 * i); }
                Part::Num(value)
            }
            _ => return Err(LAYOUT.into()),
        };
        Ok((prefix, part))
    }

    /// The universe level after `before` others, over the names `name` numbers.
    fn universe(&mut self, before: usize, name: impl FnOnce(&mut Self) -> Result<u32, String>) -> Result<Universe, String> {
        Ok(match self.byte()? {
            0 => Universe::Zero,
            1 => Universe::Param(name(self)?),
            2 => Universe::Succ(self.own(before)?),
            3 => Universe::Max(self.own(before)?, self.own(before)?),
            4 => Universe::IMax(self.own(before)?, self.own(before)?),
            _ => return Err(LAYOUT.into()),
        })
    }

    /// The term after `before` others, in a section of `names` names and `universes` levels.
    fn term(&mut self, before: usize, names: usize, universes: usize, arguments: &mut Vec<u32>, declaration: impl Fn(Row) -> Result<Row, String>) -> Result<Term<'a>, String> {
        Ok(match self.byte()? {
            0 => Term::Bound(self.u32()?),
            1 => Term::Sort(self.own(universes)?),
            2 => {
                let constant = declaration(self.row()?)?;
                let start = arguments.len();
                for _ in 0..self.u32()? { arguments.push(self.own(universes)?); }
                Term::Const(constant, start..arguments.len())
            }
            3 => Term::App(self.own(before)?, self.own(before)?),
            4 => {
                let (a, b) = (self.own(before)?, self.own(before)?);
                self.own(names)?;
                self.byte()?;
                Term::Lam(a, b)
            }
            5 => {
                let (a, b) = (self.own(before)?, self.own(before)?);
                self.own(names)?;
                self.byte()?;
                Term::Pi(a, b)
            }
            6 => {
                let (a, b, c) = (self.own(before)?, self.own(before)?, self.own(before)?);
                self.own(names)?;
                let nd = self.flag()?;
                Term::Let(a, b, c, nd)
            }
            7 => Term::Proj(declaration(self.row()?)?, self.u32()?, self.own(before)?),
            8 => {
                let digits = self.u32()? as usize;
                Term::Nat(self.bytes(digits.checked_mul(4).ok_or(CUT)?)?)
            }
            9 => Term::Str(self.blob()?),
            10 => Term::ByteArray(self.blob()?),
            _ => return Err(LAYOUT.into()),
        })
    }
}

/// The kernel section `bytes`.
fn read<'a>(bytes: &'a [u8], names: &mut Names<'a>) -> Result<KernelSection<'a>, String> {
    let mut r = Reader(bytes);
    if r.bytes(19)? != b"leap-kernel-section" || r.u32()? != 5 { return Err(LAYOUT.into()); }
    r.bytes(32 + 1)?;
    let module = std::str::from_utf8(r.blob()?).map_err(|_| LAYOUT)?;
    let mut referenced = Vec::new();
    for direct in [true, false] {
        for _ in 0..r.u32()? {
            let module = std::str::from_utf8(r.blob()?).map_err(|_| LAYOUT)?;
            let hash = r.bytes(32)?.try_into().expect("a hash's bytes");
            if !direct { referenced.push((module, hash)); }
        }
    }
    let mut parts = Vec::new();
    for i in 0..r.u32()? as usize { parts.push(r.name(i)?); }
    let len = parts.len();
    let mut table = Table::new(len, |id| parts[id as usize]);
    let mut universes = Vec::new();
    for i in 0..r.u32()? as usize {
        universes.push(r.universe(i, |r| Ok(table.number(names, r.own(len)?)))?);
    }
    let mut declared = Vec::new();
    for _ in 0..r.u32()? {
        r.byte()?;
        let members = r.u32()?;
        r.bytes(32)?;
        for _ in 0..members {
            let name = r.own(len)?;
            let name = table.number(names, name);
            if r.flag()? { r.u32()?; }
            declared.push((name, r.u32()?));
        }
    }
    let present = |row: Row| match row.own() {
        Some(i) if i as usize >= declared.len() => Err(LAYOUT.to_owned()),
        None if row.slot as usize >= referenced.len() => Err(LAYOUT.to_owned()),
        _ => Ok(row),
    };
    let (mut terms, mut arguments) = (Vec::new(), Vec::new());
    for i in 0..r.u32()? as usize { terms.push(r.term(i, len, universes.len(), &mut arguments, present)?); }
    let declaration = |row: Row| row.own().and_then(|i| declared.get(i as usize)).map(|&(name, _)| name).ok_or_else(|| LAYOUT.to_owned());
    let mut position = FxHashMap::default();
    let mut out = Vec::with_capacity(declared.len());
    for &(name, arity) in &declared {
        let unsafe_ = r.flag()?;
        let partial = r.flag()?;
        let mut lparams = Vec::new();
        for _ in 0..r.u32()? {
            let id = r.own(len)?;
            lparams.push(table.number(names, id));
        }
        if lparams.len() != arity as usize { return Err(LAYOUT.into()); }
        let mut own = Terms { ty: r.own(terms.len())?, value: None, rules: Vec::new() };
        let kind = match r.byte()? {
            0 => Kind::Axiom,
            1 => {
                own.value = Some(r.own(terms.len())?);
                let hints = match r.byte()? {
                    0 => Hints::Opaque,
                    1 => Hints::Abbrev,
                    2 => Hints::Regular(r.u32()?),
                    _ => return Err(LAYOUT.into()),
                };
                Kind::Definition { partial, hints }
            }
            2 => Kind::Opaque,
            3 => {
                let (params, indices) = (r.u32()?, r.u32()?);
                let constructors = r.rows()?.into_iter().map(declaration).collect::<Result<Vec<_>, _>>()?;
                let (recursive, nested) = (r.flag()?, r.u32()?);
                let all = r.rows()?.into_iter().map(declaration).collect::<Result<Vec<_>, _>>()?;
                for _sort_then_index in 0..2 { r.own(universes.len())?; }
                let flags = crate::env::InductFlags {
                    is_impredicative: r.flag()?,
                    is_k: r.flag()?,
                    has_projections: r.flag()?,
                    has_eta: r.flag()?,
                    has_large_elim: r.flag()?,
                };
                for (i, &c) in constructors.iter().enumerate() { position.insert(c, i as u32); }
                Kind::Inductive { params, indices, nested, recursive, flags, all, constructors }
            }
            4 => {
                let induct = declaration(r.row()?)?;
                let index = *position.get(&name).ok_or("a constructor no inductive type of the kernel section has")?;
                Kind::Constructor { induct, index, params: r.u32()?, fields: r.u32()? }
            }
            5 => {
                let (params, indices, motives, minors) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                let k = r.flag()?;
                present(r.row()?)?;
                let mut rules = Vec::new();
                for _ in 0..r.u32()? {
                    let constructor = present(r.row()?)?;
                    rules.push((if constructor.own().is_some() { declaration(constructor)? } else { IMPORTED }, r.u32()?));
                    own.rules.push((constructor, r.own(terms.len())?));
                }
                Kind::Recursor { params, indices, motives, minors, k, rules }
            }
            6 => Kind::Quotient(match r.blob()? {
                b"type" => 0,
                b"ctor" => 1,
                b"lift" => 2,
                b"ind" => 3,
                _ => return Err(LAYOUT.into()),
            }),
            _ => return Err(LAYOUT.into()),
        };
        let mut proof = None;
        // An opaque constant's body, a theorem's fingerprint, or an inductive type's or constructor's data as declared.
        let kind = match (r.byte()?, kind) {
            (0, kind) if !matches!(kind, Kind::Opaque | Kind::Inductive { .. }) => kind,
            (1, Kind::Opaque) => {
                own.value = Some(r.own(terms.len())?);
                Kind::Opaque
            }
            (2, Kind::Opaque) => {
                proof = Some(u128::from_le_bytes(r.bytes(16)?.try_into().expect("sixteen bytes")));
                Kind::Theorem
            }
            (3, kind @ Kind::Inductive { .. }) => {
                r.bytes(8)?;
                for _constructors_then_all in 0..2 { for row in r.rows()? { declaration(row)?; } }
                r.bytes(11)?;
                kind
            }
            (4, kind @ Kind::Constructor { .. }) => {
                declaration(r.row()?)?;
                r.bytes(9)?;
                kind
            }
            _ => return Err(LAYOUT.into()),
        };
        if partial && !matches!(kind, Kind::Definition { .. }) { return Err(LAYOUT.into()); }
        out.push(Declared { name, recorded: Recorded { lparams, unsafe_, kind }, terms: own, proof });
    }
    if !r.0.is_empty() { return Err("bytes after a kernel section".into()); }
    Ok(KernelSection { module, referenced, universes, arguments, terms, declared: out })
}

/// A module's Constants section with the Kernel section that records the same constants, as [`check`] found them.
pub(crate) struct Checked<'a> {
    constants: &'a [u8],
    kernel: &'a [u8],
    rows: Vec<u8>,
    pub(crate) compared: Compared,
}

/// How many constants a module lists that its kernel section records, and that an import has. How many proofs are the
/// kernel's, an import's for a constant without a row; how many of those name a constant more than one import has, by one of
/// them; and how many have so many of such that it is not known whether they are the kernel's.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Compared {
    pub(crate) recorded: usize,
    pub(crate) imported: usize,
    pub(crate) proofs: usize,
    pub(crate) chosen: usize,
    pub(crate) ambiguous: usize,
}

impl Compared {
    /// Count a proof; whether it can be the kernel's.
    fn count(&mut self, verdict: Verdict) -> bool {
        match verdict {
            Verdict::Same { chosen } => {
                self.proofs += 1;
                self.chosen += usize::from(chosen);
            }
            Verdict::Unknown => self.ambiguous += 1,
            Verdict::Other => return false,
        }
        true
    }

    /// As a module's row in `status.jsonl` has it.
    pub(crate) fn json(&self) -> serde_json::Value {
        serde_json::json!({"recorded": self.recorded, "imported": self.imported, "proofs": self.proofs, "proofsByChoice": self.chosen, "ambiguousProofs": self.ambiguous})
    }
}

/// Store a module's artifact of `header` over `imports` in `dir`, as [`artifact::store_raw`] does: its Constants and Kernel
/// sections `checked`, the first with its BLAKE3 when the caller has it, its Rows section made of them, and its other
/// sections with theirs.
pub(crate) fn store_module(dir: &Path, header: &Header, imports: &artifact::Imports, checked: &Checked<'_>, constants: Option<&Hashed<'_>>,
    others: &[(Section, &[u8], Option<Hash>)]) -> std::io::Result<Hash> {
    assert!(others.iter().all(|&(section, _, _)| !matches!(section, Section::Constants | Section::Kernel | Section::Rows)), "a module's checked sections come as one");
    let mut sections = vec![(Section::Constants, checked.constants, constants.map(|h| h.of_these(checked.constants))), (Section::Kernel, checked.kernel, None), (Section::Rows, &checked.rows, None)];
    sections.extend_from_slice(others);
    artifact::store_raw(dir, header, imports, &sections)
}

/// Store an artifact of any sections, over the import closure `closure` in any order, for the tests of its readers.
#[cfg(test)]
pub(crate) fn store_for_test(dir: &Path, header: &Header, closure: &[artifact::Import], sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
    let closure = closure.iter().map(|i| artifact::ImportRef { module: &i.module, hash: i.hash, stand_in: i.stand_in }).collect();
    artifact::store_raw(dir, header, &artifact::Imports::over_unsorted(&header.direct, closure), &sections.iter().map(|&(s, b)| (s, b, None)).collect::<Vec<_>>())
}

/// The constants section `constants` and the kernel section `kernel` of module `m`, which is `module`, as a pair to store,
/// once each constant listed has a row that records the same ([`compare`]), or is an import's.
///
/// The kernel section has no row of a constant the module took from an import, or declared as an import had. The import's
/// must be recorded the same, and either be the same as the listed one, type and value compared, but for a theorem's proof;
/// or the kernel said when it took a declaration of that name, in the session that made this section, that it had it already
/// (`redeclared`, which can also name one with a row). Either way it must have the terms of the import's, but for what the
/// kernel doesn't have of a term, and a theorem the proof the kernel section of an import has. `lossy`: stock's stand-ins come from a lossy export.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check<'a>(module: &str, route: Route, constants: &'a [u8], kernel: &'a [u8], redeclared: &[WireName], imports: &mut dyn Imports, meta: &mut Meta, m: u32, lossy: bool) -> Result<Checked<'a>, String> {
    if fault(module, route) {
        return Err(compare(&with_another_safety(constants), kernel, imports).err().expect("a listing with another safety"));
    }
    let Comparison { listing, mut compared, without, rows, theorems, own, others } = compare(constants, kernel, imports)?;
    let mut taken = Vec::new();
    for i in without {
        if !terms::in_prefix(&listing, i) { return Err("the module lists a constant whose terms are among its proofs".into()); }
        let c = {
            let empty = FxHashMap::default();
            let mut sink = crate::build::const_section::MutStoreSink { st: &mut meta.st, persist: false, renamed: &empty };
            // A theorem's proof, which is compared by its nodes below, stays where it is.
            listing.decode_const(i, Some(u32::MAX), &mut sink, &mut Default::default())
        };
        let own = Recorded::of(&c);
        let seen = meta.imported_constant(m, c.name).is_some_and(|copy| Recorded::of(copy) == own) && meta.is_imported_constant(m, &c, lossy);
        let display = || meta.st.names.display(c.name).to_string();
        // The kernel sees a theorem over what other imports have of its name (`ModuleViews::select`), the elaborator the constant
        // of one of them by their order.
        let is_theorem = |c: &Const| matches!(c.kind, crate::env::Kind::Thm { .. });
        let mut copies = meta.imported_constants(m, c.name);
        let proved = copies.iter().any(|copy| is_theorem(copy));
        if seen && is_theorem(&c) == proved {
            copies = meta.imported_constant(m, c.name).into_iter().collect();
        } else if proved {
            copies.retain(|copy| is_theorem(copy));
        }
        if copies.is_empty() { return Err(format!("the module lists {}, which neither the kernel nor an import has", display())); }
        if let Some(copy) = copies.iter().map(|copy| Recorded::of(copy)).find(|copy| *copy != own) {
            return Err(format!("the module lists {} as {own:?}, an import as {copy:?}", display()));
        }
        if !seen && !redeclared.contains(&super::worker::wire_name(&meta.st.names, c.name)) {
            return Err(format!("the module lists {}, which the kernel doesn't have, and an import has another one", display()));
        }
        let differences: Vec<_> = copies.iter().map(|copy| terms::different_terms(&meta.st, &c, copy)).collect();
        if let Some(what) = differences.iter().copied().min_by_key(Option::is_some).flatten() {
            return Err(format!("the module lists {} with another {what} than an import has", display()));
        }
        if let Some(node) = listing.proof(i) { taken.push((i, node)); }
    }
    let levels = if taken.is_empty() && theorems.is_empty() { vec![] } else { proofs::levels(&listing) };
    for (verdict, (i, _)) in judge_taken(&listing, &levels, &taken, imports, meta, m)?.into_iter().zip(taken) {
        if !compared.count(verdict) { return Err(format!("the module lists {} with another proof than an import has", display(&listing, i))); }
    }
    if !theorems.is_empty() { compare_proofs(&listing, &levels, theorems, &own, &others, imports, meta, m, &mut compared)?; }
    Ok(Checked { constants, kernel, rows: rows.encode(), compared })
}

/// Compare the proofs of the listing's `theorems`, given by position with the fingerprints the kernel section has, and count
/// them in `compared`. `own` and `others` are as [`judge`] takes them.
#[allow(clippy::too_many_arguments)]
fn compare_proofs(listing: &ConstSection<'_>, levels: &[u128], theorems: Vec<(usize, u128)>, own: &Own<'_>, others: &[(u32, Option<(&str, u32)>)], imports: &mut dyn Imports, meta: &Meta, m: u32, compared: &mut Compared) -> Result<(), String> {
    let nodes: Vec<_> = theorems.iter().map(|&(position, recorded)| (listing.proof(position).expect("a theorem"), recorded)).collect();
    for (verdict, (position, _)) in judge(listing, levels, &nodes, own, others, imports, meta, m)?.into_iter().zip(theorems) {
        if !compared.count(verdict) { return Err(format!("the module lists {} with another proof than the kernel has", display(listing, position))); }
    }
    Ok(())
}

/// Whether a cached module `m`, which is `module`, of the constants section `constants` and the rows section `rows` lists a theorem of an
/// import's with another proof than its imports have now: it was built over an import that had that proof. The kernel would
/// take the module, as it isn't given the theorem again, but [`check`] would not. So it is asked before.
pub(crate) fn takes_another_proof(module: &str, constants: &[u8], rows: &[u8], imports: &mut dyn Imports, meta: &Meta, m: u32) -> Result<bool, String> {
    if fault(module, Route::Taken) { return Ok(true); }
    let listing = ConstSection::parse(constants)?;
    let rows = Rows::decode(rows, listing.const_count())?;
    // One without a row was an import's; one with a row can be one now.
    let theorems: Vec<(usize, u32)> = (0..listing.const_count()).filter_map(|i| Some((i, listing.proof(i)?))).filter(|&(i, _)| {
        let imported = || listing.find_name(listing.const_name_and_lparams(i).0, &meta.st.names).is_some_and(|name| !meta.imported_positions(m, name).is_empty());
        rows.row(i as u32).is_none() || imported()
    }).collect();
    let levels = if theorems.is_empty() { vec![] } else { proofs::levels(&listing) };
    Ok(judge_taken(&listing, &levels, &theorems, imports, meta, m)?.iter().any(|verdict| matches!(verdict, Verdict::Other)))
}

/// Whether the proofs of the listing's `theorems`, given by position and node, are those the kernel sections of module `m`'s
/// imports have of theorems of their names. An import's fingerprint has the constants that import sees.
///
/// The imports the environment has one of are asked first, then the others.
fn judge_taken(listing: &ConstSection<'_>, levels: &[u128], theorems: &[(usize, u32)], imports: &mut dyn Imports, meta: &Meta, m: u32) -> Result<Vec<Verdict>, String> {
    if theorems.is_empty() { return Ok(vec![]); }
    let id = |position| listing.const_name_and_lparams(position).0;
    let modules = meta.modules.as_ref().expect("the build's modules");
    // By module in the build's order, its number in the elaborator's and the theorems the environment has of it.
    let mut held: std::collections::BTreeMap<u32, (u32, Vec<usize>)> = Default::default();
    for (i, &(position, _)) in theorems.iter().enumerate() {
        for copy in listing.find_name(id(position), &meta.st.names).map_or(vec![], |name| meta.imported_positions(m, name)) {
            let owner = modules.of_const(copy);
            held.entry(modules.original(owner)).or_insert((owner, vec![])).1.push(i);
        }
    }
    let closure = imports.closure();
    let mut verdicts = vec![Verdict::Other; theorems.len()];
    let mut ask = |module: u32, owner: u32, asked: Vec<usize>, verdicts: &mut [Verdict]| -> Result<(), String> {
        let import = imports.rows_at(module)?;
        let ids: Vec<u32> = asked.iter().map(|&i| id(theorems[i].0)).collect();
        let (asked, proofs): (Vec<usize>, Vec<(u32, u128)>) = import.of_names(listing, &ids).into_iter().zip(asked)
            .filter_map(|(row, i)| Some((i, (theorems[i].1, import.proof(row?)?)))).unzip();
        if proofs.is_empty() { return Ok(()); }
        let (_, named) = proofs::reached(listing, proofs.iter().map(|&(node, _)| node));
        let mut own = Own { module: &import.module, rows: ById::Few(FxHashMap::default()), below: None };
        let mut others = Vec::new();
        for (row, &id) in import.of_names(listing, &named).into_iter().zip(&named) {
            match row {
                Some(row) => own.rows.set(id, row),
                None => others.push((id, None)),
            }
        }
        for (verdict, i) in judge(listing, levels, &proofs, &own, &others, &mut *imports.of(module), meta, owner)?.into_iter().zip(asked) {
            if !matches!(verdict, Verdict::Other) && !matches!(verdicts[i], Verdict::Same { .. }) { verdicts[i] = verdict; }
        }
        Ok(())
    };
    for (&module, (owner, asked)) in &held { ask(module, *owner, asked.clone(), &mut verdicts)?; }
    for module in closure {
        // The build's order numbers a module as its own slot of the elaborator's.
        let asked = |i: &usize| !matches!(verdicts[*i], Verdict::Same { .. }) && !held.get(&module).is_some_and(|(_, asked)| asked.contains(i));
        let asked: Vec<usize> = (0..theorems.len()).filter(asked).collect();
        if !asked.is_empty() { ask(module, module, asked, &mut verdicts)?; }
    }
    Ok(verdicts)
}

/// Whether a proof is the one a kernel section has the fingerprint of.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Verdict {
    /// By a constant `chosen` of several imports' for a name, or by the only ones there are.
    Same { chosen: bool },
    Other,
    /// It isn't by the constants the kernel takes of equal ones, and there are too many others to try them all.
    Unknown,
}

/// Whether each term of the listing given in `proofs` has the fingerprint beside it, which the kernel section of module `m`
/// has. `own` has the rows of that module's own constants, by name, and `others` the names of imports' that the terms have,
/// each with the module and the row the kernel's terms have there, if they have one.
///
/// A proof can have another module's constant of a name than those, and the environment can have a constant of fewer modules
/// than the kernel. So a proof that isn't the kernel's by them is compared again by all of the module's imports, and where
/// several have a constant, by each of theirs, before it is another. With the rows of few names in `own`, no more of the
/// listing is read than the proofs.
#[allow(clippy::too_many_arguments)]
fn judge(listing: &ConstSection<'_>, levels: &[u128], proofs: &[(u32, u128)], own: &Own<'_>, others: &[(u32, Option<(&str, u32)>)], imports: &mut dyn Imports, meta: &Meta, m: u32) -> Result<Vec<Verdict>, String> {
    let closure = if others.is_empty() { vec![] } else { imports.closure() };
    let modules = meta.modules.as_ref().expect("the build's modules");
    // By module, the names it has a constant of, each with the place of that.
    let mut held: FxHashMap<u32, Vec<(u32, u32)>> = FxHashMap::default();
    for &(id, _) in others.iter().filter(|(_, place)| place.is_none()) {
        let Some(name) = listing.find_name(id, &meta.st.names) else { continue };
        for i in meta.imported_positions(m, name) { held.entry(modules.original(modules.of_const(i))).or_default().push((id, modules.place_in_module(i))); }
    }
    let every: Vec<u32> = others.iter().map(|&(id, _)| id).collect();
    let mut verdicts = vec![Verdict::Other; proofs.len()];
    let mut left: Vec<usize> = (0..proofs.len()).collect();
    for all in [false, true] {
        // The constants of each name, in the canonical order of their modules. One without a row is another module's.
        let mut found: FxHashMap<u32, Vec<(std::rc::Rc<ImportRows>, u32)>> = FxHashMap::default();
        for &module in &closure {
            let held = if all { None } else { held.get(&module) };
            if !all && held.is_none() { continue; }
            let import = imports.rows_at(module)?;
            let mut add = |id: u32, row: Option<u32>| if let Some(row) = row { found.entry(id).or_default().push((import.clone(), row)); };
            // The places of the names; those of a constant that isn't there, which the environment has otherwise than the module lists them, by search.
            let mut searched: Vec<u32> = if all { every.clone() } else { vec![] };
            for &(id, place) in held.into_iter().flatten() {
                match import.at(place, listing, id) {
                    Ok(row) => add(id, row),
                    Err(()) => searched.push(id),
                }
            }
            if !searched.is_empty() { for (row, &id) in import.of_names(listing, &searched).into_iter().zip(&searched) { add(id, row); } }
        }
        // The kernel sees a theorem over what other imports have of its name.
        for found in found.values_mut().filter(|found| found.len() > 1) {
            if found.iter().any(|(import, row)| import.proof(*row).is_some()) { found.retain(|(import, row)| import.proof(*row).is_some()); }
        }
        let place = |row: u32| Place { doubt: Doubt::Sure, module: own.module, row };
        let mut places = match &own.rows {
            ById::All(rows) => ById::All(rows.iter().map(|row| row.map(place)).collect()),
            ById::Few(rows) => ById::Few(rows.iter().map(|(&id, &row)| (id, place(row))).collect()),
        };
        for &(id, place) in others {
            if let Some((import, row)) = found.get(&id).and_then(|found| found.last()) {
                // Of equal ones the kernel takes the last in this order (`ModuleViews::select`).
                places.set(id, Place { doubt: if found[&id].len() > 1 { Doubt::Chosen } else { Doubt::Only }, module: &import.module, row: *row });
            } else if let Some((module, row)) = place.filter(|_| !all) {
                places.set(id, Place { doubt: Doubt::Only, module, row });
            }
        }
        let roots = left.iter().map(|&i| proofs[i].0);
        let prints = match &own.below {
            Some(below) => proofs::fingerprints(listing, levels, &places, Nodes::Below(below)),
            None => proofs::fingerprints(listing, levels, &places, Nodes::These(&proofs::reached(listing, roots).0)),
        };
        left.retain(|&i| {
            let (node, recorded) = proofs[i];
            let (verdict, again) = match prints.is(node, recorded) {
                Some((true, doubt)) => (Verdict::Same { chosen: doubt == Doubt::Chosen }, false),
                Some((false, doubt)) => (Verdict::Other, if all { doubt == Doubt::Chosen } else { doubt != Doubt::Sure }),
                None => (Verdict::Other, false),
            };
            verdicts[i] = verdict;
            again
        });
        if left.is_empty() { break; }
        if !all { continue; }
        drop(prints);
        // With each constant of the names several imports have.
        for &i in &left {
            let (node, recorded) = proofs[i];
            let (nodes, named) = proofs::reached(listing, [node]);
            // Of its own names only: each choice has all of them absorbed again.
            let mut places = ById::Few(named.iter().filter_map(|&id| Some((id, places.get(id)?))).collect());
            let several: Vec<(u32, &[(std::rc::Rc<ImportRows>, u32)])> = named.into_iter()
                .filter_map(|id| found.get(&id).filter(|found| found.len() > 1).map(|found| (id, &found[..]))).collect();
            const TRIED: usize = 256;
            let Some(count) = several.iter().try_fold(1usize, |count, (_, found)| count.checked_mul(found.len())).filter(|&count| count <= TRIED) else {
                verdicts[i] = Verdict::Unknown;
                continue;
            };
            for choice in 0..count {
                let mut rest = choice;
                for &(id, found) in &several {
                    let (import, row) = &found[rest % found.len()];
                    rest /= found.len();
                    places.set(id, Place { doubt: Doubt::Chosen, module: &import.module, row: *row });
                }
                if proofs::fingerprints(listing, levels, &places, Nodes::These(&nodes)).is(node, recorded).is_some_and(|(same, _)| same) {
                    verdicts[i] = Verdict::Same { chosen: true };
                    break;
                }
            }
        }
    }
    Ok(verdicts)
}

/// The module of a listing, and by the listing's names the rows of its own constants.
struct Own<'a> {
    module: &'a str,
    rows: ById<u32>,
    /// The nodes of the proofs, when `rows` has all the names of the listing that they have.
    below: Option<proofs::Below>,
}

/// The name of the listing's constant at `position`.
fn display(listing: &ConstSection<'_>, position: usize) -> String {
    let mut names = Names { numbers: FxHashMap::default(), parts: vec![(0, Part::Num(0))] };
    let number = Table::new(listing.name_count(), |id| listing.name_part(id)).number(&mut names, listing.const_name_and_lparams(position).0);
    names.display(number)
}

/// On which way a module comes to be stored.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Route {
    /// Built from source.
    Built,
    /// Converted from stock's build of it.
    Converted,
    /// Checked again by the build's own kernel process.
    Rechecked,
    /// Checked again by a kernel session of its own.
    Session,
    /// With the kernel section it had, over other artifacts of its imports.
    Renewed,
    /// None: a cached module that has an import's theorem with another proof than it has now ([`takes_another_proof`]).
    Taken,
}

/// The test of what follows a difference (`LEAP_TEST_RECORDED_FAULT`, which only that test sets) names the module that has
/// one: `MODULE`, on every route it is stored by, or `MODULE:ROUTE`.
fn fault(module: &str, route: Route) -> bool {
    std::env::var("LEAP_TEST_RECORDED_FAULT").is_ok_and(|f| match f.strip_prefix(module) {
        Some(rest) => rest.is_empty() && !matches!(route, Route::Taken) || rest == format!(":{route:?}"),
        None => false,
    })
}

/// The listing `constants` with its first constant unsafe if it is safe, and safe if it is unsafe.
fn with_another_safety(constants: &[u8]) -> Vec<u8> {
    let at = ConstSection::parse(constants).expect("a constants section").flags_at(0);
    let mut constants = constants.to_vec();
    constants[at + 1] ^= 1;
    constants
}

/// What [`compare`] found.
struct Comparison<'a> {
    listing: ConstSection<'a>,
    compared: Compared,
    /// The constants without a row, by their positions in the listing.
    without: Vec<usize>,
    rows: Rows,
    /// The theorems with a row, by their positions in the listing, and the fingerprints of their proofs.
    theorems: Vec<(usize, u128)>,
    /// The rows of the module's constants that the proofs name, and the names of imports' constants that they have with the row the
    /// kernel's terms have, if they do: some only proofs have. Both are empty without theorems.
    own: Own<'a>,
    others: Vec<(u32, Option<(&'a str, u32)>)>,
}

/// Compare what the constants section `constants` lists with what the kernel section `kernel` records: each constant once,
/// and as the same.
fn compare<'a>(constants: &'a [u8], kernel: &'a [u8], imports: &mut dyn Imports) -> Result<Comparison<'a>, String> {
    let listing = ConstSection::parse(constants)?;
    let mut names = Names { numbers: FxHashMap::default(), parts: vec![(0, Part::Num(0))] };
    let kernel = read(kernel, &mut names)?;
    // The kernel's row of a name, by the name's number.
    let mut rows = vec![NONE; names.parts.len()];
    for (i, declared) in kernel.declared.iter().enumerate() {
        if std::mem::replace(&mut rows[declared.name as usize], i as u32) != NONE {
            return Err(format!("the kernel section declares {} twice", names.display(declared.name)));
        }
    }
    let row = |name: u32| rows.get(name as usize).copied().filter(|&i| i != NONE);
    let table = Table::new(listing.name_count(), |id| listing.name_part(id));
    let mut walk = Walk::new(&listing, &kernel, names, table, imports);
    let mut positions = Vec::with_capacity(listing.const_count());
    let mut listed = rustc_hash::FxHashSet::default();
    for i in 0..listing.const_count() {
        // Readers take a constant's name and number of universe parameters from the listing's index or from its record.
        let (id, arity) = listing.const_name_and_lparams(i);
        let name = walk.table.number(&mut walk.names, id);
        if (id, arity) != listing.record_name_and_lparams(i) {
            return Err(format!("the module's index lists {} otherwise than its record", walk.names.display(name)));
        }
        if !listed.insert(name) { return Err(format!("the module lists {} twice", walk.names.display(name))); }
        positions.push(row(name));
        let Some(row_of) = row(name) else { continue };
        let kernels = &kernel.declared[row_of as usize].recorded;
        let constant = listing.recorded(i, |id, role| {
            let name = walk.table.number(&mut walk.names, id);
            if role == Role::Declaration && row(name).is_none() { IMPORTED } else { name }
        });
        if constant != *kernels {
            return Err(format!("the module lists {} as {constant:?}, the kernel has it as {kernels:?}", walk.names.display(name)));
        }
        if let Some(what) = walk.difference(i, row_of).map_err(|e| format!("{}: {e}", walk.names.display(name)))? {
            return Err(format!("the module lists {} with another {what} than the kernel has", walk.names.display(name)));
        }
    }
    let without: Vec<usize> = (0..positions.len()).filter(|&i| positions[i].is_none()).collect();
    let recorded = listed.len() - without.len();
    if recorded != kernel.declared.len() {
        let missing = kernel.declared.iter().find(|declared| !listed.contains(&declared.name)).expect("a row without a constant");
        return Err(format!("the kernel has {}, which the module doesn't list", walk.names.display(missing.name)));
    }
    let theorems: Vec<(usize, u128)> = positions.iter().enumerate().filter_map(|(i, row)| Some((i, kernel.declared[(*row)? as usize].proof?))).collect();
    let (mut own, mut others) = (Own { module: kernel.module, rows: ById::All(Vec::new()), below: None }, Vec::new());
    if !theorems.is_empty() {
        let mut rows = vec![None; listing.name_count()];
        let imported = walk.imported();
        let (below, named) = proofs::below(&listing, theorems.iter().map(|&(i, _)| listing.proof(i).expect("a theorem")));
        for id in named {
            let name = walk.table.number(&mut walk.names, id);
            rows[id as usize] = row(name);
            if row(name).is_none() { others.push((id, imported.get(&name).copied().flatten())); }
        }
        own.rows = ById::All(rows);
        own.below = Some(below);
    }
    drop(walk);
    let compared = Compared { recorded, imported: without.len(), ..Compared::default() };
    Ok(Comparison { listing, compared, without, rows: Rows::of(positions.iter().copied(), theorems.iter().map(|&(i, proof)| (positions[i].expect("a theorem's row"), proof)).collect()), theorems, own, others })
}

/// Whether `name` is the constant that a kernel section names by `row` of the kernel section `kernel` of `module`.
#[cfg(test)]
pub(crate) fn row_is(imports: &mut dyn Imports, module: &str, kernel: &Hash, row: u32, name: &str) -> Result<bool, String> {
    let mut st = crate::env::Store::empty();
    let name = st.names.of(name);
    let c = Const { name, lparams: vec![], ty: st.cnst(name, &[]), kind: crate::env::Kind::Axiom, unsafe_: false };
    let bytes = crate::build::const_section::write(&st, &[&c], &crate::env::Env::new(vec![]));
    let listing = ConstSection::parse(&bytes)?;
    let section = KernelSection { module: "", referenced: vec![(module, kernel)], universes: vec![], arguments: vec![], terms: vec![Term::Const(Row { slot: 0, index: row }, 0..0)], declared: vec![] };
    let names = Names { numbers: FxHashMap::default(), parts: vec![(0, Part::Num(0))] };
    let mut walk = Walk::new(&listing, &section, names, Table::new(listing.name_count(), |id| listing.name_part(id)), imports);
    walk.same(listing.terms(0).ty, 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Block, Env, Kind as K, RecRule, Store};
    use crate::expr::{BI, E, Expr};
    use crate::kernel::Kernel;
    use crate::modules::{Exported, Modules};
    use crate::name::Name;
    use leap_kernel::parse::{Input, artifact::{Module, Provenance}};

    /// The imports of a module without any.
    struct Alone;

    impl Imports for Alone {
        fn rows(&mut self, module: &str) -> Result<std::rc::Rc<ImportRows>, String> {
            Err(format!("no {module}"))
        }
        fn rows_at(&mut self, module: u32) -> Result<std::rc::Rc<ImportRows>, String> {
            Err(format!("no module {module}"))
        }
        fn closure(&mut self) -> Vec<u32> { vec![] }
        fn of(&self, _: u32) -> Box<dyn Imports + '_> { Box::new(Alone) }
    }

    /// [`super::compare`] of a module without imports.
    fn compare(constants: &[u8], kernel: &[u8]) -> Result<(Compared, Vec<usize>, Rows), String> {
        super::compare(constants, kernel, &mut Alone).map(|found| (found.compared, found.without, found.rows))
    }

    /// A module of every kind of declaration, its constants as they were declared, and the kernel section with them.
    fn module() -> (Store, Vec<Const>, Vec<u8>) {
        let mut st = Store::empty();
        let prop = st.prop();
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let ty = st.sort(one);
        let u = st.names.of("u");
        let [ax, safe, wild, p, q, thm, opaque, t] = ["M.ax", "M.safe", "M.wild", "M.p", "M.q", "M.thm", "M.opaque", "M.T"].map(|n| st.names.of(n));
        let constant = |name, ty, kind| Const { name, lparams: vec![], ty, kind, unsafe_: false };
        let def = |value, partial| K::Def { value, hints: Hints::Opaque, all: Block::Alone, partial };
        let truth = st.names.of("M.true");
        let is_true = st.cnst(truth, &[]);
        let proof = st.cnst(ax, &[]);
        let (to_p, to_q) = (st.cnst(p, &[]), st.cnst(q, &[]));
        let both = Block::Mutual(vec![p, q]);
        let [leaf, node] = ["leaf", "node"].map(|n| st.names.str(t, n));
        let tree = st.cnst(t, &[]);
        let to_tree = st.pi(Name::ANON, BI::Default, tree, tree);
        let block = [
            constant(t, ty, K::Induct { nparams: 0, nindices: 0, all: vec![t], ctors: vec![leaf, node], is_rec: true, flags: crate::env::InductFlags { has_large_elim: true, ..Default::default() }, nnested: 0 }),
            constant(leaf, tree, K::Ctor { induct: t, cidx: 0, nparams: 0, nfields: 0 }),
            constant(node, to_tree, K::Ctor { induct: t, cidx: 1, nparams: 0, nfields: 1 }),
        ];
        let [boxed, mk, none] = ["M.Box", "M.Box.mk", "M.Box.none"].map(|n| st.names.of(n));
        let container = {
            let (family, zeroth, first) = (st.cnst(boxed, &[]), st.bvar(0), st.bvar(1));
            let mut pi = |a, b| st.pi(Name::ANON, BI::Default, a, b);
            let family_ty = pi(ty, ty);
            let (of_zeroth, of_first) = (st.app(family, zeroth), st.app(family, first));
            let filled = st.pi(Name::ANON, BI::Default, zeroth, of_first);
            let [mk_ty, none_ty] = [filled, of_zeroth].map(|body| st.pi(Name::ANON, BI::Default, ty, body));
            [
                constant(boxed, family_ty, K::Induct { nparams: 1, nindices: 0, all: vec![boxed], ctors: vec![mk, none], is_rec: false, flags: crate::env::InductFlags { has_large_elim: true, ..Default::default() }, nnested: 0 }),
                constant(mk, mk_ty, K::Ctor { induct: boxed, cidx: 0, nparams: 1, nfields: 1 }),
                constant(none, none_ty, K::Ctor { induct: boxed, cidx: 1, nparams: 1, nfields: 0 }),
            ]
        };
        let others = [
            constant(truth, prop, K::Axiom),
            constant(ax, is_true, K::Axiom),
            Const { lparams: vec![u], ..constant(safe, ty, K::Def { value: prop, hints: Hints::Regular(3), all: Block::Alone, partial: false }) },
            Const { unsafe_: true, ..constant(wild, ty, def(prop, false)) },
            constant(p, ty, K::Def { value: to_q, hints: Hints::Opaque, all: both.clone(), partial: true }),
            constant(q, ty, K::Def { value: to_p, hints: Hints::Opaque, all: both, partial: true }),
            constant(thm, is_true, K::Thm { value: proof.into(), all: Block::Alone }),
            every_term(&mut st, None),
            constant(opaque, ty, K::Opaque { value: prop, all: Block::Alone }),
        ];
        let mut kernel = Kernel::from_input(Input::new(std::num::NonZeroUsize::MIN));
        kernel.input.name_native_module(0, "M").unwrap();
        let module = Module { index: 0, name: "M", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let entered = kernel.input.begin_module_artifact(&module).unwrap();
        let mut constants = kernel.inductive(&mut st, &block).unwrap();
        constants.extend(kernel.inductive(&mut st, &container).unwrap());
        kernel.check_finished(&st, &others.iter().collect::<Vec<_>>()).unwrap();
        constants.extend(others);
        let bytes = kernel.input.commit_module_artifact(entered, &module, Provenance::Source).unwrap().bytes;
        (st, constants, bytes)
    }

    /// What [`every_term`] can have otherwise.
    const PARTS: [&str; 12] = ["bound", "parameter", "succ", "max", "constant", "arguments", "argument", "field", "structure", "lambda", "let", "application"];

    /// An unsafe definition whose value, which the kernel records unchecked, has every kind of term but literals, `other` of
    /// [`PARTS`] another than without it.
    fn every_term(st: &mut Store, other: Option<&str>) -> Const {
        let pick = |part: &str, a: u32, b: u32| { assert!(PARTS.contains(&part)); if other == Some(part) { b } else { a } };
        let [u, w, name, t, p, safe, truth] = ["u", "w", "M.terms", "M.T", "M.p", "M.safe", "M.true"].map(|n| st.names.of(n));
        let (lu, lw) = (st.lv.param(u), st.lv.param(w));
        let zero = crate::level::LevelStore::ZERO;
        let level = [lu, lw][pick("parameter", 0, 1) as usize];
        let level = if pick("succ", 1, 0) == 1 { st.lv.succ(level) } else { level };
        let level = if pick("max", 0, 1) == 0 { st.lv.max_raw(level, lw) } else { st.lv.imax_raw(level, lw) };
        let level = st.lv.imax_raw(lw, level);
        let mut value = st.sort(level);
        let with = |st: &mut Store, value: &mut Expr, e: Expr| *value = st.app(*value, e);
        let e = st.cnst([truth, p][pick("constant", 0, 1) as usize], &[]);
        with(st, &mut value, e);
        let argument = [lu, zero][pick("argument", 0, 1) as usize];
        let e = if pick("arguments", 1, 0) == 1 { st.cnst(safe, &[argument]) } else { st.cnst(safe, &[]) };
        with(st, &mut value, e);
        let prop = st.prop();
        let bound = st.bvar(pick("bound", 0, 1));
        let field = st.proj([t, p][pick("structure", 0, 1) as usize], pick("field", 0, 1), bound);
        let inner = st.lam(Name::ANON, BI::Default, prop, field);
        let inner = if pick("let", 0, 1) == 0 { st.mk(E::Let(Name::ANON, prop, prop, inner, false)) } else { st.mk(E::Let(Name::ANON, prop, field, inner, false)) };
        let e = if pick("lambda", 0, 1) == 0 { st.lam(Name::ANON, BI::Default, prop, inner) } else { st.pi(Name::ANON, BI::Default, prop, inner) };
        let value = if pick("application", 0, 1) == 0 { st.app(value, e) } else { st.app(e, value) };
        let one = st.lv.succ(zero);
        Const { name, lparams: vec![u, w], ty: st.sort(one), kind: K::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false }, unsafe_: true }
    }

    fn listing(st: &Store, constants: &[Const]) -> Vec<u8> {
        crate::build::const_section::write(st, &constants.iter().collect::<Vec<_>>(), &Env::new(vec![]))
    }

    #[test]
    fn a_listing_must_be_what_the_kernel_recorded() {
        let (mut st, constants, kernel) = module();
        let compare = |constants: &[u8], kernel: &[u8]| compare(constants, kernel).map(|(compared, without, _)| { assert!(without.is_empty()); compared });
        assert_eq!(compare(&listing(&st, &constants), &kernel), Ok(Compared { recorded: 17, ..Compared::default() }));
        let mut reversed = constants.clone();
        reversed.reverse();
        assert!(compare(&listing(&st, &reversed), &kernel).is_ok());

        let v = st.names.of("v");
        let at = |n: &str| constants.iter().position(|c| st.names.display(c.name).to_string() == n).unwrap();
        type Change = fn(&mut Const);
        fn count(c: &mut Const, i: usize) {
            let fields: Vec<&mut u32> = match &mut c.kind {
                K::Induct { nparams, nindices, nnested, .. } => vec![nparams, nindices, nnested],
                K::Ctor { cidx, nparams, nfields, .. } => vec![cidx, nparams, nfields],
                K::Rec { nparams, nindices, nmotives, nminors, rules, .. } => vec![nparams, nindices, nmotives, nminors, &mut rules[1].nfields],
                _ => unreachable!(),
            };
            *fields.into_iter().nth(i).unwrap() += 1;
        }
        let changes: &[(&str, Change)] = &[
            // Another safety.
            ("M.p", |c| { let K::Def { partial, .. } = &mut c.kind else { unreachable!() }; *partial = false }),
            ("M.safe", |c| { let K::Def { partial, .. } = &mut c.kind else { unreachable!() }; *partial = true }),
            ("M.safe", |c| c.unsafe_ = true),
            ("M.wild", |c| c.unsafe_ = false),
            ("M.ax", |c| c.unsafe_ = true),
            ("M.T", |c| c.unsafe_ = true),
            ("M.T.leaf", |c| c.unsafe_ = true),
            ("M.T.rec", |c| c.unsafe_ = true),
            // Another kind.
            ("M.ax", |c| c.kind = K::Thm { value: c.ty.into(), all: Block::Alone }),
            ("M.ax", |c| c.kind = K::Opaque { value: c.ty, all: Block::Alone }),
            ("M.thm", |c| c.kind = K::Opaque { value: c.ty, all: Block::Alone }),
            ("M.thm", |c| c.kind = K::Axiom),
            ("M.opaque", |c| c.kind = K::Thm { value: c.ty.into(), all: Block::Alone }),
            ("M.safe", |c| c.kind = K::Thm { value: c.ty.into(), all: Block::Alone }),
            ("M.p", |c| c.kind = K::Opaque { value: c.ty, all: Block::Alone }),
            ("M.T.rec", |c| c.kind = K::Axiom),
            ("M.ax", |c| c.kind = K::Quot(0)),
            // Another structure.
            ("M.safe", |c| { let K::Def { hints, .. } = &mut c.kind else { unreachable!() }; *hints = Hints::Regular(4) }),
            ("M.safe", |c| { let K::Def { hints, .. } = &mut c.kind else { unreachable!() }; *hints = Hints::Abbrev }),
            ("M.safe", |c| c.lparams.clear()),
            ("M.T", |c| { let K::Induct { is_rec, .. } = &mut c.kind else { unreachable!() }; *is_rec = false }),
            ("M.T", |c| { let K::Induct { flags, .. } = &mut c.kind else { unreachable!() }; flags.is_impredicative = !flags.is_impredicative }),
            ("M.T", |c| { let K::Induct { flags, .. } = &mut c.kind else { unreachable!() }; flags.is_k = !flags.is_k }),
            ("M.T", |c| { let K::Induct { flags, .. } = &mut c.kind else { unreachable!() }; flags.has_projections = !flags.has_projections }),
            ("M.T", |c| { let K::Induct { flags, .. } = &mut c.kind else { unreachable!() }; flags.has_eta = !flags.has_eta }),
            ("M.T", |c| { let K::Induct { flags, .. } = &mut c.kind else { unreachable!() }; flags.has_large_elim = !flags.has_large_elim }),
            ("M.T", |c| { let K::Induct { ctors, .. } = &mut c.kind else { unreachable!() }; ctors.reverse() }),
            ("M.T", |c| { let K::Induct { ctors, .. } = &mut c.kind else { unreachable!() }; ctors.pop(); }),
            ("M.T", |c| { let K::Induct { all, ctors, .. } = &mut c.kind else { unreachable!() }; all.push(ctors[0]) }),
            ("M.T", |c| { let K::Induct { all, .. } = &mut c.kind else { unreachable!() }; all.clear() }),
            ("M.T", |c| count(c, 0)), ("M.T", |c| count(c, 1)), ("M.T", |c| count(c, 2)),
            ("M.T.node", |c| count(c, 0)), ("M.T.node", |c| count(c, 1)), ("M.T.node", |c| count(c, 2)),
            ("M.T.node", |c| { let name = c.name; let K::Ctor { induct, .. } = &mut c.kind else { unreachable!() }; *induct = name }),
            ("M.T.rec", |c| count(c, 0)), ("M.T.rec", |c| count(c, 1)), ("M.T.rec", |c| count(c, 2)), ("M.T.rec", |c| count(c, 3)), ("M.T.rec", |c| count(c, 4)),
            ("M.T.rec", |c| { let K::Rec { k, .. } = &mut c.kind else { unreachable!() }; *k = true }),
            ("M.T.rec", |c| { let K::Rec { rules, .. } = &mut c.kind else { unreachable!() }; rules.reverse() }),
            ("M.T.rec", |c| { let K::Rec { rules, .. } = &mut c.kind else { unreachable!() }; let RecRule { ctor, .. } = rules[0]; rules[1].ctor = ctor }),
        ];
        for (i, &(name, change)) in changes.iter().enumerate() {
            let mut changed = constants.clone();
            change(&mut changed[at(name)]);
            let error = compare(&listing(&st, &changed), &kernel).expect_err(&format!("change {i}, to {name}"));
            assert!(error.contains(&format!("lists {name} as")), "change {i}: {error}");
        }
        // No listing is written with an unsafe theorem.
        let mut marked = listing(&st, &constants);
        let theorem = ConstSection::parse(&marked).unwrap();
        let flags = theorem.flags_at((0..constants.len()).find(|&i| theorem.proof(i).is_some()).unwrap());
        marked[flags + 1] |= 1;
        assert!(compare(&marked, &kernel).unwrap_err().contains("lists M.thm as"));
        let mut renamed = constants.clone();
        renamed[at("M.safe")].lparams = vec![v];
        assert!(compare(&listing(&st, &renamed), &kernel).unwrap_err().contains("lists M.safe as"));

        // Each constant once on both sides.
        for i in 0..constants.len() {
            let mut fewer = constants.clone();
            let name = st.names.display(fewer.remove(i).name).to_string();
            assert_eq!(compare(&listing(&st, &fewer), &kernel), Err(format!("the kernel has {name}, which the module doesn't list")));
            let mut twice = constants.clone();
            twice.push(constants[i].clone());
            assert_eq!(compare(&listing(&st, &twice), &kernel), Err(format!("the module lists {name} twice")));
        }
    }

    #[test]
    fn a_listing_must_have_the_terms_the_kernel_recorded() {
        let (mut st, constants, kernel) = module();
        let at = |st: &Store, n: &str| constants.iter().position(|c| st.names.display(c.name).to_string() == n).unwrap();
        let with = |st: &Store, c: Const| {
            let mut changed = constants.clone();
            let i = at(st, &st.names.display(c.name).to_string());
            changed[i] = c;
            compare(&listing(st, &changed), &kernel).map(|_| ())
        };
        let same = every_term(&mut st, None);
        assert_eq!(with(&st, same.clone()), Ok(()));
        for part in PARTS {
            let changed = every_term(&mut st, Some(part));
            assert_eq!(with(&st, changed), Err("the module lists M.terms with another value than the kernel has".into()), "{part}");
        }

        // What the kernel doesn't have of a term.
        let x = st.names.of("x");
        let kv = st.kv(&[(x, crate::expr::KVal::Bool(true))]);
        fn dress(st: &mut Store, x: Name, kv: crate::expr::KV, e: Expr) -> Expr {
            let e = match st.ex.get(e) {
                E::App(a, b) => { let (a, b) = (dress(st, x, kv, a), dress(st, x, kv, b)); st.app(a, b) }
                E::Lam(_, _, a, b) => { let (a, b) = (dress(st, x, kv, a), dress(st, x, kv, b)); st.lam(x, BI::Inst, a, b) }
                E::Let(_, a, b, c, nd) => { let (a, b, c) = (dress(st, x, kv, a), dress(st, x, kv, b), dress(st, x, kv, c)); st.mk(E::Let(x, a, b, c, nd)) }
                E::Proj(n, i, a) => { let a = dress(st, x, kv, a); st.mk(E::Proj(n, i, a)) }
                _ => e,
            };
            let e = st.mdata(kv, e);
            st.mdata(kv, e)
        }
        let mut dressed = same.clone();
        let K::Def { value, .. } = &mut dressed.kind else { unreachable!() };
        *value = dress(&mut st, x, kv, *value);
        dressed.ty = st.mdata(kv, dressed.ty);
        assert_eq!(with(&st, dressed), Ok(()));

        // Each place a constant has a term, one that another constant has there too.
        let prop = st.prop();
        for (name, what) in [("M.ax", "type"), ("M.safe", "type"), ("M.thm", "type"), ("M.opaque", "type"), ("M.T.node", "type"), ("M.T", "type"), ("M.T.rec", "type")] {
            let changed = Const { ty: prop, ..constants[at(&st, name)].clone() };
            assert_eq!(with(&st, changed), Err(format!("the module lists {name} with another {what} than the kernel has")));
        }
        let mut opaque = constants[at(&st, "M.opaque")].clone();
        opaque.kind = K::Opaque { value: opaque.ty, all: Block::Alone };
        assert_eq!(with(&st, opaque), Err("the module lists M.opaque with another value than the kernel has".into()));
        for i in 0..2 {
            let mut rec = constants[at(&st, "M.T.rec")].clone();
            let K::Rec { rules, .. } = &mut rec.kind else { unreachable!() };
            rules[i].rhs = rules[1 - i].rhs;
            assert_eq!(with(&st, rec), Err("the module lists M.T.rec with another rule than the kernel has".into()));
        }
    }

    /// Literals are the same in all their digits or bytes.
    #[test]
    fn a_literal_is_the_same_as_itself_only() {
        let mut st = Store::empty();
        let word = |n: &num_bigint::BigUint| n.to_u32_digits().into_iter().flat_map(u32::to_le_bytes).collect::<Vec<u8>>();
        // 5 and the last two have the same lowest 64 or 128 bits.
        let numbers = [0u8, 5, 6].map(num_bigint::BigUint::from).into_iter().chain([64, 130].map(|shift| (num_bigint::BigUint::from(1u8) << shift) + 5u8)).collect::<Vec<_>>();
        let strings = ["", "ü", "u"];
        let digits: Vec<Vec<u8>> = numbers.iter().map(word).collect();
        let terms: Vec<Term<'_>> = digits.iter().map(|d| Term::Nat(d)).chain(strings.iter().map(|s| Term::Str(s.as_bytes()))).collect();
        let mut values: Vec<Expr> = numbers.iter().map(|n| match u64::try_from(n) {
            Ok(n) => st.nat_lit(n),
            Err(_) => { let n = st.ex.bignats.intern(n.clone()); st.mk(E::BigNat(n)) }
        }).collect();
        for s in strings {
            let s = st.ex.strs.intern(s.into());
            values.push(st.mk(E::Str(s)));
        }
        let constants: Vec<Const> = values.into_iter().enumerate().map(|(i, value)| {
            let name = st.names.num(Name::ANON, i as u64);
            Const { name, lparams: vec![], ty: st.prop(), kind: K::Opaque { value, all: Block::Alone }, unsafe_: false }
        }).collect();
        let bytes = listing(&st, &constants);
        let listing = ConstSection::parse(&bytes).unwrap();
        let count = terms.len();
        let kernel = KernelSection { module: "", referenced: vec![], universes: vec![], arguments: vec![], terms, declared: vec![] };
        for i in 0..count {
            for j in 0..count {
                let mut alone = Alone;
                let names = Names { numbers: FxHashMap::default(), parts: vec![(0, Part::Num(0))] };
                let mut walk = Walk::new(&listing, &kernel, names, Table::new(listing.name_count(), |id| listing.name_part(id)), &mut alone);
                assert_eq!(walk.same(listing.terms(i).value.unwrap(), j as u32), Ok(i == j), "{i}, {j}");
            }
        }
    }

    /// A partial artifact has the listing up to its first proof node: what an importer reads must not be among the proofs, not
    /// even metadata around it.
    #[test]
    fn a_constants_terms_must_be_before_the_proofs() {
        let (mut st, mut constants, kernel) = module();
        let x = st.names.of("x");
        let kv = st.kv(&[(x, crate::expr::KVal::Bool(true))]);
        // A proof that has metadata around what is also the type of `M.ax`.
        let ty = constants.iter().find(|c| c.name == st.names.of("M.ax")).unwrap().ty;
        let around = st.mdata(kv, ty);
        let thm = constants.iter_mut().find(|c| matches!(c.kind, K::Thm { .. })).unwrap();
        thm.kind = K::Thm { value: around.into(), all: Block::Alone };
        let bytes = listing(&st, &constants);
        compare(&bytes, &kernel).unwrap();
        let section = ConstSection::parse(&bytes).unwrap();
        let limit = section.non_proof_node_count() as u32;
        let node = (limit..section.total_node_count() as u32).find(|&n| matches!(section.expr_view(n), E::MData(..))).unwrap();
        let ax = constants.iter().position(|c| c.name == st.names.of("M.ax")).unwrap();
        assert!(terms::in_prefix(&section, ax));
        // The record's type is two words before its end: its flags word is after it.
        let at = section.flags_at(ax) - 4;
        assert_eq!(bytes[at..at + 4], section.terms(ax).ty.to_le_bytes());
        let mut changed = bytes.clone();
        changed[at..at + 4].copy_from_slice(&node.to_le_bytes());
        assert_eq!(compare(&changed, &kernel).err(), Some("the module lists M.ax with another type than the kernel has".into()));
        assert!(!terms::in_prefix(&ConstSection::parse(&changed).unwrap(), ax));
    }

    /// Equal literals of a store can be two, one made before its checkpoint and one decoded for good.
    #[test]
    fn terms_are_compared_by_their_leaves_values() {
        let mut st = Store::empty();
        let u = st.names.of("u");
        let big: num_bigint::BigUint = num_bigint::BigUint::from(1u8) << 100;
        let level = st.lv.param(u);
        let local = [E::Str(st.ex.strs.intern("s".into())), E::BigNat(st.ex.bignats.intern(big.clone())), E::Sort(st.lv.succ(level))];
        st.set_checkpoint();
        let level = st.lv.intern_persisted_shared(crate::level::LNode::Param(u)).unwrap();
        let lasting = [E::Str(st.ex.strs.persist_shared("s".into())), E::BigNat(st.ex.bignats.persist_shared(big)), E::Sort(st.lv.intern_persisted_shared(crate::level::LNode::Succ(level)).unwrap())];
        let constants = |st: &mut Store, leaves: [E; 3]| leaves.map(|leaf| Const { name: u, lparams: vec![], ty: st.mk(leaf), kind: K::Axiom, unsafe_: false });
        assert!(local[0] != lasting[0] && local[1] != lasting[1]);
        let (local, lasting) = (constants(&mut st, local), constants(&mut st, lasting));
        for (i, a) in local.iter().enumerate() {
            for (j, b) in lasting.iter().enumerate() {
                assert_eq!(terms::different_terms(&st, a, b), (i != j).then_some("type"), "{i}, {j}");
            }
        }
    }

    /// The modules of a store in the build's order, and the closure of the one compared.
    struct Stored<'a> {
        dir: &'a Path,
        modules: Vec<(&'a str, Hash)>,
        closure: Vec<u32>,
        /// Those of its imports, where they are asked for.
        of: Vec<Vec<u32>>,
    }

    impl Imports for Stored<'_> {
        fn rows(&mut self, module: &str) -> Result<std::rc::Rc<ImportRows>, String> {
            let i = self.modules.iter().position(|(name, _)| *name == module).ok_or("no import")?;
            self.rows_at(i as u32)
        }
        fn rows_at(&mut self, module: u32) -> Result<std::rc::Rc<ImportRows>, String> {
            let (module, hash) = &self.modules[module as usize];
            ImportRows::open(self.dir, hash, module).map(std::rc::Rc::new)
        }
        fn closure(&mut self) -> Vec<u32> { self.closure.clone() }
        fn of(&self, module: u32) -> Box<dyn Imports + '_> {
            Box::new(Stored { dir: self.dir, modules: self.modules.clone(), closure: self.of.get(module as usize).cloned().unwrap_or_default(), of: self.of.clone() })
        }
    }

    /// A term's constant of an import is the one its listing has in the row's place, by the rows of the artifact the build
    /// has for it.
    #[test]
    fn an_imports_constants_are_those_of_its_rows() {
        let (mut st, mut constants, kernel) = module();
        constants.reverse();
        let imported = listing(&st, &constants);
        let rows = compare(&imported, &kernel).unwrap().2;
        assert!(!rows.moved.is_empty());
        let dir = std::env::temp_dir().join(format!("leap-recorded-imports-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let store = |rows: Option<&[u8]>, kernel: &[u8]| {
            let header = Header { module: "M".into(), origin: artifact::Origin::Built, base: [0; 32], direct: vec![] };
            let mut sections = vec![(Section::Constants, &imported[..]), (Section::Kernel, kernel)];
            if let Some(rows) = rows { sections.push((Section::Rows, rows)); }
            store_for_test(&dir, &header, &[], &sections).unwrap()
        };
        let hash = store(Some(&rows.encode()), &kernel);

        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        input.name_native_module(0, "M").unwrap();
        input.name_native_module(1, "N").unwrap();
        let module = |index, name, imports| Module { index, name, toolchain: [0; 32], imports, partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let section = *blake3::hash(&kernel).as_bytes();
        input.import_module_artifact(&module(0, "M", &[]), &kernel, section).unwrap();
        let mut importer = Kernel::from_input(input);
        let imports = [leap_kernel::parse::artifact::Import { module: 0, hash: section }];
        let entered = importer.input.begin_module_artifact(&module(1, "N", &imports)).unwrap();
        let [of, field, other, t, leaf] = ["N.of", "N.field", "M.opaque", "M.T", "M.T.leaf"].map(|n| st.names.of(n));
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let ty = st.sort(one);
        let one = |name, ty, kind| Const { name, lparams: vec![], ty, unsafe_: !matches!(kind, K::Axiom), kind };
        let mut own = |typed: Name, structure: Name| {
            let (typed, leaf) = (st.cnst(typed, &[]), st.cnst(leaf, &[]));
            let value = st.proj(structure, 0, leaf);
            [one(of, typed, K::Axiom), one(field, ty, K::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: false })]
        };
        let [right, typed, structured] = [own(t, t), own(other, t), own(t, other)];
        // A type nested in the import's `Box`, whose constructors have rules of its second recursor.
        let [tree, node, boxed, mk, none] = ["N.Tree", "N.Tree.node", "M.Box", "M.Box.mk", "M.Box.none"].map(|n| st.names.of(n));
        let tree_ty = st.cnst(tree, &[]);
        let forest = st.cnst(boxed, &[]);
        let forest = st.app(forest, tree_ty);
        let node_ty = st.pi(Name::ANON, BI::Default, forest, tree_ty);
        let nested = [
            Const { unsafe_: false, ..one(tree, ty, K::Induct { nparams: 0, nindices: 0, all: vec![tree], ctors: vec![node], is_rec: true, flags: crate::env::InductFlags { has_large_elim: true, ..Default::default() }, nnested: 1 }) },
            Const { unsafe_: false, ..one(node, node_ty, K::Ctor { induct: tree, cidx: 0, nparams: 0, nfields: 1 }) },
        ];
        let nested = importer.inductive(&mut st, &nested).unwrap();
        importer.check_finished(&st, &right.iter().collect::<Vec<_>>()).unwrap();
        let [right, typed, structured] = [right, typed, structured].map(|own| nested.iter().cloned().chain(own).collect::<Vec<_>>());
        let own = importer.input.commit_module_artifact(entered, &module(1, "N", &imports), Provenance::Source).unwrap().bytes;

        let compare = |constants: &[Const], hash: Hash| super::compare(&listing(&st, constants), &own, &mut Stored { dir: &dir, modules: vec![("M", hash)], closure: vec![0], of: vec![] }).map(|found| found.rows);
        assert_eq!(compare(&right, hash), Ok(Rows { count: right.len() as u32, moved: vec![], theorems: vec![] }));
        assert_eq!(compare(&typed, hash), Err("the module lists N.of with another type than the kernel has".into()));
        assert_eq!(compare(&structured, hash), Err("the module lists N.field with another value than the kernel has".into()));
        // A rule of another of its constructors, or of none, its fields and its right side as they were.
        let ruled = right.iter().position(|c| matches!(&c.kind, K::Rec { rules, .. } if rules.iter().map(|r| r.ctor).eq([mk, none]))).unwrap();
        for ctor in [none, boxed, t] {
            let mut changed = right.clone();
            let K::Rec { rules, .. } = &mut changed[ruled].kind else { unreachable!() };
            rules[0].ctor = ctor;
            let name = st.names.display(changed[ruled].name).to_string();
            assert_eq!(compare(&changed, hash), Err(format!("the module lists {name} with another rule than the kernel has")));
        }
        // Other rows of the import: two exchanged, none, fewer, or of another kernel section.
        let row = |n: Name| {
            let position = constants.iter().position(|c| c.name == n).unwrap() as u32;
            (0..rows.count).find(|&row| rows.position(row) == Some(position)).unwrap()
        };
        let mut exchanged: Vec<u32> = (0..rows.count).map(|row| rows.position(row).unwrap()).collect();
        exchanged.swap(row(t) as usize, row(other) as usize);
        let moved = exchanged.into_iter().enumerate().filter(|&(row, position)| row as u32 != position).map(|(row, position)| (row as u32, position)).collect();
        let exchanged = store(Some(&Rows { count: rows.count, moved, theorems: vec![] }.encode()), &kernel);
        assert_eq!(compare(&right, exchanged), Err("the module lists N.of with another type than the kernel has".into()));
        assert!(compare(&right, store(None, &kernel)).unwrap_err().ends_with("no Rows section"));
        let none = store(Some(&Rows { count: 0, moved: vec![], theorems: vec![] }.encode()), &kernel);
        assert!(compare(&right, none).unwrap_err().ends_with(" of M, which has no such row"));
        let another = store(Some(&rows.encode()), b"another");
        assert!(compare(&right, another).unwrap_err().ends_with("the kernel section refers to another kernel section of M than the build has"));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A listed proof is the one the kernel took, by the module and the row of each constant in it.
    #[test]
    fn a_listing_must_have_the_proofs_the_kernel_took() {
        let (mut st, constants, kernel) = module();
        let names = ["M.true", "M.ax", "M.nobody", "N.thm", "M", "N", "Other", "N.lemma"].map(|n| st.names.of(n));
        let [truth, ax, nobody, thm, m, n, other, lemma] = names;
        let dir = std::env::temp_dir().join(format!("leap-recorded-proofs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let imported = listing(&st, &constants);
        let rows = compare(&imported, &kernel).unwrap().2.encode();
        // In `Alias` `M.ax` has no row: it lists `M`'s.
        let without = {
            let ax = constants.iter().position(|c| c.name == ax).unwrap() as u32;
            let rows = compare(&imported, &kernel).unwrap().2;
            Rows::of((0..constants.len() as u32).map(|position| if position == ax { None } else { rows.row(position).map(|row| row - u32::from(row > rows.row(ax).unwrap())) }), vec![]).encode()
        };
        let hashes = [("M", &rows), ("Other", &rows), ("Other", &without)].map(|(module, rows)| {
            let header = Header { module: module.into(), origin: artifact::Origin::Built, base: [0; 32], direct: vec![] };
            (module, store_for_test(&dir, &header, &[], &[(Section::Constants, &imported), (Section::Kernel, &kernel), (Section::Rows, rows)]).unwrap())
        });

        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        input.name_native_module(0, "M").unwrap();
        input.name_native_module(1, "N").unwrap();
        let section = *blake3::hash(&kernel).as_bytes();
        let entry = |index, name, imports| Module { index, name, toolchain: [0; 32], imports, partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        input.import_module_artifact(&entry(0, "M", &[]), &kernel, section).unwrap();
        let mut importer = Kernel::from_input(input);
        let from = [leap_kernel::parse::artifact::Import { module: 0, hash: section }];
        let entered = importer.input.begin_module_artifact(&entry(1, "N", &from)).unwrap();
        // `M.ax` is only in a proof: no term of the kernel section says of which module it is.
        let (is_true, by_ax) = (st.cnst(truth, &[]), st.cnst(ax, &[]));
        let bound = st.bvar(0);
        let same = st.lam(Name::ANON, BI::Default, is_true, bound);
        let through = st.app(same, by_ax);
        let theorem = |name, value: Expr| Const { name, lparams: vec![], ty: is_true, kind: K::Thm { value: value.into(), all: Block::Alone }, unsafe_: false };
        let by_lemma = st.cnst(lemma, &[]);
        let own = [theorem(lemma, by_ax), theorem(thm, through)];
        importer.check_finished(&st, &own.iter().collect::<Vec<_>>()).unwrap();
        let own_kernel = importer.input.commit_module_artifact(entered, &entry(1, "N", &from), Provenance::Source).unwrap().bytes;

        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        let mut modules = Modules::empty();
        let (i, o) = (modules.add_module(m, &[], true), modules.add_module(other, &[], true));
        let one = modules.add_module(n, &[(i, true, false, false)], true);
        let two = modules.add_module(meta.st.names.of("Two"), &[(i, true, false, false), (o, true, false, false)], true);
        meta.modules = Some(modules);
        meta.enter_module(m);
        for c in &constants { meta.add_const(c.clone(), Exported::AsIs); }
        meta.enter_module(other);
        meta.add_const(constants.iter().find(|c| c.name == ax).unwrap().clone(), Exported::AsIs);
        let x = meta.st.names.of("x");
        let kv = meta.st.kv(&[(x, crate::expr::KVal::Bool(true))]);
        let dressed = { let (f, a) = (meta.st.lam(x, BI::Implicit, is_true, bound), meta.st.mdata(kv, by_ax)); meta.st.app(f, a) };
        let nobody = meta.st.cnst(nobody, &[]);
        let check = |meta: &mut Meta, module: u32, order: &[usize], value: Expr| {
            let bytes = listing(&meta.st, &[theorem(lemma, by_ax), theorem(thm, value)]);
            // By their positions in `hashes`: `Other` is one of the last two.
            let modules = vec![hashes[0], hashes[if order.contains(&2) { 2 } else { 1 }]];
            let mut imports = Stored { dir: &dir, modules, closure: order.iter().map(|&i| u32::from(i > 0)).collect(), of: vec![] };
            super::check("N", Route::Built, &bytes, &own_kernel, &[], &mut imports, meta, module, false).map(|checked| checked.compared)
        };
        let found = |proofs, chosen, ambiguous| Ok(Compared { recorded: 2, imported: 0, proofs, chosen, ambiguous });
        let another = Err("the module lists N.thm with another proof than the kernel has".into());
        for value in [through, dressed] { assert_eq!(check(&mut meta, one, &[0], value), found(2, 0, 0)); }
        for value in [by_ax, by_lemma, same, nobody] { assert_eq!(check(&mut meta, one, &[0], value), another); }
        // Where another import has an `M.ax` too, a proof with one is the kernel's when it is with either.
        for order in [[1, 0], [0, 1]] {
            assert_eq!(check(&mut meta, two, &order, through), found(2, 2, 0));
            assert_eq!(check(&mut meta, two, &order, by_ax), another);
        }
        assert_eq!(check(&mut meta, two, &[1, 0], by_lemma), another);
        // It isn't one of several where the other import has no row of it, whichever is last.
        for order in [[0, 2], [2, 0]] {
            assert_eq!(check(&mut meta, two, &order, through), found(2, 0, 0));
            assert_eq!(check(&mut meta, two, &order, by_ax), another);
        }
        // A theorem without a row must have the proof an import's kernel section has, by the constants that import sees.
        let proved = constants.iter().find(|c| matches!(c.kind, K::Thm { .. })).unwrap().clone();
        let mut check_taken = |meta: &mut Meta, module: u32, order: &[usize], value: Expr| {
            let bytes = listing(&meta.st, &[theorem(lemma, by_ax), theorem(thm, through), Const { kind: K::Thm { value: value.into(), all: Block::Alone }, ..proved.clone() }]);
            let modules = vec![hashes[0], hashes[if order.contains(&2) { 2 } else { 1 }]];
            let mut imports = Stored { dir: &dir, modules, closure: order.iter().map(|&i| u32::from(i > 0)).collect(), of: vec![] };
            super::check("N", Route::Built, &bytes, &own_kernel, &[], &mut imports, meta, module, false).map(|checked| checked.compared)
        };
        assert_eq!(check_taken(&mut meta, one, &[0], by_ax), Ok(Compared { recorded: 2, imported: 1, proofs: 3, ..Compared::default() }));
        for value in [through, same, nobody] {
            assert_eq!(check_taken(&mut meta, one, &[0], value), Err("the module lists M.thm with another proof than an import has".into()));
        }
        // Nor does the environment decide it: it can be without a constant the kernel has.
        meta.env.unlist(ax, |_| false);
        assert!(meta.imported_positions(one, ax).is_empty());
        assert_eq!(check(&mut meta, one, &[0], through), found(2, 0, 0));
        assert_eq!(check(&mut meta, one, &[0], by_ax), another);
        assert_eq!(check(&mut meta, two, &[1, 0], through), found(2, 2, 0));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// Modules the kernel took one after the other, in a store and but for the last in an environment.
    struct Built {
        dir: std::path::PathBuf,
        stored: Vec<(&'static str, Hash)>,
        /// The last one's kernel section.
        kernel: Vec<u8>,
        /// The constants of each.
        listed: Vec<Vec<Const>>,
        meta: Meta,
        index: Vec<u32>,
        /// What the kernel took of the last module's as an import's.
        redeclared: Vec<WireName>,
    }

    /// Of each module the name, the imports, an inductive type and other constants, which it has first.
    fn built(name: &str, mut st: Store, modules: &[(&'static str, &[u32], &[Const], Vec<Const>)]) -> Built {
        let dir = std::env::temp_dir().join(format!("leap-recorded-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        for (i, module) in modules.iter().enumerate() { input.name_native_module(i as u32, module.0).unwrap(); }
        let (mut stored, mut sections, mut listed, mut kernel, mut redeclared) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (i, (name, imports, block, others)) in modules.iter().enumerate() {
            let direct: Vec<_> = imports.iter().map(|&j| leap_kernel::parse::artifact::Import { module: j, hash: sections[j as usize] }).collect();
            let entry = Module { index: i as u32, name, toolchain: [0; 32], imports: &direct, partial_axioms: &[], expose_all: true, expose_private_of: &[] };
            let mut session = Kernel::from_input(input);
            let entered = session.input.begin_module_artifact(&entry).unwrap();
            session.check_finished(&st, &others.iter().collect::<Vec<_>>()).unwrap();
            let mut constants = others.clone();
            if !block.is_empty() { constants.extend(session.inductive(&mut st, block).unwrap()); }
            kernel = session.input.commit_module_artifact(entered, &entry, Provenance::Source).unwrap().bytes;
            redeclared = session.to.redeclared;
            input = session.input;
            sections.push(*blake3::hash(&kernel).as_bytes());
            let bytes = listing(&st, &constants);
            let rows = super::compare(&bytes, &kernel, &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![], of: vec![] }).unwrap().rows.encode();
            let header = Header { module: name.to_string(), origin: artifact::Origin::Built, base: [0; 32], direct: vec![] };
            stored.push((*name, store_for_test(&dir, &header, &[], &[(Section::Constants, &bytes), (Section::Kernel, &kernel), (Section::Rows, &rows)]).unwrap()));
            listed.push(constants);
        }
        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        let mut known = Modules::empty();
        let index: Vec<u32> = modules.iter().map(|(name, imports, ..)| {
            let name = meta.st.names.of(name);
            known.add_module(name, &imports.iter().map(|&j| (j, true, false, false)).collect::<Vec<_>>(), true)
        }).collect();
        meta.modules = Some(known);
        for ((name, ..), constants) in modules.iter().zip(&listed).take(modules.len() - 1) {
            let name = meta.st.names.of(name);
            meta.enter_module(name);
            for c in constants { meta.add_const(c.clone(), Exported::AsIs); }
        }
        Built { dir, stored, kernel, listed, meta, index, redeclared }
    }

    /// Where two imports have each of a proof's constants, it is compared with every choice, but for more than 256 of them.
    #[test]
    fn a_proof_is_compared_with_each_imports_constants() {
        let mut st = Store::empty();
        let p = st.names.of("p");
        let of_p = st.cnst(p, &[]);
        let names: Vec<Name> = (0..9).map(|i| st.names.of(&format!("c{i}"))).collect();
        let axioms: Vec<Const> = names.iter().map(|&name| Const { name, lparams: vec![], ty: of_p, kind: K::Axiom, unsafe_: false }).collect();
        // The proofs with the first eight, and with all nine, and another with eight.
        let mut proof = |names: &[Name]| names.iter().fold(of_p, |f, &c| { let c = st.cnst(c, &[]); st.app(f, c) });
        let proofs = [proof(&names[..8]), proof(&names), proof(&names[1..])];
        let theorems: Vec<Const> = proofs.iter().enumerate().map(|(i, &value)| {
            Const { name: st.names.num(Name::ANON, i as u64), lparams: vec![], ty: of_p, kind: K::Thm { value: value.into(), all: Block::Alone }, unsafe_: false }
        }).collect();
        let dir = std::env::temp_dir().join(format!("leap-recorded-choices-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let imported = listing(&st, &axioms);
        // The rows of `L` in the listing's order, those of `R` in the other.
        let modules = [("L", false), ("R", true)].map(|(module, reversed)| {
            let rows = Rows::of((0..9).map(|i| Some(if reversed { 8 - i } else { i })), vec![]).encode();
            let header = Header { module: module.into(), origin: artifact::Origin::Built, base: [0; 32], direct: vec![] };
            (module, store_for_test(&dir, &header, &[], &[(Section::Constants, &imported), (Section::Kernel, b"kernel"), (Section::Rows, &rows)]).unwrap())
        });
        let bytes = listing(&st, &theorems);
        let section = ConstSection::parse(&bytes).unwrap();
        let levels = proofs::levels(&section);
        let ids: Vec<u32> = names.iter().map(|&name| (0..section.name_count() as u32).find(|&id| section.find_name(id, &st.names) == Some(name)).unwrap()).collect();
        let of_type = (0..section.name_count() as u32).find(|&id| section.find_name(id, &st.names) == Some(p)).unwrap();
        // The fingerprint of the proof of a theorem with the constants of `R` for the bits of `choice`.
        let recorded = |theorem: usize, choice: u32| {
            let mut places = ById::Few(FxHashMap::default());
            places.set(of_type, Place { doubt: Doubt::Sure, module: "N", row: 0 });
            for (i, &id) in ids.iter().enumerate() {
                let i = i as u32;
                let (module, row) = if choice >> i & 1 == 1 { ("R", 8 - i) } else { ("L", i) };
                places.set(id, Place { doubt: Doubt::Sure, module, row });
            }
            let node = section.proof(theorem).unwrap();
            let prints = proofs::fingerprints(&section, &levels, &places, Nodes::Below(&proofs::below(&section, [node]).0));
            prints.of(node)
        };
        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        meta.modules = Some(Modules::empty());
        let own = { let mut rows = ById::Few(FxHashMap::default()); rows.set(of_type, 0); Own { module: "N", rows, below: None } };
        let others: Vec<(u32, Option<(&str, u32)>)> = ids.iter().map(|&id| (id, None)).collect();
        let verdict = |theorem: usize, print: u128| {
            let mut imports = Stored { dir: &dir, modules: modules.to_vec(), closure: vec![0, 1], of: vec![] };
            judge(&section, &levels, &[(section.proof(theorem).unwrap(), print)], &own, &others, &mut imports, &meta, 0).unwrap()[0]
        };
        for choice in [0b1111_1111, 0, 1, 0b1000_0000, 0b0101_1010] { assert_eq!(verdict(0, recorded(0, choice)), Verdict::Same { chosen: true }, "{choice:b}"); }
        assert_eq!(verdict(0, recorded(2, 0)), Verdict::Other);
        // The kernel's own choice is asked first, whatever the number.
        assert_eq!(verdict(1, recorded(1, 0b1_1111_1111)), Verdict::Same { chosen: true });
        for print in [recorded(1, 0), recorded(2, 0)] { assert_eq!(verdict(1, print), Verdict::Unknown); }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A module lists a theorem of an import's without a row. Its proof has the constants the import sees, which the module can
    /// see others of.
    #[test]
    fn a_proof_taken_from_an_import_has_the_constants_that_import_sees() {
        let mut st = Store::empty();
        let [p, ax, h, t, own] = ["P", "ax", "h", "M.t", "N.own"].map(|n| st.names.of(n));
        let prop = st.prop();
        let [of_p, by_ax, by_h] = [p, ax, h].map(|n| st.cnst(n, &[]));
        let theorem = |name, value: Expr| Const { name, lparams: vec![], ty: of_p, kind: K::Thm { value: value.into(), all: Block::Alone }, unsafe_: false };
        let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: K::Axiom, unsafe_: false };
        let bound = st.bvar(0);
        let same = st.lam(Name::ANON, BI::Default, of_p, bound);
        let through = st.app(same, by_h);
        let Built { dir, stored, kernel, listed, mut meta, index, .. } = built("taken", st, &[
            ("Base", &[], &[], vec![axiom(p, prop), axiom(ax, of_p)]),
            ("A", &[0], &[], vec![theorem(h, by_ax)]),
            ("Z", &[0], &[], vec![theorem(h, by_ax)]),
            // `A`'s `h`: it doesn't import `Z`.
            ("M", &[1], &[], vec![theorem(t, by_h)]),
            // `Z`'s `h`, the last in the canonical order.
            ("N", &[3, 2], &[], vec![theorem(own, by_h)]),
        ]);
        let mut check = |taken: Expr| {
            let bytes = listing(&meta.st, &[listed[4][0].clone(), theorem(t, taken)]);
            let of = vec![vec![], vec![0], vec![0], vec![0, 1], vec![]];
            super::check("N", Route::Built, &bytes, &kernel, &[], &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![0, 1, 3, 2], of }, &mut meta, index[4], false).map(|checked| checked.compared)
        };
        assert_eq!(check(by_h), Ok(Compared { recorded: 1, imported: 1, proofs: 2, chosen: 1, ambiguous: 0 }));
        for other in [by_ax, through, same] {
            assert_eq!(check(other), Err("the module lists M.t with another proof than an import has".into()));
        }
        // A cached module is asked before the kernel takes it again: by its own rows, and by what the environment has.
        let theirs = Rows { count: 1, moved: vec![], theorems: vec![] }.encode();
        let both = Rows { count: 2, moved: vec![], theorems: vec![] }.encode();
        let mut stale = |taken: Expr, rows: &[u8]| {
            let bytes = listing(&meta.st, &[listed[4][0].clone(), theorem(t, taken)]);
            let of = vec![vec![], vec![0], vec![0], vec![0, 1], vec![]];
            takes_another_proof("N", &bytes, rows, &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![0, 1, 3, 2], of }, &meta, index[4])
        };
        for rows in [&theirs, &both] {
            assert_eq!(stale(by_h, rows), Ok(false));
            for other in [by_ax, through, same] { assert_eq!(stale(other, rows), Ok(true)); }
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// The kernel makes a nested type's recursors with the constants the container's constructor has. Those can be another module's
    /// than the ones of the same names in a proof beside them.
    #[test]
    fn a_recursor_can_have_another_modules_constant_than_a_proof() {
        let mut st = Store::empty();
        let names = ["P", "ax", "F", "h", "A.Carrier", "A.Carrier.mk", "N.Tree", "N.Tree.node", "N.result"].map(|n| st.names.of(n));
        let [p, ax, f, h, carrier, mk, tree, node, result] = names;
        let one = st.lv.succ(crate::level::LevelStore::ZERO);
        let (prop, ty) = (st.prop(), st.sort(one));
        let constant = |name, ty, kind| Const { name, lparams: vec![], ty, kind, unsafe_: false };
        let arrow = |st: &mut Store, a, b| st.pi(Name::ANON, BI::Default, a, b);
        let (of_p, by_ax, by_h) = (st.cnst(p, &[]), st.cnst(ax, &[]), st.cnst(h, &[]));
        let family = arrow(&mut st, of_p, ty);
        let theorem = |name, value: Expr| constant(name, of_p, K::Thm { value: value.into(), all: Block::Alone });
        let carried = {
            let (of_carrier, of_f, bound, outer) = (st.cnst(carrier, &[]), st.cnst(f, &[]), st.bvar(1), st.bvar(2));
            let (tagged, whole) = (st.app(of_f, by_h), st.app(of_carrier, outer));
            let filled = arrow(&mut st, bound, whole);
            let filled = arrow(&mut st, tagged, filled);
            [
                constant(carrier, arrow(&mut st, ty, ty), K::Induct { nparams: 1, nindices: 0, all: vec![carrier], ctors: vec![mk], is_rec: false, flags: crate::env::InductFlags { has_large_elim: true, ..Default::default() }, nnested: 0 }),
                constant(mk, arrow(&mut st, ty, filled), K::Ctor { induct: carrier, cidx: 0, nparams: 1, nfields: 2 }),
            ]
        };
        let nested = {
            let (of_carrier, of_tree) = (st.cnst(carrier, &[]), st.cnst(tree, &[]));
            let inner = st.app(of_carrier, of_tree);
            [
                constant(tree, ty, K::Induct { nparams: 0, nindices: 0, all: vec![tree], ctors: vec![node], is_rec: true, flags: crate::env::InductFlags { has_large_elim: true, ..Default::default() }, nnested: 1 }),
                constant(node, arrow(&mut st, inner, of_tree), K::Ctor { induct: tree, cidx: 0, nparams: 0, nfields: 1 }),
            ]
        };
        // `A` and `Z` each have an `h`. `N` sees `Z`'s, the last in the canonical order.
        let Built { dir, stored, kernel, mut listed, mut meta, index, .. } = built("recursor", st, &[
            ("Base", &[], &[], vec![constant(p, prop, K::Axiom), constant(ax, of_p, K::Axiom), constant(f, family, K::Axiom)]),
            ("A", &[0], &carried, vec![theorem(h, by_ax)]),
            ("Z", &[0], &[], vec![theorem(h, by_ax)]),
            ("N", &[1, 2], &nested, vec![theorem(result, by_h)]),
        ]);
        let own = listed.pop().unwrap();
        // The recursors have `A`'s `h` alone.
        let bytes = listing(&meta.st, &own);
        let found = super::compare(&bytes, &kernel, &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![], of: vec![] }).unwrap();
        assert_eq!(found.others.iter().filter_map(|(_, place)| *place).filter(|(module, _)| *module != "Base").map(|(module, _)| module).collect::<rustc_hash::FxHashSet<_>>(), ["A"].into_iter().collect());
        let mut check = |own: &[Const]| {
            let bytes = listing(&meta.st, own);
            super::check("N", Route::Built, &bytes, &kernel, &[], &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![0, 1, 2], of: vec![] }, &mut meta, index[3], false).map(|checked| checked.compared)
        };
        assert_eq!(check(&own), Ok(Compared { recorded: own.len(), imported: 0, proofs: 1, chosen: 1, ambiguous: 0 }));
        let mut changed = own.clone();
        changed[0] = theorem(result, by_ax);
        assert_eq!(check(&changed), Err("the module lists N.result with another proof than the kernel has".into()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// Where one import has a theorem and another an axiom of its name, the kernel sees the theorem, whatever the order. So a module can
    /// declare the theorem again, and list it, but not the axiom.
    #[test]
    fn a_theorem_is_seen_over_an_axiom_of_another_import() {
        for (case, (theorem_first, reversed)) in [(true, false), (true, true), (false, false), (false, true)].into_iter().enumerate() {
            let mut st = Store::empty();
            let [p, ax, other, h] = ["P", "ax", "other", "h"].map(|n| st.names.of(n));
            let (prop, of_p) = (st.prop(), st.cnst(p, &[]));
            let (by_ax, by_other) = (st.cnst(ax, &[]), st.cnst(other, &[]));
            let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: K::Axiom, unsafe_: false };
            let proved = |value: Expr| Const { kind: K::Thm { value: value.into(), all: Block::Alone }, ..axiom(h, of_p) };
            let (first, last) = if theorem_first { (proved(by_ax), axiom(h, of_p)) } else { (axiom(h, of_p), proved(by_ax)) };
            let imports: &[u32] = if reversed { &[2, 1] } else { &[1, 2] };
            let Built { dir, stored, kernel, mut meta, index, redeclared, .. } = built(&format!("over-{case}"), st, &[
                ("Base", &[], &[], vec![axiom(p, prop), axiom(ax, of_p), axiom(other, of_p)]),
                ("A", &[0], &[], vec![first]),
                ("Z", &[0], &[], vec![last]),
                ("N", imports, &[], vec![proved(by_ax)]),
            ]);
            assert_eq!(redeclared, [crate::kernel::worker::wire_name(&meta.st.names, h)]);
            let mut check = |c: Const, redeclared: &[WireName]| {
                let bytes = listing(&meta.st, &[c]);
                let of = vec![vec![], vec![0], vec![0], vec![]];
                super::check("N", Route::Built, &bytes, &kernel, redeclared, &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![0, 1, 2], of }, &mut meta, index[3], false).map(|checked| checked.compared)
            };
            let what = format!("the theorem in {}, the imports {imports:?}", if theorem_first { "A" } else { "Z" });
            assert_eq!(check(proved(by_ax), &redeclared), Ok(Compared { imported: 1, proofs: 1, ..Compared::default() }), "{what}");
            assert_eq!(check(proved(by_other), &redeclared), Err("the module lists h with another proof than an import has".into()), "{what}");
            for redeclared in [&[][..], &redeclared] {
                assert!(check(axiom(h, of_p), redeclared).is_err_and(|e| e.starts_with("the module lists h as Recorded")), "an axiom, {what}");
            }
            std::fs::remove_dir_all(&dir).unwrap();
        }
    }

    /// A proof has the theorem of a name that another import has an axiom of. That is no choice to try, however many such names there are.
    #[test]
    fn a_proof_has_the_theorems_over_the_axioms() {
        let mut st = Store::empty();
        let [p, ax, alt, goal] = ["P", "ax", "alt", "goal"].map(|n| st.names.of(n));
        let names: Vec<Name> = (0..9).map(|i| st.names.of(&format!("h{i}"))).collect();
        let (prop, of_p, by_ax, by_alt) = (st.prop(), st.cnst(p, &[]), st.cnst(ax, &[]), st.cnst(alt, &[]));
        let axiom = |name, ty| Const { name, lparams: vec![], ty, kind: K::Axiom, unsafe_: false };
        let theorem = |name, value: Expr| Const { kind: K::Thm { value: value.into(), all: Block::Alone }, ..axiom(name, of_p) };
        let mut proof = |start: Expr| names.iter().fold(start, |e, &h| {
            let (f, h) = (st.lam(Name::ANON, BI::Default, of_p, e), st.cnst(h, &[]));
            st.app(f, h)
        });
        let (proof, another) = (proof(by_ax), proof(by_alt));
        let Built { dir, stored, kernel, mut meta, index, .. } = built("theorems", st, &[
            ("Base", &[], &[], vec![axiom(p, prop), axiom(ax, of_p), axiom(alt, of_p)]),
            ("A", &[0], &[], names.iter().map(|&h| theorem(h, by_ax)).collect()),
            ("Z", &[0], &[], names.iter().map(|&h| axiom(h, of_p)).collect()),
            ("N", &[1, 2], &[], vec![theorem(goal, proof)]),
        ]);
        let mut check = |value| {
            let bytes = listing(&meta.st, &[theorem(goal, value)]);
            super::check("N", Route::Built, &bytes, &kernel, &[], &mut Stored { dir: &dir, modules: stored.clone(), closure: vec![0, 1, 2], of: vec![] }, &mut meta, index[3], false).map(|checked| checked.compared)
        };
        assert_eq!(check(proof), Ok(Compared { recorded: 1, proofs: 1, ..Compared::default() }));
        assert_eq!(check(another), Err("the module lists goal with another proof than the kernel has".into()));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A constant without a row must be the one an import has, the same in type and value.
    #[test]
    fn a_constant_without_a_row_must_be_an_imports() {
        let (st, constants, kernel) = module();
        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        let [import, stranger, current] = ["Import", "Stranger", "M"].map(|n| meta.st.names.of(n));
        let mut modules = Modules::empty();
        let i = modules.add_module(import, &[], true);
        modules.add_module(stranger, &[], true);
        let m = modules.add_module(current, &[(i, true, false, false)], true);
        meta.modules = Some(modules);
        let [had, proved, other, alone] = ["Import.had", "Import.proved", "Stranger.other", "M.alone"].map(|n| meta.st.names.of(n));
        let one = Const { name: had, ..constants.last().unwrap().clone() };
        meta.enter_module(import);
        meta.add_const(one.clone(), Exported::AsIs);
        let K::Opaque { value, .. } = one.kind else { unreachable!() };
        meta.add_const(Const { name: proved, kind: K::Thm { value: value.into(), all: Block::Alone }, ..one.clone() }, Exported::AsIs);
        meta.enter_module(stranger);
        meta.add_const(Const { name: other, ..one.clone() }, Exported::AsIs);
        meta.enter_module(current);
        let mut check = |c: &Const, redeclared: &[Name]| {
            let bytes = listing(&meta.st, &constants.iter().chain([c]).cloned().collect::<Vec<_>>());
            let redeclared: Vec<WireName> = redeclared.iter().map(|&n| crate::kernel::worker::wire_name(&meta.st.names, n)).collect();
            super::check("M", Route::Built, &bytes, &kernel, &redeclared, &mut Alone, &mut meta, m, false).map(|checked| checked.compared)
        };
        let taken = Ok(Compared { recorded: 17, imported: 1, proofs: 1, ..Compared::default() });
        assert_eq!(check(&one, &[]), taken);
        // Another type or value, whatever the kernel said.
        for (changed, what) in [(Const { ty: value, ..one.clone() }, "type"), (Const { kind: K::Opaque { value: one.ty, all: Block::Alone }, ..one.clone() }, "value")] {
            assert_eq!(check(&changed, &[]), Err("the module lists Import.had, which the kernel doesn't have, and an import has another one".into()));
            assert_eq!(check(&changed, &[other]).unwrap_err(), check(&changed, &[]).unwrap_err());
            assert_eq!(check(&changed, &[had]), Err(format!("the module lists Import.had with another {what} than an import has")));
        }
        // Another block, which the kernel doesn't have of an opaque constant: only it can say that it had this one.
        let block = Const { kind: K::Opaque { value, all: Block::Mutual(vec![had, proved]) }, ..one.clone() };
        assert_eq!(check(&block, &[]), Err("the module lists Import.had, which the kernel doesn't have, and an import has another one".into()));
        assert_eq!(check(&block, &[had]), taken);
        // Another safety or kind, whatever the kernel said.
        for changed in [Const { unsafe_: true, ..one.clone() }, Const { kind: K::Axiom, ..one.clone() },
            Const { kind: K::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: true }, ..one.clone() }] {
            assert!(check(&changed, &[had]).unwrap_err().starts_with("the module lists Import.had as"));
        }
        // An import's theorem can stand for an axiom a module gives, but not for one it lists.
        let thm = |c: &Const| Const { name: proved, kind: K::Thm { value: value.into(), all: Block::Alone }, ..c.clone() };
        for redeclared in [&[][..], &[proved]] {
            assert!(check(&Const { kind: K::Axiom, ..thm(&one) }, redeclared).unwrap_err().starts_with("the module lists Import.proved as"));
        }
        // No import's: a module's that this one doesn't import, or nobody's.
        for name in [other, alone] {
            assert!(check(&Const { name, ..one.clone() }, &[name]).unwrap_err().ends_with("which neither the kernel nor an import has"));
        }
    }

    /// Two imports can each have one of a name: the kernel's word stands for a constant listed as both have it, with the terms
    /// of one of them.
    #[test]
    fn a_constant_two_imports_have_must_be_recorded_as_both_do() {
        let (st, constants, kernel) = module();
        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        let [left, right, current] = ["Left", "Right", "M"].map(|n| meta.st.names.of(n));
        let mut modules = Modules::empty();
        let (l, r) = (modules.add_module(left, &[], true), modules.add_module(right, &[], true));
        let m = modules.add_module(current, &[(l, true, false, false), (r, true, false, false)], true);
        meta.modules = Some(modules);
        let [mixed, two] = ["mixed", "two"].map(|n| meta.st.names.of(n));
        let one = constants.last().unwrap().clone();
        let K::Opaque { value, .. } = one.kind else { unreachable!() };
        let opaque = |name, value| Const { name, kind: K::Opaque { value, all: Block::Alone }, ..one.clone() };
        for (module, constants) in [(left, [opaque(mixed, value), opaque(two, value)]), (right, [Const { kind: K::Axiom, ..opaque(mixed, value) }, opaque(two, one.ty)])] {
            meta.enter_module(module);
            for c in constants { meta.add_const(c, Exported::AsIs); }
        }
        meta.enter_module(current);
        assert_eq!([mixed, two].map(|n| meta.imported_constants(m, n).len()), [2, 2]);
        let mut check = |c: &Const| {
            let bytes = listing(&meta.st, &constants.iter().chain([c]).cloned().collect::<Vec<_>>());
            let redeclared = [crate::kernel::worker::wire_name(&meta.st.names, c.name)];
            super::check("M", Route::Built, &bytes, &kernel, &redeclared, &mut Alone, &mut meta, m, false).map(|checked| checked.compared)
        };
        // The one the module sees, as it is, needs no word of the kernel's; the other does, and both must be recorded alike.
        let seen: Vec<bool> = [opaque(mixed, value), Const { kind: K::Axiom, ..opaque(mixed, value) }].iter().map(|c| check(c).is_ok()).collect();
        assert_eq!(seen.iter().filter(|&&ok| ok).count(), 1, "{seen:?}");
        for value in [value, one.ty] { assert!(check(&opaque(two, value)).is_ok()); }
        let ax = constants.iter().find_map(|c| if let K::Thm { value, .. } = &c.kind { value.get_ready() } else { None }).unwrap();
        assert_eq!(check(&opaque(two, ax)), Err("the module lists two with another value than an import has".into()));
    }

    /// What the original of a module's stand-in had is no import's, whatever the kernel said: importers have the stand-in's.
    /// A module's own constants, or those of the original it stands in for, are none either.
    #[test]
    fn an_imports_constant_is_its_stand_ins() {
        let (st, constants, kernel) = module();
        let mut meta = Meta::new(st, Env::new(vec![]), Default::default());
        let [import, current] = ["Import", "M"].map(|n| meta.st.names.of(n));
        let mut modules = Modules::empty();
        let i = modules.add_module(import, &[], true);
        let original = modules.add_module(current, &[(i, true, false, false)], true);
        meta.modules = Some(modules);
        let [dropped, kept, gone, before, own] = ["Import.dropped", "Import.kept", "Import.gone", "M.before", "M.own"].map(|n| meta.st.names.of(n));
        let one = |name| Const { name, ..constants.last().unwrap().clone() };
        let add = |meta: &mut Meta, module: u32, name: Name| {
            meta.modules.as_mut().unwrap().current = Some(module);
            meta.add_const(one(name), Exported::AsIs);
        };
        add(&mut meta, i, dropped);
        add(&mut meta, original, before);
        let import = meta.modules.as_mut().unwrap().stand_in(i);
        add(&mut meta, import, kept);
        let m = meta.modules.as_mut().unwrap().stand_in(original);
        add(&mut meta, m, own);
        let mut check = |name: Name, redeclared: &[Name]| {
            let bytes = listing(&meta.st, &constants.iter().cloned().chain([one(name)]).collect::<Vec<_>>());
            let redeclared: Vec<WireName> = redeclared.iter().map(|&n| crate::kernel::worker::wire_name(&meta.st.names, n)).collect();
            super::check("M", Route::Built, &bytes, &kernel, &redeclared, &mut Alone, &mut meta, m, false).map(|checked| checked.compared)
        };
        assert_eq!(check(kept, &[]), Ok(Compared { recorded: 17, imported: 1, proofs: 1, ..Compared::default() }));
        for name in [dropped, before, own] {
            for redeclared in [&[][..], &[name]] {
                assert!(check(name, redeclared).unwrap_err().ends_with("which neither the kernel nor an import has"));
            }
        }
        // A constant that was discarded has no module.
        let first = meta.env.len();
        add(&mut meta, import, gone);
        assert_eq!(meta.imported_constants(m, gone).len(), 1);
        meta.modules.as_mut().unwrap().rollback_module_consts(import, first);
        assert!(meta.imported_constants(m, gone).is_empty());
    }

    /// Readers take a constant's name and arity from the index or from the record: a listing in which the two differ is refused.
    #[test]
    fn the_index_and_the_records_of_a_listing_must_agree() {
        let (st, constants, kernel) = module();
        let bytes = listing(&st, &constants);
        let words = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        let (index, offsets, records) = (words(8 + 4 * 14), words(8 + 4 * 20), words(8 + 4 * 21));
        for i in 0..constants.len() {
            for at in [index + 8 * i, index + 8 * i + 4, records + words(offsets + 4 * i)] {
                let mut changed = bytes.clone();
                changed[at] ^= 1;
                assert!(compare(&changed, &kernel).is_err(), "constant {i}, byte {at}");
            }
        }
        let safe = constants.iter().position(|c| !c.lparams.is_empty() && matches!(c.kind, K::Def { .. })).unwrap();
        let mut changed = bytes.clone();
        changed[index + 8 * safe + 4] = 0;
        assert_eq!(compare(&changed, &kernel).err(), Some("the module's index lists M.safe otherwise than its record".into()));
    }

    /// The kernel section too has a declaration's number of universe parameters twice: in its directory and with the declaration.
    #[test]
    fn the_directory_and_the_declarations_of_a_kernel_section_must_agree() {
        let (st, constants, kernel) = module();
        let bytes = listing(&st, &constants);
        // The section up to its directory, as `declarations` reads it.
        let mut r = Reader(&kernel);
        r.bytes(19 + 4 + 33).unwrap();
        r.blob().unwrap();
        for _ in 0..2 { for _ in 0..r.u32().unwrap() { r.blob().unwrap(); r.bytes(32).unwrap(); } }
        let count = r.u32().unwrap() as usize;
        for i in 0..count { r.name(i).unwrap(); }
        for _ in 0..r.u32().unwrap() {
            let rows = match r.byte().unwrap() { 0 => 0, 1 | 2 => 1, _ => 2 };
            r.bytes(8 * rows).unwrap();
        }
        let mut seen = 0;
        for _ in 0..r.u32().unwrap() {
            r.byte().unwrap();
            let members = r.u32().unwrap();
            r.bytes(32).unwrap();
            for _ in 0..members {
                r.row().unwrap();
                if r.flag().unwrap() { r.u32().unwrap(); }
                let mut changed = kernel.clone();
                changed[kernel.len() - r.0.len()] ^= 1;
                assert_eq!(compare(&bytes, &changed).err().as_deref(), Some(LAYOUT));
                r.u32().unwrap();
                seen += 1;
            }
        }
        assert_eq!(seen, constants.len());
    }

    /// Only this file stores a module's artifact raw, after the comparison.
    #[test]
    fn nothing_else_stores_an_artifact_raw() {
        let mut todo = vec![Path::new(env!("CARGO_MANIFEST_DIR")).join("src")];
        let mut found = Vec::new();
        while let Some(dir) = todo.pop() {
            for entry in std::fs::read_dir(dir).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() { todo.push(path); continue; }
                if path.extension().is_some_and(|e| e == "rs") && std::fs::read_to_string(&path).unwrap().contains("store_raw") {
                    found.push(path.file_name().unwrap().to_owned());
                }
            }
        }
        found.sort();
        assert_eq!(found, ["artifact.rs", "recorded.rs"]);
    }

    #[test]
    fn a_section_that_cannot_be_read_whole_is_refused() {
        let (st, constants, kernel) = module();
        let bytes = listing(&st, &constants);
        for len in 0..kernel.len() {
            assert!(compare(&bytes, &kernel[..len]).is_err(), "{len} bytes");
        }
        let longer = [&kernel[..], &[0]].concat();
        assert_eq!(compare(&bytes, &longer).err(), Some("bytes after a kernel section".into()));
    }
}
