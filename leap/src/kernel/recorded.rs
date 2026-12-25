//! A module's constants as its artifact lists them against what its kernel section records of them.
//!
//! Importers and `#print axioms` go by the listing, and take each constant in it for what the kernel accepted. So the two
//! must have the same constants, each with the same kind, safety, universe parameters and structure. Types, values and a
//! recursor's rules are not compared with the kernel's: a listing whose terms differ from those it checked passes. Only a
//! constant the kernel section has no row of is compared with the import's, terms included ([`check`]).
use super::worker::WireName;
use crate::artifact::{self, Hash, Hashed, Header, ImportRef, Section};
use crate::build::const_section::ConstSection;
use crate::env::{Const, Hints};
use crate::meta::Meta;
use rustc_hash::FxHashMap;
use std::path::Path;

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
    Inductive { params: u32, indices: u32, nested: u32, recursive: bool, reflexive: bool, all: Vec<u32>, constructors: Vec<u32> },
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
            K::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => Kind::Inductive {
                params: *nparams, indices: *nindices, nested: *nnested, recursive: *is_rec, reflexive: *reflexive,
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

/// A declaration of another module, whose name the kernel section doesn't have.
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

/// A row of the section's own table (its index), or of an import's.
type Row = Option<u32>;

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
        let slot = self.u32()?;
        let index = self.u32()?;
        Ok((slot == u32::MAX).then_some(index))
    }
    fn rows(&mut self) -> Result<Vec<Row>, String> {
        (0..self.u32()?).map(|_| self.row()).collect()
    }
    fn skip_rows(&mut self) -> Result<(), String> {
        let count = self.u32()? as usize;
        self.bytes(count.checked_mul(8).ok_or(CUT)?).map(|_| ())
    }
    /// The section's own row, below `len`.
    fn own(&mut self, len: usize) -> Result<u32, String> {
        self.row()?.filter(|&i| (i as usize) < len).ok_or_else(|| LAYOUT.into())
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

    fn skip_term(&mut self) -> Result<(), String> {
        let len = match self.byte()? {
            0 => 4,
            1 => 8,
            2 => {
                self.bytes(8)?;
                return self.skip_rows();
            }
            3..=5 => 16,
            6 => 24,
            7 => 20,
            8 => (self.u32()? as usize).checked_mul(4).ok_or(CUT)?,
            9 => self.u32()? as usize,
            _ => return Err(LAYOUT.into()),
        };
        self.bytes(len).map(|_| ())
    }
}

/// The declarations of the kernel section `bytes`: each one's name and what the section records of it.
fn declarations<'a>(bytes: &'a [u8], names: &mut Names<'a>) -> Result<Vec<(u32, Recorded)>, String> {
    let mut r = Reader(bytes);
    if r.bytes(19)? != b"leap-kernel-section" || r.u32()? != 2 { return Err(LAYOUT.into()); }
    r.bytes(32 + 1)?;
    r.blob()?;
    for _direct_then_referenced in 0..2 {
        for _ in 0..r.u32()? {
            r.blob()?;
            r.bytes(32)?;
        }
    }
    let mut parts = Vec::new();
    for i in 0..r.u32()? as usize { parts.push(r.name(i)?); }
    let len = parts.len();
    let mut table = Table::new(len, |id| parts[id as usize]);
    for _ in 0..r.u32()? {
        let rows = match r.byte()? { 0 => 0, 1 | 2 => 1, 3 | 4 => 2, _ => return Err(LAYOUT.into()) };
        r.bytes(8 * rows)?;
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
    for _ in 0..r.u32()? { r.skip_term()?; }
    let declaration = |row: Row| match row {
        Some(i) => declared.get(i as usize).map(|&(name, _)| name).ok_or_else(|| LAYOUT.to_owned()),
        None => Ok(IMPORTED),
    };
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
        r.row()?;
        let kind = match r.byte()? {
            0 => Kind::Axiom,
            1 => {
                r.row()?;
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
                let (recursive, reflexive, nested) = (r.flag()?, r.flag()?, r.u32()?);
                let all = r.rows()?.into_iter().map(declaration).collect::<Result<Vec<_>, _>>()?;
                r.bytes(16)?;
                for (i, &c) in constructors.iter().enumerate() { position.insert(c, i as u32); }
                Kind::Inductive { params, indices, nested, recursive, reflexive, all, constructors }
            }
            4 => {
                let induct = declaration(r.row()?)?;
                let index = *position.get(&name).ok_or("a constructor no inductive type of the kernel section has")?;
                Kind::Constructor { induct, index, params: r.u32()?, fields: r.u32()? }
            }
            5 => {
                let (params, indices, motives, minors) = (r.u32()?, r.u32()?, r.u32()?, r.u32()?);
                let k = r.flag()?;
                r.row()?;
                let mut rules = Vec::new();
                for _ in 0..r.u32()? {
                    rules.push((declaration(r.row()?)?, r.u32()?));
                    r.row()?;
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
        // An opaque constant's body, a theorem's fingerprint, or an inductive type's or constructor's data as declared.
        let kind = match (r.byte()?, kind) {
            (0, kind) if !matches!(kind, Kind::Opaque | Kind::Inductive { .. }) => kind,
            (1, Kind::Opaque) => {
                r.row()?;
                Kind::Opaque
            }
            (2, Kind::Opaque) => {
                r.bytes(16)?;
                Kind::Theorem
            }
            (3, kind @ Kind::Inductive { .. }) => {
                r.bytes(8)?;
                r.skip_rows()?;
                r.skip_rows()?;
                r.bytes(7)?;
                kind
            }
            (4, kind @ Kind::Constructor { .. }) => {
                r.bytes(17)?;
                kind
            }
            _ => return Err(LAYOUT.into()),
        };
        if partial && !matches!(kind, Kind::Definition { .. }) { return Err(LAYOUT.into()); }
        out.push((name, Recorded { lparams, unsafe_, kind }));
    }
    if !r.0.is_empty() { return Err("bytes after a kernel section".into()); }
    Ok(out)
}

/// A module's Constants section with the Kernel section that records the same constants, as [`check`] found them.
pub(crate) struct Checked<'a> {
    constants: &'a [u8],
    kernel: &'a [u8],
    pub(crate) compared: Compared,
}

/// How many constants a module lists that its kernel section records, and that an import has.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Compared {
    pub(crate) recorded: usize,
    pub(crate) imported: usize,
}

/// Store a module's artifact of `header` and `manifest` in `dir`, as [`artifact::store_raw`] does: its Constants and Kernel
/// sections `checked`, the first with its BLAKE3 when the caller has it, and its other sections with theirs.
pub(crate) fn store_module(dir: &Path, header: &Header, manifest: &[ImportRef<'_>], checked: &Checked<'_>, constants: Option<&Hashed<'_>>,
    others: &[(Section, &[u8], Option<Hash>)]) -> std::io::Result<Hash> {
    assert!(others.iter().all(|&(section, _, _)| !matches!(section, Section::Constants | Section::Kernel)), "a module's checked sections come as a pair");
    let mut sections = vec![(Section::Constants, checked.constants, constants.map(|h| h.of_these(checked.constants))), (Section::Kernel, checked.kernel, None)];
    sections.extend_from_slice(others);
    artifact::store_raw(dir, header, manifest, &sections)
}

/// Store an artifact of any sections, for the tests of its readers.
#[cfg(test)]
pub(crate) fn store_for_test(dir: &Path, header: &Header, manifest: &[artifact::Import], sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
    let refs: Vec<ImportRef<'_>> = manifest.iter().map(|i| ImportRef { module: &i.module, hash: i.hash, stand_in: i.stand_in }).collect();
    artifact::store_raw(dir, header, &refs, &sections.iter().map(|&(s, b)| (s, b, None)).collect::<Vec<_>>())
}

/// The constants section `constants` and the kernel section `kernel` of module `m`, which is `module`, as a pair to store,
/// once each constant listed has a row that records the same ([`compare`]), or is an import's.
///
/// The kernel section has no row of a constant the module took from an import, or declared as an import had. The import's
/// must be recorded the same, and either be the same as the listed one, type and value compared, but for a theorem's proof;
/// or the kernel said when it took a declaration of that name, in the session that made this section, that it had it already
/// (`redeclared`). `lossy`: stock's stand-ins come from a lossy export.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check<'a>(module: &str, route: Route, constants: &'a [u8], kernel: &'a [u8], redeclared: &[WireName], meta: &mut Meta, m: u32, lossy: bool) -> Result<Checked<'a>, String> {
    if fault(module, route) {
        return Err(compare(&with_another_safety(constants), kernel).err().expect("a listing with another safety"));
    }
    let (listing, compared, without) = compare(constants, kernel)?;
    for i in without {
        let c = {
            let empty = FxHashMap::default();
            let mut sink = crate::build::const_section::MutStoreSink { st: &mut meta.st, persist: false, renamed: &empty };
            listing.decode_const(i, None, &mut sink, &mut Default::default())
        };
        let own = Recorded::of(&c);
        if meta.imported_constant(m, c.name).is_some_and(|copy| Recorded::of(copy) == own) && meta.is_imported_constant(m, &c, lossy) { continue; }
        let display = || meta.st.names.display(c.name).to_string();
        let copies: Vec<Recorded> = meta.imported_constants(m, c.name).into_iter().map(Recorded::of).collect();
        if copies.is_empty() { return Err(format!("the module lists {}, which neither the kernel nor an import has", display())); }
        if let Some(copy) = copies.iter().find(|&copy| *copy != own) {
            return Err(format!("the module lists {} as {own:?}, an import as {copy:?}", display()));
        }
        if !redeclared.contains(&super::worker::wire_name(&meta.st.names, c.name)) {
            return Err(format!("the module lists {}, which the kernel doesn't have, and an import has another one", display()));
        }
    }
    Ok(Checked { constants, kernel, compared })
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
}

/// The test of what follows a difference (`LEAP_TEST_RECORDED_FAULT`, which only that test sets) names the module that has
/// one: `MODULE`, on every route, or `MODULE:ROUTE`.
fn fault(module: &str, route: Route) -> bool {
    std::env::var("LEAP_TEST_RECORDED_FAULT").is_ok_and(|f| match f.strip_prefix(module) {
        Some(rest) => rest.is_empty() || rest == format!(":{route:?}"),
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

/// Compare what the constants section `constants` lists with what the kernel section `kernel` records: each constant once,
/// and as the same. Also gives the listing, and the constants without a row, by their positions in it.
fn compare<'a>(constants: &'a [u8], kernel: &[u8]) -> Result<(ConstSection<'a>, Compared, Vec<usize>), String> {
    let listing = ConstSection::parse(constants)?;
    let mut names = Names { numbers: FxHashMap::default(), parts: vec![(0, Part::Num(0))] };
    let declared = declarations(kernel, &mut names)?;
    // The kernel's row of a name, by the name's number.
    let mut rows = vec![NONE; names.parts.len()];
    for (i, &(name, _)) in declared.iter().enumerate() {
        if std::mem::replace(&mut rows[name as usize], i as u32) != NONE {
            return Err(format!("the kernel section declares {} twice", names.display(name)));
        }
    }
    let row = |name: u32| rows.get(name as usize).copied().filter(|&i| i != NONE);
    let mut table = Table::new(listing.name_count(), |id| listing.name_part(id));
    let mut without = Vec::new();
    let mut listed = rustc_hash::FxHashSet::default();
    for i in 0..listing.const_count() {
        // Readers take a constant's name and number of universe parameters from the listing's index or from its record.
        let (id, arity) = listing.const_name_and_lparams(i);
        let name = table.number(&mut names, id);
        if (id, arity) != listing.record_name_and_lparams(i) {
            return Err(format!("the module's index lists {} otherwise than its record", names.display(name)));
        }
        if !listed.insert(name) { return Err(format!("the module lists {} twice", names.display(name))); }
        let Some(kernels) = row(name).map(|i| &declared[i as usize].1) else {
            without.push(i);
            continue;
        };
        let constant = listing.recorded(i, |id, role| {
            let name = table.number(&mut names, id);
            if role == Role::Declaration && row(name).is_none() { IMPORTED } else { name }
        });
        if constant != *kernels {
            return Err(format!("the module lists {} as {constant:?}, the kernel has it as {kernels:?}", names.display(name)));
        }
    }
    let recorded = listed.len() - without.len();
    if recorded != declared.len() {
        let (name, _) = declared.iter().find(|(name, _)| !listed.contains(name)).expect("a row without a constant");
        return Err(format!("the kernel has {}, which the module doesn't list", names.display(*name)));
    }
    drop(table);
    Ok((listing, Compared { recorded, imported: without.len() }, without))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Block, Env, Kind as K, RecRule, Store};
    use crate::kernel::Kernel;
    use crate::modules::{Exported, Modules};
    use crate::name::Name;
    use leap_kernel::parse::{Input, artifact::{Module, Provenance}};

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
        let to_tree = st.pi(Name::ANON, crate::expr::BI::Default, tree, tree);
        let block = [
            constant(t, ty, K::Induct { nparams: 0, nindices: 0, all: vec![t], ctors: vec![leaf, node], is_rec: true, reflexive: false, nnested: 0 }),
            constant(leaf, tree, K::Ctor { induct: t, cidx: 0, nparams: 0, nfields: 0 }),
            constant(node, to_tree, K::Ctor { induct: t, cidx: 1, nparams: 0, nfields: 1 }),
        ];
        let others = [
            constant(truth, prop, K::Axiom),
            constant(ax, is_true, K::Axiom),
            Const { lparams: vec![u], ..constant(safe, ty, K::Def { value: prop, hints: Hints::Regular(3), all: Block::Alone, partial: false }) },
            Const { unsafe_: true, ..constant(wild, ty, def(prop, false)) },
            constant(p, ty, K::Def { value: to_q, hints: Hints::Opaque, all: both.clone(), partial: true }),
            constant(q, ty, K::Def { value: to_p, hints: Hints::Opaque, all: both, partial: true }),
            constant(thm, is_true, K::Thm { value: proof.into(), all: Block::Alone }),
            constant(opaque, ty, K::Opaque { value: prop, all: Block::Alone }),
        ];
        let mut kernel = Kernel::from_input(Input::new(std::num::NonZeroUsize::MIN));
        kernel.input.name_native_module(0, "M").unwrap();
        let module = Module { index: 0, name: "M", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let entered = kernel.input.begin_module_artifact(&module).unwrap();
        let mut constants = kernel.inductive(&mut st, &block).unwrap();
        kernel.check_finished(&st, &others.iter().collect::<Vec<_>>()).unwrap();
        constants.extend(others);
        let bytes = kernel.input.commit_module_artifact(entered, &module, Provenance::Source).unwrap().bytes;
        (st, constants, bytes)
    }

    fn listing(st: &Store, constants: &[Const]) -> Vec<u8> {
        crate::build::const_section::write(st, &constants.iter().collect::<Vec<_>>(), &Env::new(vec![]))
    }

    #[test]
    fn a_listing_must_be_what_the_kernel_recorded() {
        let (mut st, constants, kernel) = module();
        let compare = |constants: &[u8], kernel: &[u8]| super::compare(constants, kernel).map(|(_, compared, without)| { assert!(without.is_empty()); compared });
        assert_eq!(compare(&listing(&st, &constants), &kernel), Ok(Compared { recorded: 12, imported: 0 }));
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
            ("M.thm", |c| c.unsafe_ = true),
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
            ("M.T", |c| { let K::Induct { reflexive, .. } = &mut c.kind else { unreachable!() }; *reflexive = true }),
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

    /// A constant without a row must be the one an import has: the same in type and value, or one the kernel took as identical
    /// when it made the section.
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
            super::check("M", Route::Built, &bytes, &kernel, &redeclared, &mut meta, m, false).map(|checked| checked.compared)
        };
        let taken = Ok(Compared { recorded: 12, imported: 1 });
        assert_eq!(check(&one, &[]), taken);
        // Another type or value: only the kernel can say that they are the same.
        for changed in [Const { ty: value, ..one.clone() }, Const { kind: K::Opaque { value: one.ty, all: Block::Alone }, ..one.clone() }] {
            assert_eq!(check(&changed, &[]), Err("the module lists Import.had, which the kernel doesn't have, and an import has another one".into()));
            assert_eq!(check(&changed, &[other]).unwrap_err(), check(&changed, &[]).unwrap_err());
            assert_eq!(check(&changed, &[had]), taken);
        }
        // Another safety or kind, whatever the kernel said.
        for changed in [Const { unsafe_: true, ..one.clone() }, Const { kind: K::Axiom, ..one.clone() },
            Const { kind: K::Def { value, hints: Hints::Opaque, all: Block::Alone, partial: true }, ..one.clone() }] {
            assert!(check(&changed, &[had]).unwrap_err().starts_with("the module lists Import.had as"));
        }
        // An import's theorem can stand for an axiom a module gives, but not for one it lists.
        let thm = |c: &Const| Const { name: proved, kind: K::Thm { value: value.into(), all: Block::Alone }, ..c.clone() };
        assert_eq!(check(&thm(&one), &[]), taken);
        for redeclared in [&[][..], &[proved]] {
            assert!(check(&Const { kind: K::Axiom, ..thm(&one) }, redeclared).unwrap_err().starts_with("the module lists Import.proved as"));
        }
        // No import's: a module's that this one doesn't import, or nobody's.
        for name in [other, alone] {
            assert!(check(&Const { name, ..one.clone() }, &[name]).unwrap_err().ends_with("which neither the kernel nor an import has"));
        }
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
            super::check("M", Route::Built, &bytes, &kernel, &redeclared, &mut meta, m, false).map(|checked| checked.compared)
        };
        assert_eq!(check(kept, &[]), Ok(Compared { recorded: 12, imported: 1 }));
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
                assert!(super::compare(&changed, &kernel).is_err(), "constant {i}, byte {at}");
            }
        }
        let safe = constants.iter().position(|c| !c.lparams.is_empty() && matches!(c.kind, K::Def { .. })).unwrap();
        let mut changed = bytes.clone();
        changed[index + 8 * safe + 4] = 0;
        assert_eq!(super::compare(&changed, &kernel).err(), Some("the module's index lists M.safe otherwise than its record".into()));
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
                assert_eq!(super::compare(&bytes, &changed).err().as_deref(), Some(LAYOUT));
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
            assert!(super::compare(&bytes, &kernel[..len]).is_err(), "{len} bytes");
        }
        let longer = [&kernel[..], &[0]].concat();
        assert_eq!(super::compare(&bytes, &longer).err(), Some("bytes after a kernel section".into()));
    }
}
