//! A module's constants as its artifact lists them against what its kernel section records of them.
//!
//! Importers and `#print axioms` go by the listing, and take each constant in it for what the kernel accepted. So the two
//! must have the same constants, each with the same kind, safety, universe parameters and structure. Types, values and a
//! recursor's rules are not compared here: a listing whose terms differ from those the kernel checked passes.
use crate::artifact::{Checked, Compared};
use crate::build::const_section::ConstSection;
use crate::env::{Const, Hints, Store};
use crate::name::Name;
use rustc_hash::FxHashMap;

/// A name's last component.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Part<'a> {
    Str(&'a str),
    Num(u64),
}

/// What is recorded of a constant but its terms. Names are numbers of [`Names`].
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
    /// What is recorded of the elaborator's constant `c`, its names as `name` numbers them.
    fn of(c: &Const, mut name: impl FnMut(Name, Role) -> u32) -> Self {
        use crate::env::Kind as K;
        let lparams = c.lparams.iter().map(|&n| name(n, Role::Parameter)).collect();
        let mut declaration = |n: Name| name(n, Role::Declaration);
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

    /// The number of the elaborator's name `n`.
    fn interned<'s: 'a>(&mut self, st: &'s Store, n: Name) -> u32 {
        st.names.parts(n).into_iter().fold(0, |prefix, part| self.number(prefix, match part {
            crate::name::Part::Str(s) => Part::Str(st.names.sym_str(s)),
            crate::name::Part::Num(i) => Part::Num(i),
        }))
    }

    /// The elaborator's name numbered `number`, if it has one.
    fn elaborators(&self, st: &Store, number: u32) -> Option<Name> {
        if number == 0 { return Some(Name::ANON); }
        let (prefix, part) = self.parts[number as usize];
        let prefix = self.elaborators(st, prefix)?;
        match part {
            Part::Str(s) => st.names.find_str(prefix, s),
            Part::Num(n) => st.names.find(prefix, crate::name::Part::Num(n)),
        }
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
            declared.push(table.number(names, name));
            if r.flag()? { r.u32()?; }
            r.u32()?;
        }
    }
    for _ in 0..r.u32()? { r.skip_term()?; }
    let declaration = |row: Row| match row {
        Some(i) => declared.get(i as usize).copied().ok_or_else(|| LAYOUT.to_owned()),
        None => Ok(IMPORTED),
    };
    let mut position = FxHashMap::default();
    let mut out = Vec::with_capacity(declared.len());
    for &name in &declared {
        let unsafe_ = r.flag()?;
        let partial = r.flag()?;
        let mut lparams = Vec::new();
        for _ in 0..r.u32()? {
            let id = r.own(len)?;
            lparams.push(table.number(names, id));
        }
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

/// The constants section `constants` and the kernel section `kernel` as a pair to store, once [`compare`] finds that they agree.
pub(crate) fn check<'a, 'e>(constants: &'a [u8], kernel: &'a [u8], st: &Store, imported: impl Fn(Name) -> Vec<&'e Const>) -> Result<Checked<'a>, String> {
    Checked::by(constants, kernel, |constants, kernel| compare(constants, kernel, st, imported))
}

/// Whether the constants section `constants` lists what the kernel section `kernel` records: each constant once, and as the
/// same. The kernel section has no row of a constant the module took from an import, or declared as an import had.
/// `imported` gives the constants of its name that the module's imports have: each must be the same.
fn compare<'e>(constants: &[u8], kernel: &[u8], st: &Store, imported: impl Fn(Name) -> Vec<&'e Const>) -> Result<Compared, String> {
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
    let referred = |name: u32, role: Role| if role == Role::Declaration && row(name).is_none() { IMPORTED } else { name };
    let mut table = Table::new(listing.name_count(), |id| listing.name_part(id));
    let mut listed = rustc_hash::FxHashSet::default();
    let mut from_imports = 0;
    for i in 0..listing.const_count() {
        let name = table.number(&mut names, listing.const_name_and_lparams(i).0);
        if !listed.insert(name) { return Err(format!("the module lists {} twice", names.display(name))); }
        let constant = listing.recorded(i, |id, role| referred(table.number(&mut names, id), role));
        let differs = |has: &str, other: &Recorded, names: &Names| format!("the module lists {} as {constant:?}, {has} {other:?}", names.display(name));
        if let Some(row) = row(name) {
            let kernels = &declared[row as usize].1;
            if constant != *kernels { return Err(differs("the kernel has it as", kernels, &names)); }
            continue;
        }
        from_imports += 1;
        let copies = names.elaborators(st, name).map(&imported).unwrap_or_default();
        if copies.is_empty() { return Err(format!("the module lists {}, which neither the kernel nor an import has", names.display(name))); }
        for copy in copies {
            let copy = Recorded::of(copy, |n, role| referred(names.interned(st, n), role));
            if constant != copy { return Err(differs("an import as", &copy, &names)); }
        }
    }
    let recorded = listed.len() - from_imports;
    if recorded != declared.len() {
        let (name, _) = declared.iter().find(|(name, _)| !listed.contains(name)).expect("a row without a constant");
        return Err(format!("the kernel has {}, which the module doesn't list", names.display(*name)));
    }
    Ok(Compared { recorded, imported: from_imports })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Block, Env, Kind as K, RecRule};
    use crate::kernel::Kernel;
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
        let none = |_| Vec::new();
        assert_eq!(compare(&listing(&st, &constants), &kernel, &st, none), Ok(Compared { recorded: 12, imported: 0 }));
        let mut reversed = constants.clone();
        reversed.reverse();
        assert!(compare(&listing(&st, &reversed), &kernel, &st, none).is_ok());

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
            let error = compare(&listing(&st, &changed), &kernel, &st, none).expect_err(&format!("change {i}, to {name}"));
            assert!(error.contains(&format!("lists {name} as")), "change {i}: {error}");
        }
        let mut renamed = constants.clone();
        renamed[at("M.safe")].lparams = vec![v];
        assert!(compare(&listing(&st, &renamed), &kernel, &st, none).unwrap_err().contains("lists M.safe as"));

        // Each constant once on both sides.
        for i in 0..constants.len() {
            let mut fewer = constants.clone();
            let name = st.names.display(fewer.remove(i).name).to_string();
            assert_eq!(compare(&listing(&st, &fewer), &kernel, &st, none), Err(format!("the kernel has {name}, which the module doesn't list")));
            let mut twice = constants.clone();
            twice.push(constants[i].clone());
            assert_eq!(compare(&listing(&st, &twice), &kernel, &st, none), Err(format!("the module lists {name} twice")));
        }
    }

    #[test]
    fn a_constant_without_a_row_must_be_an_imports() {
        let (mut st, mut constants, kernel) = module();
        let name = st.names.of("Import.p");
        let own = Const { name, ..constants.last().unwrap().clone() };
        constants.push(own.clone());
        let bytes = listing(&st, &constants);
        let found = |copies: Vec<&Const>| compare(&bytes, &kernel, &st, |n| { assert_eq!(n, name); copies.clone() });
        assert_eq!(found(vec![]), Err("the module lists Import.p, which neither the kernel nor an import has".into()));
        assert_eq!(found(vec![&own]), Ok(Compared { recorded: 12, imported: 1 }));
        let partial = Const { kind: K::Def { value: own.ty, hints: Hints::Opaque, all: Block::Alone, partial: true }, ..own.clone() };
        let wild = Const { unsafe_: true, ..own.clone() };
        for other in [&partial, &wild] {
            assert!(found(vec![other]).unwrap_err().starts_with("the module lists Import.p as"));
            assert!(found(vec![&own, other]).unwrap_err().starts_with("the module lists Import.p as"));
        }
    }

    #[test]
    fn a_section_that_cannot_be_read_whole_is_refused() {
        let (st, constants, kernel) = module();
        let bytes = listing(&st, &constants);
        for len in 0..kernel.len() {
            assert!(compare(&bytes, &kernel[..len], &st, |_| Vec::new()).is_err(), "{len} bytes");
        }
        let longer = [&kernel[..], &[0]].concat();
        assert_eq!(compare(&bytes, &longer, &st, |_| Vec::new()), Err("bytes after a kernel section".into()));
    }
}
