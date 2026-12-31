#![forbid(unsafe_code)]
//! `leap export`: a built module's environment as lean4export NDJSON (format 3.1.0), ported from the exporter dean pins
//! (dean-monorepo `lean4export/Export.lean`) so that the same environment gives the same bytes after the header. That
//! matters because dean's declaration cache addresses what the export says, binder names included. Two of stock's
//! choices are easy to miss: terms are numbered up to Lean's `Expr` equality, which ignores binder names and infos, so
//! the first occurrence of a term decides the names every later equal one is written with; and an inductive's
//! recursors come in `NameSet` order, which is `Name.quickCmp`, by name hash first.
//!
//! A theorem that a vlean claim proves ([`crate::claims`]) has no proof to write: its `thm` record has no `value`, and
//! nothing of its certificate is exported for it. The axioms its hidden proof may rest on come before it, with what they
//! use, so that vlean can prove further theorems from it. When the claim proves the statement under another name, that
//! theorem is written without a value, and the environment's as a proof by it.
use super::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use super::deps::DependencySet;
use crate::artifact::Section;
use crate::env::{Block, Const, Hints, Kind, Store};
use crate::expr::{E, Expr, ProjIndex};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::name::{Name, Part};
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use std::borrow::Cow;
use std::collections::hash_map::Entry;
use std::hash::BuildHasher;
use std::io::Write;

/// lean4export's options (`--export-mdata` is refused: comparator never passes it).
#[derive(Clone, Copy, Default)]
pub struct Options {
    pub export_unsafe: bool,
    pub ignore_missing: bool,
}

/// Write the export of `targets` (each with its dependency closure) from the environment of `modules`, or of every
/// non-internal constant when `targets` is `None`, to `out`.
/// A module that waits for the kernel is not in the set: it stands for its imports, `waiting` being where the workspace's
/// builds keep them ([`super::Waits`]).
pub fn run(set_dir: &std::path::Path, waiting: &std::path::Path, modules: &[String], targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), Failure> {
    with_env(set_dir, waiting, modules, |env, _| Ok(export(env, targets, opts, out)?))
}

/// `f` of the environment of `modules`, as [`run`] takes them, and of the names of its modules, by which it has their places.
pub(crate) fn with_env<R>(set_dir: &std::path::Path, waiting: &std::path::Path, modules: &[String], f: impl FnOnce(Env<'_>, &[String]) -> Result<R, String>) -> Result<R, Failure> {
    let set = DependencySet::load(set_dir);
    let index: FxHashMap<&str, usize> = set.names().enumerate().map(|(k, n)| (n, k)).collect();
    // The import closure in Lean's import order: each module after its imports, in the order its header lists them,
    // the requested modules in theirs. Of two constants of one name, the order decides which a conflict reports and
    // which one Lean keeps.
    fn visit(set: &DependencySet, index: &FxHashMap<&str, usize>, k: usize, seen: &mut [bool], order: &mut Vec<usize>) -> Result<(), String> {
        if std::mem::replace(&mut seen[k], true) { return Ok(()); }
        for d in &set.modules[k].header.direct {
            let i = *index.get(d.module.as_str()).ok_or_else(|| format!("{} imports {}, which the set lacks", set.modules[k].header.module, d.module))?;
            visit(set, index, i, seen, order)?;
        }
        order.push(k);
        Ok(())
    }
    let (mut seen, mut order) = (vec![false; set.modules.len()], Vec::new());
    // Modules by name, as `decodeNameLit` reads the set's and the requested ones: `«»`-quoting where it is optional.
    let mut module_names = crate::name::Names::new();
    let by_name: FxHashMap<Name, usize> = set.names().enumerate()
        .filter_map(|(k, n)| Some((decode_name_lit(&mut module_names, n).ok()??, k))).collect();
    let waiting: FxHashMap<Name, super::Waits> = super::Waits::over(waiting, |m| index.get(m).map(|&k| set.modules[k].hash)).into_iter()
        .filter_map(|root| Some((decode_name_lit(&mut module_names, &root.module).ok()??, root))).collect();
    for m in modules {
        let name = decode_name_lit(&mut module_names, m)?;
        if let Some(&k) = name.and_then(|name| by_name.get(&name)) {
            visit(&set, &index, k, &mut seen, &mut order)?;
        } else if let Some(root) = name.and_then(|name| waiting.get(&name)) {
            for (import, _) in &root.imports { visit(&set, &index, index[import.as_str()], &mut seen, &mut order)?; }
        } else {
            return Err(Failure::Unknown(unknown(m, set_dir)));
        }
    }
    // Complete any partial dependency artifacts in batch and link them whole into the set before mapping Constants.
    let ordered_mods: Vec<&super::deps::Module> = order.iter().map(|&k| &set.modules[k]).collect();
    super::partial::complete_modules(&ordered_mods)?;
    // A closure can hold more modules than a process may keep files open.
    let maps = order.iter().map(|&k| set.modules[k].open().into_section(Section::Constants)).collect::<Result<Vec<_>, _>>()?;
    let names: Vec<String> = order.iter().map(|&k| set.modules[k].header.module.clone()).collect();
    let sections = maps.iter().map(|(map, range)| section(&map[range.clone()])).collect::<Vec<_>>();
    let sources = sections.iter().map(|bytes| ConstSection::parse(bytes).map(Source::new)).collect::<Result<Vec<_>, _>>()?;
    Ok(f(Env::new(sources, &names)?, &names)?)
}

/// The error for the module `module`, which has no build.
pub fn unknown(module: &str, set_dir: &std::path::Path) -> String { format!("unknown module '{module}': not built in {}", set_dir.display()) }

/// Why there is no export.
#[derive(Debug)]
pub enum Failure {
    /// The set lacks a module that is asked for.
    Unknown(String),
    Other(String),
}

impl From<String> for Failure {
    fn from(message: String) -> Self { Failure::Other(message) }
}

impl From<Failure> for String {
    fn from(failure: Failure) -> Self { match failure { Failure::Unknown(message) | Failure::Other(message) => message } }
}

/// The module that lean4export's argument `s` names, as a build names it.
pub fn module_name(s: &str) -> Result<String, String> {
    let mut names = crate::name::Names::new();
    Ok(decode_name_lit(&mut names, s)?.map_or_else(|| s.to_owned(), |name| names.module_text(name)))
}

/// [`run`] over stock's environment instead of an artifact set: `dir` holds the per-module binary export of a module's
/// closure (`bench/term-elab/export`'s `leapexport MODULE --modules=DIR`), which keeps binder names and infos. With the
/// same environment on both sides, this export and stock lean4export's must be the same bytes after the header.
pub fn run_stock(dir: &std::path::Path, targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let modules = std::fs::read_to_string(dir.join("modules.txt")).map_err(|e| format!("{}: {e}", dir.display()))?;
    let names: Vec<String> = modules.lines().map(str::to_owned).collect();
    let files = (0..names.len()).map(|i| std::fs::read(dir.join(format!("{i}.bin"))).map_err(|e| format!("{i}.bin: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    let sections = files.iter().map(|b| section(b)).collect::<Vec<_>>();
    let sources = sections.iter().map(|bytes| ConstSection::parse(bytes).map(Source::new)).collect::<Result<Vec<_>, _>>()?;
    export(Env::new(sources, &names)?, targets, opts, out)
}

/// A module's constants as a section: `bytes`, or what they say in the older binary export form (also `leapexport
/// --modules`').
fn section(bytes: &[u8]) -> Cow<'_, [u8]> {
    if super::const_section::is_const_section(bytes) { return bytes.into(); }
    let (st, consts) = crate::ingest::read_module(Store::empty(), bytes);
    super::const_section::write(&st, &consts.iter().collect::<Vec<_>>(), &crate::env::Env::new(Vec::new())).into()
}

fn export(mut env: Env<'_>, targets: Option<&[String]>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let targets: Vec<Name> = match targets {
        Some(ts) => {
            let mut names = Vec::with_capacity(ts.len());
            for t in ts {
                match decode_name_lit(&mut env.st.names, t)? {
                    Some(n) => names.push(n),
                    // A numeric component no name of leap's has: no constant of the environment.
                    None if opts.ignore_missing => {}
                    None => return Err(format!("Constant {t} not found in environment.")),
                }
            }
            names
        }
        None => {
            // Stock's order here is its `HashMap`'s; the targeted form, which comparator uses, has the caller's.
            let all: Vec<Name> = env.order.clone();
            all.into_iter().filter(|&n| !env.st.names.is_internal(n)).collect()
        }
    };
    export_names(env, targets, opts, out)
}

/// Write the constants `targets` of `env`, each with its dependency closure, to `out`.
pub(crate) fn export_names(env: Env<'_>, targets: Vec<Name>, opts: Options, out: &mut dyn Write) -> Result<(), String> {
    let mut x = Exporter::new(env, opts, out);
    let patch = lean_rt::patches::active();
    x.line(format_args!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"leap\",\"version\":\"3.1.0\"}},\"format\":{{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":\"{}\",\"version\":\"{}\"}}}}}}",
        patch.githash, patch.version))?;
    x.constants(targets)?;
    x.out.flush().map_err(|e| e.to_string())
}

/// `Syntax.decodeNameLit` of `` `s ``, as lean4export reads its arguments (`splitNameLitAux`): dot-separated components,
/// each `«»`-quoted (a string, whatever it holds up to the first `»`), an identifier, or digits (a number).
/// `None` for a valid name with a numeric component of 2^64 or more, which no name of leap's has.
pub(crate) fn decode_name_lit(names: &mut crate::name::Names, s: &str) -> Result<Option<Name>, String> {
    use crate::parse::chars::{NameComponent, fold_name_lit};
    fold_name_lit(s, Some(Name::ANON), |prefix, part| {
        let prefix = prefix?;
        Some(match part {
            NameComponent::Str(text) => names.str(prefix, text),
            NameComponent::Num(digits) => names.num(prefix, digits.parse().ok()?),
        })
    }).ok_or_else(|| format!("invalid name '{s}'"))
}

/// A module's constants. Their terms stay in the section: a term here is a module and a node of its section.
struct Source<'a> {
    sec: ConstSection<'a>,
    memo: DecodeMemo,
    /// The class of each node plus one, or zero before it has one ([`Exporter::class`]). Empty until a term of the module is read.
    classes: Vec<u32>,
}

impl<'a> Source<'a> {
    fn new(sec: ConstSection<'a>) -> Self { Source { sec, memo: DecodeMemo::default(), classes: Vec::new() } }
}

/// A constant without its terms, and where they are: nodes of the section of module `module`.
pub(crate) struct Decl {
    pub(crate) c: Const,
    pub(crate) module: u32,
    pub(crate) ty: u32,
    /// The value, or the right-hand sides of a recursor's rules.
    pub(crate) values: Vec<u32>,
}

/// The environment of the closure: constants by name, decoded on first use.
pub(crate) struct Env<'a> {
    /// Names, levels and literals. Its terms are few: the types that [`Env::subsumes`] compares, for constants that two modules define, the
    /// right-hand sides of recursors' rules, which decoding a recursor gives, and the certificates of claims.
    pub(crate) st: Store,
    sources: Vec<Source<'a>>,
    /// Each constant's module and index in it.
    pub(crate) at: FxHashMap<Name, (u32, u32)>,
    /// Every constant, in module order and each module's order.
    pub(crate) order: Vec<Name>,
    /// Each module's recursors by the inductives their `all` names, in `NameSet` order, made when one of its inductives
    /// is exported.
    recursors: FxHashMap<u32, FxHashMap<Name, Vec<Name>>>,
    no_renames: FxHashMap<Name, Name>,
}

impl<'a> Env<'a> {
    /// The environment of `sources`, the modules `modules` in import order, as Lean's import makes it: a name two modules
    /// define is the later module's when its constant subsumes the earlier one (`subsumesInfo`), and otherwise refused.
    fn new(mut sources: Vec<Source<'a>>, modules: &[String]) -> Result<Self, String> {
        let mut st = Store::empty();
        let no_renames = FxHashMap::default();
        let mut at: FxHashMap<Name, (u32, u32)> = FxHashMap::default();
        let mut order = Vec::new();
        let mut twice = Vec::new();
        for (m, Source { sec, memo, .. }) in sources.iter_mut().enumerate() {
            let mut sink = MutStoreSink { st: &mut st, persist: false, renamed: &no_renames };
            for i in 0..sec.const_count() {
                let n = sec.decode_name(sec.const_name_and_lparams(i).0, &mut sink, memo);
                match at.entry(n) {
                    Entry::Occupied(first) => twice.push((n, first.get().0, (m as u32, i as u32))),
                    Entry::Vacant(slot) => { slot.insert((m as u32, i as u32)); order.push(n); }
                }
            }
        }
        let mut env = Env { st, sources, at, order, recursors: FxHashMap::default(), no_renames };
        // `finalizeImport`, in import order: a later copy that subsumes the kept one replaces it, one the kept copy
        // subsumes is dropped, and any other stops the import, naming the module that declared the name first.
        twice.sort_by_key(|&(_, _, (m, i))| (m, i));
        for (n, first, then) in twice {
            let kept_at = env.at[&n];
            let (kept, later) = (env.statement(kept_at), env.statement(then));
            if env.subsumes(&later, &kept) {
                env.at.insert(n, then);
            } else if !env.subsumes(&kept, &later) {
                return Err(format!("import {} failed, environment already contains '{}' from {}",
                    modules[then.0 as usize], env.st.names.display(n), modules[first as usize]));
            }
        }
        Ok(env)
    }

    /// `f` with the section of module `m` and what decoding from it takes.
    fn read<T>(&mut self, m: u32, f: impl FnOnce(&ConstSection<'a>, &mut MutStoreSink<'_>, &mut DecodeMemo) -> T) -> T {
        let Source { sec, memo, .. } = &mut self.sources[m as usize];
        f(sec, &mut MutStoreSink { st: &mut self.st, persist: false, renamed: &self.no_renames }, memo)
    }

    /// The constant with its type as a term of the store, for [`Env::subsumes`]. Its value is not decoded.
    fn statement(&mut self, (m, i): (u32, u32)) -> Const {
        self.read(m, |sec, sink, memo| sec.decode_const_shell(i as usize, Some(m), true, sink, memo).0)
    }

    fn term(&self, m: u32, node: u32) -> E { self.sources[m as usize].sec.expr_view(node) }

    fn name(&mut self, m: u32, id: Name) -> Name { self.read(m, |sec, sink, memo| sec.decode_name(id.0, sink, memo)) }

    /// Lean's `subsumesInfo` (as `meta::visible` has it): whether importing `a` over `b`, of one name, keeps `a`
    /// without a conflict.
    fn subsumes(&mut self, a: &Const, b: &Const) -> bool {
        let same_type = a.lparams == b.lparams
            && self.st.expr_eqv(a.ty, b.ty);
        same_type && match (&a.kind, &b.kind) {
            (Kind::Thm { .. }, Kind::Thm { .. }) => a.all() == b.all(),
            (Kind::Thm { .. }, Kind::Axiom) => a.all() == [b.name] && !b.unsafe_,
            (Kind::Axiom, Kind::Axiom) => a.unsafe_ == b.unsafe_ && self.is_prop_cheap(a.ty),
            _ => false,
        }
    }

    /// Lean's `isPropCheap`: whether `ty` is `∀ ..., p xs...` where `p`'s type is `∀ args..., Prop` with as many `args`
    /// as `xs`.
    fn is_prop_cheap(&mut self, mut ty: Expr) -> bool {
        while let E::Pi(_, _, _, body) = self.st.get(ty) { ty = body; }
        let mut args = 0;
        while let E::App(f, _) = self.st.get(ty) { ty = f; args += 1; }
        let E::Const(n, _) = self.st.get(ty) else { return false };
        let Some(&at) = self.at.get(&n) else { return false };
        let mut p = self.statement(at).ty;
        for _ in 0..args {
            let E::Pi(_, _, _, body) = self.st.get(p) else { return false };
            p = body;
        }
        matches!(self.st.get(p), E::Sort(l) if self.st.lv.is_zero(l))
    }

    pub(crate) fn find(&mut self, n: Name) -> Option<Decl> {
        let &(module, i) = self.at.get(&n)?;
        Some(self.read(module, |sec, sink, memo| {
            let (c, ty, _) = sec.decode_lazy_shell(i as usize, Some(module), sink, memo);
            Decl { c, module, ty, values: sec.value_nodes(i as usize) }
        }))
    }

    /// The constants of the term `node` of module `m` (`Expr.getUsedConstants`), in the order a left-to-right traversal first meets them.
    pub(crate) fn used_constants(&mut self, m: u32, node: u32) -> Vec<Name> {
        self.read(m, |sec, sink, memo| sec.used_constants(node, sink, memo))
    }

    /// Under which name a claim proves the theorem of module `m` with the proof `node`, and the claim's text, if one does
    /// ([`crate::claims::certificate`]). Other proofs are not decoded for it.
    pub(crate) fn certificate(&mut self, m: u32, node: u32) -> Option<(String, String)> {
        let sound = self.st.names.of("VLean.sound");
        let mut head = node;
        let head = loop {
            match self.term(m, head) {
                E::MData(_, e) | E::Let(_, _, _, e, _) | E::App(e, _) => head = e.0,
                E::Const(n, _) => break self.name(m, n),
                _ => return None,
            }
        };
        if head != sound { return None; }
        let proof = self.read(m, |sec, sink, memo| sec.decode_expr(node, sink, memo));
        crate::claims::certificate(&self.st, proof, sound).map(|(name, claim)| (name.to_owned(), claim.to_owned()))
    }

    /// The theorem `n`, whose statement and proof are terms of the store. None when `n` is something else.
    pub(crate) fn theorem(&mut self, n: Name) -> Option<(Const, Expr)> {
        let Decl { mut c, module, ty, values } = self.find(n)?;
        if !matches!(c.kind, Kind::Thm { .. }) { return None; }
        let proof;
        (c.ty, proof) = self.read(module, |sec, sink, memo| (sec.decode_expr(ty, sink, memo), sec.decode_expr(values[0], sink, memo)));
        Some((c, proof))
    }

    /// The constants `cs`, whose terms are of the store, as a module for [`Env::with`].
    pub(crate) fn module_of(&self, cs: &[Const]) -> Vec<u8> {
        super::const_section::write(&self.st, &cs.iter().collect::<Vec<_>>(), &crate::env::Env::new(Vec::new()))
    }

    /// This environment with one more module, of constants that it does not have.
    pub(crate) fn with<'b>(self, module: &'b [u8]) -> Result<Env<'b>, String> where 'a: 'b {
        let mut env: Env<'b> = self;
        let m = env.sources.len() as u32;
        env.sources.push(Source::new(ConstSection::parse(module)?));
        let names = env.read(m, |sec, sink, memo| (0..sec.const_count()).map(|i| sec.decode_name(sec.const_name_and_lparams(i).0, sink, memo)).collect::<Vec<_>>());
        for (i, n) in names.into_iter().enumerate() {
            if env.at.insert(n, (m, i as u32)).is_some() { return Err(format!("environment already contains '{}'", env.st.names.display(n))); }
            env.order.push(n);
        }
        Ok(env)
    }

    /// The recursors whose `all` names `ind` (lean4export's `recursorMap`), sorted as a `NameSet`. The kernel adds an
    /// inductive's recursors with it, so they are in its module.
    fn recursors_of(&mut self, ind: Name) -> Vec<Name> {
        let Some(&(m, _)) = self.at.get(&ind) else { return Vec::new() };
        if !self.recursors.contains_key(&m) {
            let mut by_ind: FxHashMap<Name, Vec<Name>> = FxHashMap::default();
            self.read(m, |sec, sink, memo| {
                for i in 0..sec.const_count() {
                    if sec.kind_tag(i) != Kind::RECURSOR { continue; }
                    let name = sec.decode_name(sec.const_name_and_lparams(i).0, sink, memo);
                    for ind in sec.recursor_all(i, sink, memo) { by_ind.entry(ind).or_default().push(name); }
                }
            });
            let names = &self.st.names;
            for recs in by_ind.values_mut() {
                recs.sort_by(|&a, &b| quick_cmp(names, a, b));
                recs.dedup();
            }
            self.recursors.insert(m, by_ind);
        }
        self.recursors[&m].get(&ind).cloned().unwrap_or_default()
    }
}

/// `f` of the environment with only the constants `cs`, whose terms are of `st`.
#[cfg(test)]
pub(crate) fn with_env_of<R>(st: &Store, cs: &[Const], f: impl FnOnce(Env<'_>) -> R) -> R {
    let bytes = super::const_section::write(st, &cs.iter().collect::<Vec<_>>(), &crate::env::Env::new(Vec::new()));
    f(Env::new(vec![Source::new(ConstSection::parse(&bytes).unwrap())], &["M".to_owned()]).unwrap())
}

/// Lean's `Name.quickCmp`: by hash, then as `quickCmpAux`.
fn quick_cmp(names: &crate::name::Names, a: Name, b: Name) -> std::cmp::Ordering {
    names.lean_hash(a).cmp(&names.lean_hash(b)).then_with(|| quick_cmp_aux(names, a, b))
}

/// Lean's `Name.quickCmpAux`: the last components first, a number before a string, then the prefixes.
fn quick_cmp_aux(names: &crate::name::Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a == b { return Equal; }
    if a.is_anon() { return Less; }
    if b.is_anon() { return Greater; }
    let last = match (names.part(a), names.part(b)) {
        (Part::Num(x), Part::Num(y)) => x.cmp(&y),
        (Part::Num(_), Part::Str(_)) => Less,
        (Part::Str(_), Part::Num(_)) => Greater,
        (Part::Str(x), Part::Str(y)) => names.sym_str(x).cmp(names.sym_str(y)),
    };
    last.then_with(|| quick_cmp_aux(names, names.prefix(a), names.prefix(b)))
}

/// The terms up to Lean's `Expr` equality with metadata removed and `nondep` cleared, as lean4export's `removeMData`
/// leaves them: binder names and binder infos do not count. A class is numbered when a term of it is first met.
#[derive(Default)]
struct Classes {
    /// What each class is: a tag, and the classes, names, levels and literals it has.
    keys: Vec<[u32; 4]>,
    by_key: hashbrown::HashTable<u32>,
}

impl Classes {
    fn of(&mut self, key: [u32; 4]) -> u32 {
        let hash = |key: &[u32; 4]| FxBuildHasher.hash_one(key);
        let Classes { keys, by_key } = self;
        *by_key.entry(hash(&key), |&c| keys[c as usize] == key, |&c| hash(&keys[c as usize])).or_insert_with(|| {
            let c = u32::try_from(keys.len()).ok().filter(|&c| c < u32::MAX - 1).expect("fewer than 2^32 - 2 terms");
            keys.push(key);
            c
        }).get()
    }
}

struct Exporter<'a, 'w> {
    env: Env<'a>,
    opts: Options,
    out: std::io::BufWriter<&'w mut dyn Write>,
    names: FxHashMap<Name, u64>,
    levels: FxHashMap<Level, u64>,
    classes: Classes,
    /// The number each class was written with plus one, or zero.
    written: Vec<u32>,
    terms: u32,
    visited: FxHashSet<Name>,
    /// The theorems written without a value, by the names their claims have, each with the theorem of the environment that it was
    /// written for.
    claimed: FxHashMap<Name, Name>,
}

impl<'a, 'w> Exporter<'a, 'w> {
    fn new(env: Env<'a>, opts: Options, out: &'w mut dyn Write) -> Self {
        let mut names = FxHashMap::default();
        names.insert(Name::ANON, 0);
        let mut levels = FxHashMap::default();
        levels.insert(LevelStore::ZERO, 0);
        Exporter {
            env, opts, out: std::io::BufWriter::with_capacity(1 << 20, out), names, levels, classes: Classes::default(),
            written: Vec::new(), terms: 0, visited: FxHashSet::default(), claimed: FxHashMap::default(),
        }
    }

    fn line(&mut self, s: std::fmt::Arguments<'_>) -> Result<(), String> { put(&mut self.out, s) }

    fn name(&mut self, n: Name) -> Result<u64, String> {
        if let Some(&i) = self.names.get(&n) { return Ok(i); }
        let pre = self.name(self.env.st.names.prefix(n))?;
        let i = self.names.len() as u64;
        match self.env.st.names.part(n) {
            Part::Str(s) => {
                let s = json_str(self.env.st.names.sym_str(s));
                self.line(format_args!("{{\"in\":{i},\"str\":{{\"pre\":{pre},\"str\":{s}}}}}"))?;
            }
            Part::Num(k) => self.line(format_args!("{{\"in\":{i},\"num\":{{\"i\":{k},\"pre\":{pre}}}}}"))?,
        }
        self.names.insert(n, i);
        Ok(i)
    }

    fn level(&mut self, l: Level) -> Result<u64, String> {
        if let Some(&i) = self.levels.get(&l) { return Ok(i); }
        let body = match self.env.st.lv.get(l) {
            LNode::Zero | LNode::MVar(_) => return Err("cannot export a level metavariable".into()),
            LNode::Succ(a) => format!("\"succ\":{}", self.level(a)?),
            LNode::Max(a, b) => { let (a, b) = (self.level(a)?, self.level(b)?); format!("\"max\":[{a},{b}]") }
            LNode::IMax(a, b) => { let (a, b) = (self.level(a)?, self.level(b)?); format!("\"imax\":[{a},{b}]") }
            LNode::Param(n) => format!("\"param\":{}", self.name(n)?),
        };
        // `Json.compress` sorts keys, and "il" precedes "imax", "max", "param" and "succ".
        let i = self.levels.len() as u64;
        self.line(format_args!("{{\"il\":{i},{body}}}"))?;
        self.levels.insert(l, i);
        Ok(i)
    }

    /// lean4export's `dumpUparams`: the names, then each as a level.
    fn uparams(&mut self, ps: &[Name]) -> Result<String, String> {
        let mut ids = Vec::with_capacity(ps.len());
        for &p in ps { ids.push(self.name(p)?); }
        for &p in ps {
            let l = self.env.st.lv.param(p);
            self.level(l)?;
        }
        Ok(json_ids(&ids))
    }

    fn name_list(&mut self, ns: &[Name]) -> Result<String, String> {
        let mut ids = Vec::with_capacity(ns.len());
        for &n in ns { ids.push(self.name(n)?); }
        Ok(json_ids(&ids))
    }

    /// The class of a node of module `m`, metadata looked through.
    fn class(&mut self, m: u32, node: u32) -> u32 {
        let source = &mut self.env.sources[m as usize];
        if source.classes.is_empty() { source.classes = vec![0; source.sec.total_node_count()]; }
        if let Some(c) = source.classes[node as usize].checked_sub(1) { return c; }
        let key = match self.env.term(m, node) {
            E::MData(_, b) => {
                let c = self.class(m, b.0);
                self.env.sources[m as usize].classes[node as usize] = c + 1;
                return c;
            }
            E::BVar(i) => [0, i, 0, 0],
            E::Sort(l) => [1, self.env.read(m, |sec, sink, memo| sec.decode_level(l.0, sink, memo)).0, 0, 0],
            E::Const(n, us) => [2, self.env.name(m, n).0, self.env.read(m, |sec, sink, memo| sec.decode_level_list(us.0, sink, memo)).0, 0],
            E::App(f, a) => [3, self.class(m, f.0), self.class(m, a.0), 0],
            E::Lam(_, _, d, b) => [4, self.class(m, d.0), self.class(m, b.0), 0],
            E::Pi(_, _, d, b) => [5, self.class(m, d.0), self.class(m, b.0), 0],
            E::Let(_, t, v, b, _) => [6, self.class(m, t.0), self.class(m, v.0), self.class(m, b.0)],
            E::Nat(v) => [7, v as u32, (v >> 32) as u32, 0],
            E::BigNat(i) => {
                let i = self.bignat(m, i);
                match u64::try_from(&self.env.st.ex.bignats[i as usize]) {
                    Ok(v) => [7, v as u32, (v >> 32) as u32, 0],
                    Err(_) => [8, i, 0, 0],
                }
            }
            E::Str(s) => [9, self.str_lit(m, s), 0, 0],
            E::Proj(s, ProjIndex::Small(i), b) => [10, self.env.name(m, s).0, i, self.class(m, b.0)],
            E::Proj(s, ProjIndex::Big(i), b) => [11, self.env.name(m, s).0, self.bignat(m, i), self.class(m, b.0)],
            E::FVar(_) | E::MVar(_) => unreachable!("no variable in a module's constants"),
        };
        let c = self.classes.of(key);
        self.env.sources[m as usize].classes[node as usize] = c + 1;
        c
    }

    /// Literal `id` of module `m`'s section, as the store has it.
    fn bignat(&mut self, m: u32, id: u32) -> u32 { self.env.read(m, |sec, sink, memo| sec.decode_bignat(id, sink, memo)) }

    fn str_lit(&mut self, m: u32, id: u32) -> u32 { self.env.read(m, |sec, sink, memo| sec.decode_str_lit(id, sink, memo)) }

    /// lean4export's `dumpExprAux` over `removeMData`'s result: each class written once, at its first occurrence.
    fn expr(&mut self, m: u32, mut node: u32) -> Result<u32, String> {
        while let E::MData(_, b) = self.env.term(m, node) { node = b.0; }
        let c = self.class(m, node) as usize;
        if let Some(i) = self.written.get(c).and_then(|i| i.checked_sub(1)) { return Ok(i); }
        // Children are written first and the index is the count after them, as `getIdx` numbers.
        match self.env.term(m, node) {
            E::MData(..) | E::FVar(_) | E::MVar(_) => unreachable!("no variable in a module's constants, and no metadata here"),
            E::BVar(i) => put(&mut self.out, format_args!("{{\"bvar\":{i},\"ie\":{}}}", self.terms)),
            E::Nat(v) => {
                self.nat_deps()?;
                put(&mut self.out, format_args!("{{\"ie\":{},\"natVal\":\"{v}\"}}", self.terms))
            }
            E::BigNat(i) => {
                self.nat_deps()?;
                let i = self.bignat(m, i);
                let v = self.env.st.ex.bignats[i as usize].to_string();
                put(&mut self.out, format_args!("{{\"ie\":{},\"natVal\":\"{v}\"}}", self.terms))
            }
            E::Str(s) => {
                self.str_deps()?;
                let s = self.str_lit(m, s);
                let s = json_str(&self.env.st.ex.strs[s as usize]);
                put(&mut self.out, format_args!("{{\"ie\":{},\"strVal\":{s}}}", self.terms))
            }
            E::Sort(l) => {
                let l = self.env.read(m, |sec, sink, memo| sec.decode_level(l.0, sink, memo));
                let l = self.level(l)?;
                put(&mut self.out, format_args!("{{\"ie\":{},\"sort\":{l}}}", self.terms))
            }
            E::Const(n, us) => {
                let n = self.env.name(m, n);
                let us = self.env.read(m, |sec, sink, memo| sec.decode_level_list(us.0, sink, memo));
                self.constant_term(n, us)
            }
            E::App(f, a) => {
                let f = self.expr(m, f.0)?;
                let a = self.expr(m, a.0)?;
                put(&mut self.out, format_args!("{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{}}}", self.terms))
            }
            E::Lam(n, bi, d, b) => {
                let (n, d, b) = self.binder(m, n, d, b)?;
                put(&mut self.out, format_args!("{{\"ie\":{},\"lam\":{{\"binderInfo\":\"{}\",\"body\":{b},\"name\":{n},\"type\":{d}}}}}", self.terms, binder_info(bi)))
            }
            E::Pi(n, bi, d, b) => {
                let (n, d, b) = self.binder(m, n, d, b)?;
                put(&mut self.out, format_args!("{{\"forallE\":{{\"binderInfo\":\"{}\",\"body\":{b},\"name\":{n},\"type\":{d}}},\"ie\":{}}}", binder_info(bi), self.terms))
            }
            E::Let(n, t, v, b, _) => {
                let n = self.env.name(m, n);
                let n = self.name(n)?;
                let t = self.expr(m, t.0)?;
                let v = self.expr(m, v.0)?;
                let b = self.expr(m, b.0)?;
                put(&mut self.out, format_args!("{{\"ie\":{},\"letE\":{{\"body\":{b},\"name\":{n},\"nondep\":false,\"type\":{t},\"value\":{v}}}}}", self.terms))
            }
            E::Proj(s, i, b) => {
                let s = self.env.name(m, s);
                let s = self.name(s)?;
                let i = match i {
                    ProjIndex::Small(i) => i.to_string(),
                    ProjIndex::Big(k) => { let k = self.bignat(m, k); self.env.st.ex.bignats[k as usize].to_string() }
                };
                let b = self.expr(m, b.0)?;
                put(&mut self.out, format_args!("{{\"ie\":{},\"proj\":{{\"idx\":{i},\"struct\":{b},\"typeName\":{s}}}}}", self.terms))
            }
        }?;
        Ok(self.number(c))
    }

    /// The number of the class `c`, whose term was written now.
    fn number(&mut self, c: usize) -> u32 {
        if self.written.len() < self.classes.keys.len() { self.written.resize(self.classes.keys.len(), 0); }
        self.terms += 1;
        self.written[c] = self.terms;
        self.terms - 1
    }

    /// Write the constant `n` at the levels `us` as the next term.
    fn constant_term(&mut self, n: Name, us: Levels) -> Result<(), String> {
        let n = self.name(n)?;
        let us = self.env.st.lv.list_get(us).to_vec().into_iter().map(|l| self.level(l)).collect::<Result<Vec<_>, _>>()?;
        put(&mut self.out, format_args!("{{\"const\":{{\"name\":{n},\"us\":{}}},\"ie\":{}}}", json_ids(&us), self.terms))
    }

    /// The numbers of a binder's name, type and body.
    fn binder(&mut self, m: u32, n: Name, d: Expr, b: Expr) -> Result<(u64, u32, u32), String> {
        let n = self.env.name(m, n);
        Ok((self.name(n)?, self.expr(m, d.0)?, self.expr(m, b.0)?))
    }

    fn nat_deps(&mut self) -> Result<(), String> {
        let nat = self.env.st.names.of("Nat");
        if !self.visited.contains(&nat) && self.env.find(nat).is_some() { self.constant(nat)?; }
        Ok(())
    }

    fn str_deps(&mut self) -> Result<(), String> {
        for s in ["Char.ofNat", "String.ofList"] {
            let n = self.env.st.names.of(s);
            if !self.visited.contains(&n) && self.env.find(n).is_some() { self.constant(n)?; }
        }
        Ok(())
    }

    /// The constants of a term (`Expr.getUsedConstants`), in the order a left-to-right traversal first meets them.
    fn deps(&mut self, m: u32, node: u32) -> Result<(), String> {
        for c in self.env.used_constants(m, node) { self.constant(c)?; }
        Ok(())
    }

    fn constants(&mut self, targets: Vec<Name>) -> Result<(), String> {
        for t in targets { self.constant(t)?; }
        self.claimed_names_are_free()
    }

    /// lean4export's `dumpConstant`.
    fn constant(&mut self, n: Name) -> Result<(), String> {
        if self.visited.contains(&n) { return Ok(()); }
        let Some(Decl { c, module: m, ty, values }) = self.env.find(n) else {
            return if self.opts.ignore_missing { Ok(()) } else { Err(format!("Constant {} not found in environment.", self.env.st.names.display(n))) };
        };
        let is_partial = matches!(c.kind, Kind::Def { partial: true, .. });
        if (c.unsafe_ || is_partial) && !self.opts.export_unsafe { return Ok(()); }
        self.visited.insert(n);
        match &c.kind {
            Kind::Axiom => {
                self.deps(m, ty)?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(m, ty)?;
                self.line(format_args!("{{\"axiom\":{{\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"type\":{ty}}}}}", c.unsafe_))
            }
            Kind::Def { hints, all, partial, .. } => {
                self.deps(m, ty)?;
                self.deps(m, values[0])?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(m, ty)?;
                let v = self.expr(m, values[0])?;
                let hints = match hints { Hints::Opaque => "\"opaque\"".into(), Hints::Abbrev => "\"abbrev\"".into(), Hints::Regular(h) => format!("{{\"regular\":{h}}}") };
                let safety = if c.unsafe_ { "unsafe" } else if *partial { "partial" } else { "safe" };
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(format_args!("{{\"def\":{{\"all\":{all},\"hints\":{hints},\"levelParams\":{lps},\"name\":{name},\"safety\":\"{safety}\",\"type\":{ty},\"value\":{v}}}}}"))
            }
            Kind::Opaque { all, .. } => {
                self.deps(m, ty)?;
                self.deps(m, values[0])?;
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(m, ty)?;
                let v = self.expr(m, values[0])?;
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(format_args!("{{\"opaque\":{{\"all\":{all},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"type\":{ty},\"value\":{v}}}}}", c.unsafe_))
            }
            Kind::Thm { all, .. } => {
                self.deps(m, ty)?;
                let claimed = self.claimed_as(m, values[0])?;
                match claimed {
                    Some(claimed) => {
                        self.claimed(claimed, &c, m, ty)?;
                        if claimed == c.name { return Ok(()); }
                    }
                    None => self.deps(m, values[0])?,
                }
                let name = self.name(c.name)?;
                let lps = self.uparams(&c.lparams)?;
                let ty = self.expr(m, ty)?;
                let v = match claimed {
                    Some(claimed) => self.claimed_term(claimed, &c.lparams)?,
                    None => self.expr(m, values[0])?,
                };
                let all = self.name_list(block(c.name, all).as_slice())?;
                self.line(format_args!("{{\"thm\":{{\"all\":{all},\"levelParams\":{lps},\"name\":{name},\"type\":{ty},\"value\":{v}}}}}"))
            }
            Kind::Quot(_) => {
                // The whole package, in `Declaration.quotDecl.getNames`' order, after `Eq`.
                let eq = self.env.st.names.of("Eq");
                self.constant(eq)?;
                for q in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                    let qn = self.env.st.names.of(q);
                    let Some(qc) = self.env.find(qn) else {
                        return if self.opts.ignore_missing { Ok(()) } else { Err(format!("Constant {q} not found in environment.")) };
                    };
                    let Kind::Quot(k) = qc.c.kind else { return Err(format!("{q} is not a quotient constant")) };
                    self.visited.insert(qn);
                    let name = self.name(qc.c.name)?;
                    let lps = self.uparams(&qc.c.lparams)?;
                    let ty = self.expr(qc.module, qc.ty)?;
                    let kind = ["type", "ctor", "lift", "ind"][k as usize];
                    self.line(format_args!("{{\"quot\":{{\"kind\":\"{kind}\",\"levelParams\":{lps},\"name\":{name},\"type\":{ty}}}}}"))?;
                }
                Ok(())
            }
            Kind::Induct { all, .. } => self.inductive(c.name, all.clone()),
            Kind::Ctor { induct, .. } => self.constant(*induct),
            Kind::Rec { all, .. } => {
                for &i in all { self.constant(i)?; }
                Ok(())
            }
        }
    }

    /// The name under which a claim proves the theorem of module `m` with the proof `node`, if one does.
    fn claimed_as(&mut self, m: u32, node: u32) -> Result<Option<Name>, String> {
        let Some((name, _)) = self.env.certificate(m, node) else { return Ok(None) };
        crate::claims::named(&mut self.env.st.names, &name).map(Some).ok_or_else(|| format!("invalid name '{name}' in a claim's certificate"))
    }

    /// Write what `c` states, the term `ty` of module `m` whose constants are written, as the theorem `name` without a value.
    fn claimed(&mut self, name: Name, c: &Const, m: u32, ty: u32) -> Result<(), String> {
        if let Some(&by) = self.claimed.get(&name) {
            let [first, second] = [by, c.name].map(|n| { let at = self.env.at[&n]; self.env.statement(at) });
            let st = &mut self.env.st;
            let us: Vec<Level> = second.lparams.iter().map(|&p| st.lv.param(p)).collect();
            let same = first.lparams.len() == us.len() && { let ty = st.instantiate_lparams(first.ty, &first.lparams, &us); st.expr_eqv(ty, second.ty) };
            let shown = |n| st.names.display(n);
            return if same { Ok(()) } else {
                Err(format!("The claims for '{}' and '{}' prove different statements, both named '{}'. One export cannot hold both: \
                    export them apart.", shown(by), shown(c.name), shown(name)))
            };
        }
        for axiom in crate::claims::STANDARD_AXIOMS {
            let axiom = self.env.st.names.of(axiom);
            self.constant(axiom)?;
        }
        let id = self.name(name)?;
        let lps = self.uparams(&c.lparams)?;
        let ty = self.expr(m, ty)?;
        self.line(format_args!("{{\"thm\":{{\"all\":[{id}],\"levelParams\":{lps},\"name\":{id},\"type\":{ty}}}}}"))?;
        self.claimed.insert(name, c.name);
        Ok(())
    }

    /// The theorem `name`, written for a claim, at the level parameters `lparams`: the proof of another one by it.
    fn claimed_term(&mut self, name: Name, lparams: &[Name]) -> Result<u32, String> {
        let us: Vec<Level> = lparams.iter().map(|&p| self.env.st.lv.param(p)).collect();
        let us = self.env.st.lv.list(&us);
        let c = self.classes.of([2, name.0, us.0, 0]) as usize;
        if let Some(i) = self.written.get(c).and_then(|i| i.checked_sub(1)) { return Ok(i); }
        self.constant_term(name, us)?;
        Ok(self.number(c))
    }

    /// Refuse an export with a second declaration under the name that a claim has for a theorem.
    fn claimed_names_are_free(&mut self) -> Result<(), String> {
        let taken: Vec<(Name, Name)> = self.claimed.iter().map(|(&name, &by)| (name, by)).filter(|(name, _)| self.visited.contains(name)).collect();
        for (name, by) in taken {
            let Decl { c, module, values, .. } = self.env.find(name).expect("a constant written");
            let same = matches!(c.kind, Kind::Thm { .. }) && self.claimed_as(module, values[0])? == Some(name);
            if !same {
                let shown = |n| self.env.st.names.display(n);
                return Err(format!("The claim for '{}' proves it under the name '{}', which another declaration of this export has. \
                    One export cannot hold both: export them apart.", shown(by), shown(name)));
            }
        }
        Ok(())
    }

    fn inductive(&mut self, base: Name, all: Vec<Name>) -> Result<(), String> {
        let mut types = Vec::new();
        let mut ctors = Vec::new();
        for &ind in &all {
            let t = self.env.find(ind).ok_or_else(|| format!("inductive {} not found", self.env.st.names.display(ind)))?;
            let Kind::Induct { ctors: cs, .. } = &t.c.kind else { return Err(format!("{} is not an inductive", self.env.st.names.display(ind))) };
            for &cn in cs {
                let ctor = self.env.find(cn).ok_or_else(|| format!("constructor {} not found", self.env.st.names.display(cn)))?;
                if !matches!(ctor.c.kind, Kind::Ctor { .. }) { return Err("Expected a `ConstantInfo.ctorInfo`.".into()); }
                ctors.push(ctor);
            }
            self.visited.insert(ind);
            self.deps(t.module, t.ty)?;
            types.push(t);
        }
        // lean4export takes the recursors of the block's first type for each of its types: one set, in `NameSet` order.
        let recursors = self.env.recursors_of(base);
        for ctor in &ctors {
            self.visited.insert(ctor.c.name);
            self.deps(ctor.module, ctor.ty)?;
        }
        let mut recs = Vec::new();
        for &r in &recursors {
            let rc = self.env.find(r).ok_or_else(|| format!("recursor {} not found", self.env.st.names.display(r)))?;
            recs.push(rc);
        }
        for r in &recs {
            self.visited.insert(r.c.name);
            self.deps(r.module, r.ty)?;
        }
        for r in &recs {
            for &rhs in &r.values { self.deps(r.module, rhs)?; }
        }
        let mut tj = Vec::new();
        for t in &types {
            let Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } = &t.c.kind else { unreachable!() };
            let name = self.name(t.c.name)?;
            let lps = self.uparams(&t.c.lparams)?;
            let ty = self.expr(t.module, t.ty)?;
            let all = self.name_list(all)?;
            let cs = self.name_list(ctors)?;
            tj.push(format!("{{\"all\":{all},\"ctors\":{cs},\"isRec\":{is_rec},\"isReflexive\":{reflexive},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"numIndices\":{nindices},\"numNested\":{nnested},\"numParams\":{nparams},\"type\":{ty}}}", t.c.unsafe_));
        }
        let mut cj = Vec::new();
        for c in &ctors {
            let Kind::Ctor { induct, cidx, nparams, nfields } = &c.c.kind else { unreachable!() };
            let name = self.name(c.c.name)?;
            let lps = self.uparams(&c.c.lparams)?;
            let ty = self.expr(c.module, c.ty)?;
            let induct = self.name(*induct)?;
            cj.push(format!("{{\"cidx\":{cidx},\"induct\":{induct},\"isUnsafe\":{},\"levelParams\":{lps},\"name\":{name},\"numFields\":{nfields},\"numParams\":{nparams},\"type\":{ty}}}", c.c.unsafe_));
        }
        let mut rj = Vec::new();
        for r in &recs {
            let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &r.c.kind else { unreachable!() };
            let name = self.name(r.c.name)?;
            let lps = self.uparams(&r.c.lparams)?;
            let ty = self.expr(r.module, r.ty)?;
            let all = self.name_list(all)?;
            let mut rules_j = Vec::with_capacity(rules.len());
            for (rule, &rhs) in rules.iter().zip(&r.values) {
                let ctor = self.name(rule.ctor)?;
                let rhs = self.expr(r.module, rhs)?;
                rules_j.push(format!("{{\"ctor\":{ctor},\"nfields\":{},\"rhs\":{rhs}}}", rule.nfields));
            }
            rj.push(format!("{{\"all\":{all},\"isUnsafe\":{},\"k\":{k},\"levelParams\":{lps},\"name\":{name},\"numIndices\":{nindices},\"numMinors\":{nminors},\"numMotives\":{nmotives},\"numParams\":{nparams},\"rules\":[{}],\"type\":{ty}}}", r.c.unsafe_, rules_j.join(",")));
        }
        self.line(format_args!("{{\"inductive\":{{\"ctors\":[{}],\"recs\":[{}],\"types\":[{}]}}}}", cj.join(","), rj.join(","), tj.join(",")))
    }
}

fn put(out: &mut impl Write, line: std::fmt::Arguments<'_>) -> Result<(), String> {
    out.write_fmt(line).and_then(|()| out.write_all(b"\n")).map_err(|e| e.to_string())
}

/// Lean's `all` of a definition, theorem or opaque constant.
fn block(name: Name, b: &Block) -> Vec<Name> {
    match b {
        Block::Alone => vec![name],
        Block::Mutual(all) => all.clone(),
    }
}

fn binder_info(bi: crate::expr::BI) -> &'static str {
    match bi {
        crate::expr::BI::Default => "default",
        crate::expr::BI::Implicit => "implicit",
        crate::expr::BI::StrictImplicit => "strictImplicit",
        crate::expr::BI::Inst => "instImplicit",
    }
}

fn json_ids(ids: &[u64]) -> String {
    let mut s = String::from("[");
    for (k, i) in ids.iter().enumerate() {
        if k > 0 { s.push(','); }
        s.push_str(&i.to_string());
    }
    s.push(']');
    s
}

/// A string as Lean's `Json.compress` renders it (`Lean.Json.escape`): `"` `\` and newline and carriage return
/// escaped by name, other characters below U+0020 as `\u00XX` with lowercase hex digits, everything else as is.
fn json_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env as KernelEnv, LazyExpr};
    use crate::expr::BI;

    /// A module keeps the quotes that its name needs, and no others.
    #[test]
    fn modules_are_named_as_a_build_names_them() {
        for (written, name) in [("Top.Low", "Top.Low"), ("Top.«x-y»", "Top.«x-y»"), ("«Top».«x-y»", "Top.«x-y»"), ("Top.«A.B»", "Top.«A.B»"), ("«Top».«Low»", "Top.Low")] {
            assert_eq!(module_name(written).unwrap(), name, "{written}");
        }
    }

    /// Export `consts` (one module) for `targets`, without the header line.
    fn export(st: &Store, consts: &[&Const], targets: &[&str]) -> Vec<String> { try_export(st, consts, targets).unwrap() }

    fn try_export(st: &Store, consts: &[&Const], targets: &[&str]) -> Result<Vec<String>, String> {
        let bytes = super::super::const_section::write(st, consts, &KernelEnv::new(Vec::new()));
        let env = Env::new(vec![Source::new(ConstSection::parse(&bytes).unwrap())], &["M".to_owned()]).unwrap();
        let mut out = Vec::new();
        let mut x = Exporter::new(env, Options::default(), &mut out);
        let targets = targets.iter().map(|t| decode_name_lit(&mut x.env.st.names, t).unwrap().unwrap()).collect();
        x.constants(targets)?;
        x.out.flush().unwrap();
        drop(x);
        Ok(String::from_utf8(out).unwrap().lines().map(str::to_owned).collect())
    }

    #[test]
    fn terms_are_numbered_up_to_binder_names_and_infos_and_metadata() {
        let mut st = Store::empty();
        let prop = st.prop();
        let b0 = st.bvar(0);
        let (a, b) = (st.names.of("a"), st.names.of("b"));
        // `∀ a : Prop, a` and `∀ {b : Prop}, b`: one term to Lean's `Expr` equality.
        let first = st.pi(a, BI::Default, prop, b0);
        let second = st.pi(b, BI::Implicit, prop, b0);
        let kv = st.ex.kvs.intern(Vec::new().into_boxed_slice());
        let second = st.mdata(crate::expr::KV(kv), second);
        let axiom = |st: &mut Store, n: &str, ty| Const { name: st.names.of(n), lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let (x, y) = (axiom(&mut st, "X", first), axiom(&mut st, "Y", second));
        let lines = export(&st, &[&x, &y], &["X", "Y"]);
        let terms: Vec<_> = lines.iter().filter(|l| l.contains("\"forallE\"")).collect();
        assert_eq!(terms.len(), 1, "{lines:?}");
        assert!(terms[0].contains("\"binderInfo\":\"default\""));
        let axioms: Vec<_> = lines.iter().filter(|l| l.starts_with("{\"axiom\"")).collect();
        assert_eq!(axioms.len(), 2);
        let ty = |l: &str| l.rsplit("\"type\":").next().unwrap().trim_end_matches('}').to_owned();
        assert_eq!(ty(axioms[0]), ty(axioms[1]));
        assert!(!lines.iter().any(|l| l.contains("\"str\":\"b\"")), "the second binder name is never written");
    }

    /// A term of one module is that of another, and so is a number whichever way its module keeps it.
    #[test]
    fn terms_and_numbers_are_shared_between_modules() {
        let axiom = |st: &mut Store, n: &str, ty| Const { name: st.names.of(n), lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let section = |n: &str, binder: &str, big: bool| {
            let mut st = Store::empty();
            let (prop, b0, binder) = (st.prop(), st.bvar(0), st.names.of(binder));
            let all = st.pi(binder, BI::Default, prop, b0);
            let seven = if big { E::BigNat(st.ex.bignats.intern(7u32.into())) } else { E::Nat(7) };
            let seven = st.ex.intern(&st.lv, crate::expr::Node::of(seven));
            // Not well typed, which the export doesn't look at.
            let ty = st.app(all, seven);
            let c = axiom(&mut st, n, ty);
            super::super::const_section::write(&st, &[&c], &KernelEnv::new(Vec::new()))
        };
        let (a, b) = (section("X", "a", false), section("Y", "b", true));
        let sources = [&a, &b].map(|bytes| Source::new(ConstSection::parse(bytes).unwrap())).into();
        let env = Env::new(sources, &["A".to_owned(), "B".to_owned()]).unwrap();
        let mut out = Vec::new();
        super::export(env, Some(&["X".to_owned(), "Y".to_owned()]), Options::default(), &mut out).unwrap();
        let text = String::from_utf8(out).unwrap();
        for part in ["\"forallE\"", "\"natVal\":\"7\"", "\"app\""] { assert_eq!(text.matches(part).count(), 1, "{part}: {text}"); }
        assert_eq!(text.matches("\"axiom\"").count(), 2);
        assert!(!text.contains("\"str\":\"b\""), "the second binder name is never written");
    }

    #[test]
    fn dependencies_come_first_and_theorems_keep_their_proofs() {
        let mut st = Store::empty();
        let prop = st.prop();
        let p = st.names.of("P");
        let p_e = st.cnst(p, &[]);
        let h = st.names.of("h");
        let hp = st.cnst(h, &[]);
        let ax = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let (cp, ch) = (ax(p, prop), ax(h, p_e));
        let t = Const { name: st.names.of("T"), lparams: vec![], ty: p_e, kind: Kind::Thm { value: LazyExpr::ready(hp), all: Block::Alone }, unsafe_: false };
        let lines = export(&st, &[&cp, &ch, &t], &["T"]);
        let decls: Vec<_> = lines.iter().filter(|l| l.starts_with("{\"axiom\"") || l.starts_with("{\"thm\"")).collect();
        assert_eq!(decls.len(), 3);
        assert!(decls[0].starts_with("{\"axiom\"") && decls[1].starts_with("{\"axiom\"") && decls[2].starts_with("{\"thm\""));
        assert!(decls[2].contains("\"all\":[") && decls[2].contains("\"value\":"));
    }

    /// The axioms `P Q : Prop` and those of claims, theorems of the names given that claims prove under the names given
    /// (of `P` or `Q`), and `Plain : P`, which uses `VLean.sound` under a binder.
    fn claimed_world(st: &mut Store, theorems: &[(&str, &str, &str)]) -> Vec<Const> {
        let prop = st.prop();
        let mut consts: Vec<Const> = ["P", "Q", "VLean.sound", "True.intro", "propext", "Classical.choice", "Quot.sound"].map(|n| Const {
            name: st.names.of(n), lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false,
        }).into();
        let x = st.names.of("x");
        let mut thm = |st: &mut Store, name: &str, claim: &str, ty: &str, under: bool| {
            let [sound, propext, ty] = ["VLean.sound", "propext", ty].map(|n| { let n = st.names.of(n); st.cnst(n, &[]) });
            let text = st.ex.strs.intern(claim.into());
            let text = st.mk(E::Str(text));
            let intro = st.names.of("True.intro");
            let intro = st.cnst(intro, &[]);
            let value = st.apps(sound, &[text, text, ty, intro]);
            let value = if under { st.lam(x, BI::Default, prop, value) } else { st.mk(E::Let(x, prop, propext, value, false)) };
            consts.push(Const { name: st.names.of(name), lparams: vec![], ty, kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false });
        };
        for (name, claim, ty) in theorems { thm(st, name, claim, ty, false); }
        thm(st, "Plain", "Plain", "P", true);
        consts
    }

    fn records<'a>(lines: &'a [String], kind: &str) -> Vec<&'a String> {
        lines.iter().filter(|l| l.starts_with(&format!("{{\"{kind}\""))).collect()
    }

    #[test]
    fn a_theorem_proved_by_a_claim_has_no_value() {
        let mut st = Store::empty();
        let consts = claimed_world(&mut st, &[("T", "T", "P")]);
        let consts: Vec<&Const> = consts.iter().collect();
        let lines = export(&st, &consts, &["T"]);
        assert_eq!(records(&lines, "axiom").len(), 4, "`P` and the three axioms: {lines:?}");
        let [theorem] = records(&lines, "thm")[..] else { panic!("{lines:?}") };
        assert!(!theorem.contains("\"value\"") && lines.last() == Some(theorem), "{lines:?}");
        assert!(!lines.iter().any(|l| l.contains("strVal") || l.contains("VLean")), "{lines:?}");
        // Any other use of `VLean.sound` is a proof.
        assert!(export(&st, &consts, &["Plain"]).last().unwrap().contains("\"value\":"));
    }

    #[test]
    fn a_theorem_renamed_since_its_claim_is_proved_by_the_claims() {
        let mut st = Store::empty();
        let consts = claimed_world(&mut st, &[("N.T", "T", "P"), ("M.T", "T", "P"), ("T", "T", "P"), ("U", "T", "Q"), ("V", "Plain", "P")]);
        let consts: Vec<&Const> = consts.iter().collect();
        for targets in [&["N.T", "M.T", "T"], &["T", "M.T", "N.T"]] {
            let lines = export(&st, &consts, targets);
            let values = records(&lines, "thm").iter().map(|l| l.contains("\"value\"")).collect::<Vec<_>>();
            assert_eq!(values, [false, true, true], "{lines:?}");
            assert_eq!(lines.iter().filter(|l| l.contains("\"const\"")).count(), 2, "`P` and `T`: {lines:?}");
        }
        for targets in [["N.T", "U"], ["U", "T"]] {
            assert!(try_export(&st, &consts, &targets).unwrap_err().contains("prove different statements, both named 'T'"));
        }
        for targets in [["Plain", "V"], ["V", "Plain"]] {
            assert!(try_export(&st, &consts, &targets).unwrap_err().contains("under the name 'Plain', which another declaration"));
        }
        assert_eq!(records(&export(&st, &consts, &["V"]), "thm").len(), 2);
    }

    #[test]
    fn strings_render_as_lean_json_does() {
        assert_eq!(json_str("a\"b\\c\nd\re\tf\u{7f}λ"), "\"a\\\"b\\\\c\\nd\\re\\u0009f\u{7f}λ\"");
    }

    #[test]
    fn names_decode_as_decode_name_lit() {
        let mut names = crate::name::Names::new();
        let n = decode_name_lit(&mut names, "Foo.«bar.baz».qux").unwrap().unwrap();
        assert_eq!(names.parts(n).len(), 3);
        for bad in ["Foo..bar", "Foo.", "", "1a", "a b", "«a", "+", "a.99999999999999999999."] {
            assert!(decode_name_lit(&mut names, bad).is_err(), "{bad}");
        }
        // An unquoted component of digits is a number, a quoted one a string.
        let private = decode_name_lit(&mut names, "_private.M.0.helper").unwrap().unwrap();
        assert!(matches!(names.part(names.prefix(private)), Part::Num(0)));
        let quoted = decode_name_lit(&mut names, "M.«0».helper").unwrap().unwrap();
        assert!(matches!(names.part(names.prefix(quoted)), Part::Str(_)));
        // A quoted component ends at the first `»`, and holds whatever comes before it.
        let q = decode_name_lit(&mut names, "«a«b»").unwrap().unwrap();
        assert_eq!(names.last_str(q), Some("a«b"));
        assert_eq!(decode_name_lit(&mut names, "«Init».Prelude").unwrap().unwrap(), names.of("Init.Prelude"));
        assert_eq!(decode_name_lit(&mut names, "a.99999999999999999999"), Ok(None), "no name of leap's");
    }

    /// Ties of `Name.quickCmp`'s hash order as `quickCmpAux` breaks them: by the last components first.
    #[test]
    fn hash_ties_compare_from_the_end() {
        let mut names = crate::name::Names::new();
        let (ab, ba) = (names.of("a.b"), names.of("b.a"));
        assert_eq!(quick_cmp_aux(&names, ab, ba), std::cmp::Ordering::Greater);
        let (x1, ax) = (decode_name_lit(&mut names, "x.1").unwrap().unwrap(), names.of("a.x"));
        assert_eq!(quick_cmp_aux(&names, x1, ax), std::cmp::Ordering::Less);
    }

    /// Two modules of one closure that define one name: Lean's import keeps the later when it subsumes the earlier (a
    /// theorem of the same statement, whatever its proof) and refuses anything else, naming both modules.
    #[test]
    fn a_name_two_imports_define_is_lean_imports() {
        let mut st = Store::empty();
        let prop = st.prop();
        let (p, q, h1, h2, t) = (st.names.of("P"), st.names.of("Q"), st.names.of("h1"), st.names.of("h2"), st.names.of("T"));
        let (pe, qe) = (st.cnst(p, &[]), st.cnst(q, &[]));
        let (h1e, h2e) = (st.cnst(h1, &[]), st.cnst(h2, &[]));
        let ax = |name, ty| Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        let thm = |ty, value| Const { name: t, lparams: vec![], ty, kind: Kind::Thm { value: LazyExpr::ready(value), all: Block::Alone }, unsafe_: false };
        let base = [ax(p, prop), ax(q, prop), ax(h1, pe), ax(h2, pe)];
        let section = |consts: &[&Const]| super::super::const_section::write(&st, consts, &KernelEnv::new(Vec::new()));
        let a = section(&[&base[0], &base[1], &base[2], &base[3], &thm(pe, h1e)]);
        let modules = ["A".to_owned(), "B".to_owned()];
        // The same statement with another proof: subsumed, and the later module's constant is the one exported.
        let b = section(&[&thm(pe, h2e)]);
        let env = Env::new(vec![
            Source::new(ConstSection::parse(&a).unwrap()),
            Source::new(ConstSection::parse(&b).unwrap()),
        ], &modules).unwrap();
        assert_eq!(env.at[&t].0, 1);
        // Another statement: refused.
        let b = section(&[&thm(qe, h2e)]);
        let refused = Env::new(vec![
            Source::new(ConstSection::parse(&a).unwrap()),
            Source::new(ConstSection::parse(&b).unwrap()),
        ], &modules).err().expect("a conflict");
        assert_eq!(refused, "import B failed, environment already contains 'T' from A");
        // A later axiom of the statement the earlier theorem proves: the theorem subsumes it and stays. A third module's
        // copy is then compared with the theorem kept, and its refusal names the module that declared the name first.
        let modules = ["A".to_owned(), "B".to_owned(), "C".to_owned()];
        let b = section(&[&ax(t, pe)]);
        let three = |c: &[u8]| Env::new(vec![
            Source::new(ConstSection::parse(&a).unwrap()),
            Source::new(ConstSection::parse(&b).unwrap()),
            Source::new(ConstSection::parse(c).unwrap()),
        ], &modules).map(|env| env.at[&t].0);
        assert_eq!(three(&section(&[&thm(pe, h2e)])), Ok(2));
        let refused = three(&section(&[&thm(qe, h2e)])).err().expect("a conflict");
        assert_eq!(refused, "import C failed, environment already contains 'T' from A");
        let kept = Env::new(vec![
            Source::new(ConstSection::parse(&a).unwrap()),
            Source::new(ConstSection::parse(&b).unwrap()),
        ], &modules[..2]).unwrap();
        assert_eq!(kept.at[&t].0, 0, "the theorem, not the axiom it subsumes");
    }

    #[test]
    fn export_completes_partial_artifacts_and_matches_whole() {
        let name = "build::export::tests::export_completes_partial_artifacts_and_matches_whole";
        super::super::partial::tests::in_home(name, 0, &[], || {
            let cache = crate::artifact::user_cache();
            let store = cache.join("artifacts");
            let root = cache.parent().unwrap().join("export-partial-test");
            let served = root.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/pack", super::super::dependency_cache::tests::serve(served.clone()));

            // Build a real artifact with a theorem proof so it has a non-empty deferred suffix.
            let mut st = Store::empty();
            let (p_name, h_name, t_name) = (st.names.of("P"), st.names.of("h"), st.names.of("T"));
            let prop = st.prop();
            let pe = st.cnst(p_name, &[]);
            let he = st.cnst(h_name, &[]);
            let p_ax = Const { name: p_name, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
            let h_ax = Const { name: h_name, lparams: vec![], ty: pe, kind: Kind::Axiom, unsafe_: false };
            let thm = Const {
                name: t_name,
                lparams: vec![],
                ty: pe,
                kind: Kind::Thm { value: LazyExpr::ready(he), all: Block::Alone },
                unsafe_: false,
            };
            let constants = super::super::const_section::write(&st, &[&p_ax, &h_ax, &thm], &KernelEnv::new(Vec::new()));
            let hdr = crate::artifact::Header {
                module: "M".into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: vec![],
            };
            let hash = crate::artifact::store(
                &store,
                &hdr,
                &[],
                &[
                    (Section::Constants, &constants),
                    (Section::Records, b"records"),
                    (Section::Module, br#"{}"#),
                    (Section::Kernel, b"kernel"),
                ],
            )
            .unwrap();

            let mk_set = |dir: &std::path::Path, src: &std::path::Path| {
                let arts = dir.join("artifacts");
                std::fs::create_dir_all(&arts).unwrap();
                std::fs::write(dir.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).unwrap();
                std::fs::write(dir.join("modules.txt"), format!("M {}\n", crate::artifact::hex(&hash))).unwrap();
                let dst = crate::artifact::path(&arts, &hash);
                let _ = std::fs::remove_file(&dst);
                std::fs::hard_link(src, &dst).unwrap();
                dst
            };

            // 1. Whole baseline export.
            let whole_set = root.join("set-whole");
            let waiting = root.join("waiting");
            let store_path = crate::artifact::path(&store, &hash);
            mk_set(&whole_set, &store_path);
            let mut whole_out = Vec::new();
            super::run(&whole_set, &waiting, &["M".into()], Some(&["T".into()]), Options::default(), &mut whole_out).unwrap();

            // 2. Make the artifact partial in the user cache and hard-link that partial inode into two sets.
            let (partial_store_path, whole_bytes, frame) = super::super::partial::tests::install(&cache, &hash, &url, false);
            std::fs::write(served.join("pack"), &frame).unwrap();
            let partial_set_live = root.join("set-partial-live");
            let partial_set_stale = root.join("set-partial-stale");
            let live_path = mk_set(&partial_set_live, &partial_store_path);
            let stale_path = mk_set(&partial_set_stale, &partial_store_path);

            // Guard: Artifact::into_section must reject a partial artifact rather than returning an out-of-bounds range.
            let raw_art = crate::artifact::Artifact::map(&live_path, &hash).unwrap();
            assert!(raw_art.is_partial());
            assert!(raw_art.into_section(Section::Constants).is_err());

            // 3. Export from a set whose artifact is partial both in the set and in `~/.cache/leap/artifacts`.
            let mut live_out = Vec::new();
            super::run(&partial_set_live, &waiting, &["M".into()], Some(&["T".into()]), Options::default(), &mut live_out).unwrap();
            assert_eq!(live_out, whole_out);
            assert_eq!(std::fs::read(&live_path).unwrap(), whole_bytes);

            // 4. Now `~/.cache/leap/artifacts/<hash>` is already complete, while `partial_set_stale` still holds
            //    a hard link to the old partial inode. Export must link the completed file without fetching.
            assert!(std::fs::metadata(&stale_path).unwrap().len() < whole_bytes.len() as u64);
            // Replace the served pack with 404/empty to prove no network download is attempted.
            std::fs::remove_file(served.join("pack")).unwrap();
            let mut stale_out = Vec::new();
            super::run(&partial_set_stale, &waiting, &["M".into()], Some(&["T".into()]), Options::default(), &mut stale_out).unwrap();
            assert_eq!(stale_out, whole_out);
            assert_eq!(std::fs::read(&stale_path).unwrap(), whole_bytes);
        });
    }
}
