#![forbid(unsafe_code)]
//! `bin/leanchecker`: verify Lean `.olean` files and NDJSON exports with Leap's kernel (`leap_kernel::parse::Input`).
//!
//! Matches stock Lean 4's `leanchecker` CLI (`--fresh`, `--from-export`, `-v`/`--verbose`, `--silent`, default
//! `lake-manifest.json` target, exit codes and machine-parsed stdout), while always announcing on `stderr` that
//! Leap's kernel performed the check.
//!
//! Verification rules:
//! - Every mode (`leanchecker [mods...]`, `--fresh`, and `--from-export`) checks every declaration from scratch in
//!   this run using Leap's kernel; no prior check, bootstrap image, or cached record is reused.
//! - Default mode (`leanchecker [mods...]`) checks every target module and its transitive imports from their `.olean`
//!   files on disk in this run using per-module kernel views.
//! - Every `.olean` module's exported and server parts are checked for consistency against its most private part.
//! - Every inductive type's metadata and every constructor and recursor are verified bidirectionally against what
//!   `leap_kernel` generated, after `input.flush()` succeeds. Expression comparison erases binder names, binder info,
//!   `let` non-dependence flags, and `mdata` nodes (as `leap_kernel` does).
//! - When no Lean core (`Init`/`Std`/`Lean`/`Lake`) `.olean` exists on `LEAN_PATH`, core modules are decoded from
//!   Leap's release toolchain `Section::Constants` (never `Section::Kernel`) and checked from scratch, all-or-nothing.

use super::const_section::{ConstSection, DecodeMemo, MutStoreSink};
use super::deps::DependencySet;
use super::module_data::ModuleData as LeapModuleData;
use super::plan::Import as PlanImport;
use crate::artifact::{Hash, Section as ArtifactSection};
use crate::env::{Block, Const, Hints, Kind, RecRule, Store};
use crate::expr::{BI, E, Expr, KV, ProjIndex};
use crate::kernel::ToKernel;
use crate::level::{LNode, Level, Levels};
use crate::name::{Name, Part};
use lean_rt::obj::Ref;
use lean_rt::verified::{Image, Toolchain};
use lean_rt::view::{List, Nat};
use lean_rt::views as lean;
use leap_kernel::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature,
};
use leap_kernel::env::{Decl as KDecl, Hints as KHints, Kind as KKind};
use leap_kernel::parse::Input;
use leap_kernel::parse::artifact::{Import as KImport, Module as KModule, Provenance};
use leap_kernel::term::{self as kt, Node as KNode, Univ as KUniv};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

const STOCK_TOOLCHAIN: Toolchain<'static> = Toolchain { version: env!("LEAN_VERSION"), githash: env!("LEAN_GITHASH") };
const CORE_ROOTS: &[&str] = &["Init", "Std", "Lean", "Lake"];

const HELP: &str = "\
leanchecker (Leap) — verify Lean .olean files and NDJSON exports using Leap's kernel.

Usage:
  leanchecker [OPTIONS] [MODULE...]
  leanchecker --fresh [OPTIONS] MODULE
  leanchecker --from-export [OPTIONS] EXPORT_FILE

Options:
  --fresh          Replay the module and all transitive imports into a fresh kernel environment
  --from-export    Verify a Lean 4 NDJSON export file
  -v, --verbose    Print each module replayed and each import checked
  --silent         Suppress informational stdout messages
  -h, --help       Show this help text

Note: checking is performed by Leap's kernel, not Lean's C++ kernel. Every run checks
targets and their transitive imports from their .olean files from scratch; no prior check,
bootstrap image, or cache record is reused.";

/// Entry point when invoked as `leanchecker`.
pub fn main(args: &[String]) -> i32 {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!("{HELP}");
        return 0;
    }
    eprintln!("leanchecker: using leap's kernel");
    let res = std::panic::catch_unwind(|| run(args));
    match res {
        Ok(Ok(code)) => code,
        Ok(Err(msg)) => {
            eprintln!("error: {msg}");
            1
        }
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unexpected panic");
            eprintln!("error: internal panic in leanchecker: {msg}");
            1
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct CliOpts {
    from_export: bool,
    fresh: bool,
    verbose: bool,
    silent: bool,
    positional: Vec<String>,
}

fn parse_cli(args: &[String]) -> CliOpts {
    let mut flags = Vec::new();
    let mut positional = Vec::new();
    for a in args {
        if a.starts_with('-') {
            flags.push(a.as_str());
        } else {
            positional.push(a.clone());
        }
    }
    CliOpts {
        from_export: flags.contains(&"--from-export"),
        fresh: flags.contains(&"--fresh"),
        verbose: flags.contains(&"-v") || flags.contains(&"--verbose"),
        silent: flags.contains(&"--silent"),
        positional,
    }
}

fn println_unless_silent(msg: &str, silent: bool) {
    if !silent {
        println!("{msg}");
    }
}

fn run(args: &[String]) -> Result<i32, String> {
    let opts = parse_cli(args);
    if opts.from_export {
        check_export(&opts.positional, opts.silent)
    } else {
        check_olean(&opts)
    }
}

fn kernel_threads() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN)
}

// ---------------------------------------------------------------------------
// Module name helpers & search path discovery
// ---------------------------------------------------------------------------

/// Parse a dotted Lean module name string, matching `String.toName` in Lean 4 (returns `None` for empty / anonymous).
fn parse_module_name(s: &str) -> Option<Vec<String>> {
    if s.is_empty() || s == "[anonymous]" {
        return None;
    }
    let parts: Vec<String> = s.split('.').map(|p| p.to_string()).collect();
    if parts.iter().any(|p| p.is_empty()) {
        return None;
    }
    Some(parts)
}

fn module_is_prefix_of(prefix: &str, full: &str) -> bool {
    prefix == full || (full.starts_with(prefix) && full.as_bytes().get(prefix.len()) == Some(&b'.'))
}

fn is_core_module(name: &str) -> bool {
    let root = name.split('.').next().unwrap_or(name);
    CORE_ROOTS.contains(&root)
}

fn current_module_from_manifest() -> Result<String, String> {
    let path = Path::new("lake-manifest.json");
    let Ok(text) = fs::read_to_string(path) else {
        return Err("Could not find any oleans for: [anonymous]".into());
    };
    let v: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("failed to parse lake-manifest.json: {e}"))?;
    let Some(name) = v.get("name").and_then(|n| n.as_str()).filter(|s| !s.is_empty()) else {
        return Err("Could not find any oleans for: [anonymous]".into());
    };
    let mut chars = name.chars();
    let cap = match chars.next() {
        Some(c) => format!("{}{}", c.to_uppercase(), chars.as_str()),
        None => String::new(),
    };
    Ok(cap)
}

fn search_path() -> Vec<PathBuf> {
    let mut dirs = Vec::new();
    if let Some(lp) = std::env::var_os("LEAN_PATH") {
        for p in std::env::split_paths(&lp) {
            if !p.as_os_str().is_empty() {
                dirs.push(p);
            }
        }
    }
    if let Some(sys) = std::env::var_os("LEAN_SYSROOT") {
        let lib = PathBuf::from(sys).join("lib/lean");
        if lib.is_dir() && !dirs.contains(&lib) {
            dirs.push(lib);
        }
    }
    if let Ok(exe) = leap_sys::process::current_exe()
        && let Some(root) = exe.parent().and_then(Path::parent)
    {
        let lib = root.join("lib/lean");
        if lib.is_dir() && !dirs.contains(&lib) {
            dirs.push(lib);
        }
    }
    dirs
}

fn module_rel_olean(name: &str) -> PathBuf {
    let mut rel = PathBuf::new();
    for seg in name.split('.') {
        rel.push(seg);
    }
    rel.set_extension("olean");
    rel
}

fn find_olean_on_path(name: &str, sp: &[PathBuf]) -> Option<PathBuf> {
    let rel = module_rel_olean(name);
    for dir in sp {
        let cand = dir.join(&rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

fn find_all_oleans(sp: &[PathBuf]) -> Vec<(String, PathBuf)> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    for root in sp {
        if !root.is_dir() {
            continue;
        }
        let mut stack = vec![(root.clone(), Vec::<String>::new())];
        while let Some((dir, segs)) = stack.pop() {
            let Ok(rd) = fs::read_dir(&dir) else { continue };
            let mut entries: Vec<_> = rd.flatten().collect();
            entries.sort_by_key(|e| e.file_name());
            for entry in entries {
                let path = entry.path();
                let Ok(ft) = entry.file_type() else { continue };
                let fname = entry.file_name();
                let Some(fstr) = fname.to_str() else { continue };
                if ft.is_dir() {
                    let mut next = segs.clone();
                    next.push(fstr.to_string());
                    stack.push((path, next));
                } else if ft.is_file() && let Some(stem) = fstr.strip_suffix(".olean") {
                    let mut next = segs.clone();
                    next.push(stem.to_string());
                    let mod_name = next.join(".");
                    if seen.insert(mod_name.clone()) {
                        out.push((mod_name, path));
                    }
                }
            }
        }
    }
    out
}

fn adjust_olean_level(olean: &Path, suffix: &str) -> PathBuf {
    let mut os = olean.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

// ---------------------------------------------------------------------------
// Standalone verified `.olean` decoder into `crate::env::Store`
// ---------------------------------------------------------------------------

struct OleanDecoder<'a> {
    st: &'a mut Store,
    name_memo: FxHashMap<usize, Name>,
    level_memo: FxHashMap<usize, Level>,
    expr_memo: FxHashMap<usize, Expr>,
}

impl<'a> OleanDecoder<'a> {
    fn new(st: &'a mut Store) -> Self {
        Self { st, name_memo: FxHashMap::default(), level_memo: FxHashMap::default(), expr_memo: FxHashMap::default() }
    }

    fn name(&mut self, n: Ref<'_, lean::Name>) -> Result<Name, String> {
        let raw = n.erase();
        if raw.is_scalar() {
            return Ok(Name::ANON);
        }
        let addr = raw.addr();
        if let Some(&cached) = self.name_memo.get(&addr) {
            return Ok(cached);
        }
        let res = match n.view() {
            lean::NameView::Anonymous => Name::ANON,
            lean::NameView::Str(s) => {
                let pre = self.name(s.pre())?;
                self.st.names.str(pre, s.str().as_str())
            }
            lean::NameView::Num(num) => {
                let pre = self.name(num.pre())?;
                let v = num
                    .i()
                    .small()
                    .ok_or_else(|| "numeric name component exceeds u64".to_string())?;
                self.st.names.num(pre, v as u64)
            }
        };
        self.name_memo.insert(addr, res);
        Ok(res)
    }

    fn name_list(&mut self, l: Ref<'_, List<lean::Name>>) -> Result<Vec<Name>, String> {
        let mut out = Vec::new();
        for n in l.iter() {
            out.push(self.name(n)?);
        }
        Ok(out)
    }

    fn level(&mut self, o: Ref<'_>) -> Result<Level, String> {
        if o.is_scalar() {
            return Ok(crate::level::LevelStore::ZERO);
        }
        let addr = o.addr();
        if let Some(&cached) = self.level_memo.get(&addr) {
            return Ok(cached);
        }
        let res = match o.tag() {
            0 => crate::level::LevelStore::ZERO,
            1 => {
                let u = self.level(o.field(0))?;
                self.st.lv.succ(u)
            }
            2 => {
                let u = self.level(o.field(0))?;
                let v = self.level(o.field(1))?;
                self.st.lv.max_raw(u, v)
            }
            3 => {
                let u = self.level(o.field(0))?;
                let v = self.level(o.field(1))?;
                self.st.lv.imax_raw(u, v)
            }
            4 => {
                let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                let n = self.name(n_ref)?;
                self.st.lv.param(n)
            }
            5 => return Err("unexpected level metavariable in .olean".into()),
            t => return Err(format!("unexpected level tag {t} in .olean")),
        };
        self.level_memo.insert(addr, res);
        Ok(res)
    }

    fn expr(&mut self, root: Ref<'_>) -> Result<Expr, String> {
        // Explicit stack for arbitrarily deep expressions without risking Rust stack overflow.
        let mut stack: Vec<(Ref<'_>, bool)> = vec![(root, false)];
        while let Some((o, expanded)) = stack.pop() {
            let addr = o.addr();
            if !o.is_scalar() && self.expr_memo.contains_key(&addr) {
                continue;
            }
            if o.is_scalar() {
                return Err("unexpected scalar object as Expr in .olean".into());
            }
            let t = o.tag();
            if !expanded {
                match t {
                    5 => {
                        // App(f, a)
                        stack.push((o, true));
                        stack.push((o.field(1), false));
                        stack.push((o.field(0), false));
                        continue;
                    }
                    6 | 7 => {
                        // Lam / ForallE (name, ty, body)
                        stack.push((o, true));
                        stack.push((o.field(2), false));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    8 => {
                        // LetE (name, ty, val, body)
                        stack.push((o, true));
                        stack.push((o.field(3), false));
                        stack.push((o.field(2), false));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    10 => {
                        // MData (kv, expr)
                        stack.push((o, true));
                        stack.push((o.field(1), false));
                        continue;
                    }
                    11 => {
                        // Proj (typeName, idx, struct)
                        stack.push((o, true));
                        stack.push((o.field(2), false));
                        continue;
                    }
                    _ => {}
                }
            }
            let built = match t {
                0 => {
                    // BVar
                    let idx = o.field(0);
                    let i = if idx.is_scalar() {
                        u32::try_from(idx.unbox()).map_err(|_| "bvar index exceeds u32".to_string())?
                    } else {
                        let nat = idx.downcast::<Nat>().map_err(|e| e.to_string())?;
                        nat.to_machine::<u32>().ok_or_else(|| "bvar index exceeds u32".to_string())?
                    };
                    self.st.bvar(i)
                }
                1 => return Err("unexpected free variable in .olean constant".into()),
                2 => return Err("unexpected metavariable in .olean constant".into()),
                3 => {
                    // Sort
                    let l = self.level(o.field(0))?;
                    self.st.sort(l)
                }
                4 => {
                    // Const
                    let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let n = self.name(n_ref)?;
                    let mut l = o.field(1);
                    if l.is_scalar() {
                        self.st.cnst_l(n, Levels(0))
                    } else {
                        let mut us = Vec::new();
                        while !l.is_scalar() {
                            us.push(self.level(l.field(0))?);
                            l = l.field(1);
                        }
                        self.st.cnst(n, &us)
                    }
                }
                5 => {
                    let f = self.expr_memo[&o.field(0).addr()];
                    let a = self.expr_memo[&o.field(1).addr()];
                    self.st.app(f, a)
                }
                6 | 7 => {
                    let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let x = self.name(n_ref)?;
                    let ty = self.expr_memo[&o.field(1).addr()];
                    let b = self.expr_memo[&o.field(2).addr()];
                    let bi = match o.scalar_field::<u8>(3, 8) {
                        0 => BI::Default,
                        1 => BI::Implicit,
                        2 => BI::StrictImplicit,
                        _ => BI::Inst,
                    };
                    if t == 6 { self.st.lam(x, bi, ty, b) } else { self.st.pi(x, bi, ty, b) }
                }
                8 => {
                    let n_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let x = self.name(n_ref)?;
                    let ty = self.expr_memo[&o.field(1).addr()];
                    let v = self.expr_memo[&o.field(2).addr()];
                    let b = self.expr_memo[&o.field(3).addr()];
                    let nd = o.scalar_field::<u8>(4, 8) != 0;
                    self.st.mk(E::Let(x, ty, v, b, nd))
                }
                9 => {
                    // Lit
                    let l = o.field(0);
                    let v = l.field(0);
                    if l.tag() == 0 {
                        if v.is_scalar() {
                            self.st.nat_lit(v.unbox() as u64)
                        } else {
                            let big = lean_rt::prims::num::big(v)
                                .to_biguint()
                                .ok_or_else(|| "negative nat literal in .olean".to_string())?;
                            let i = self.st.ex.bignats.intern(big);
                            self.st.mk(E::BigNat(i))
                        }
                    } else {
                        let s = v.str();
                        let i = self.st.ex.strs.intern(s.into());
                        self.st.mk(E::Str(i))
                    }
                }
                10 => {
                    // MData: kernel erases metadata; keep inner expr wrapped with empty KV.
                    let inner = self.expr_memo[&o.field(1).addr()];
                    self.st.mdata(KV(0), inner)
                }
                11 => {
                    let s_ref = o.field(0).downcast::<lean::Name>().map_err(|e| e.to_string())?;
                    let s = self.name(s_ref)?;
                    let idx = o.field(1);
                    let y = self.expr_memo[&o.field(2).addr()];
                    let index = if idx.is_scalar() {
                        match u32::try_from(idx.unbox()) {
                            Ok(i) => ProjIndex::Small(i),
                            Err(_) => self.st.ex.proj_index(BigUint::from(idx.unbox())),
                        }
                    } else {
                        let nat = idx.downcast::<Nat>().map_err(|e| e.to_string())?;
                        match nat.to_machine::<u32>() {
                            Some(i) => ProjIndex::Small(i),
                            None => self.st.ex.proj_index(
                                lean_rt::prims::num::big(nat.erase())
                                    .to_biguint()
                                    .ok_or_else(|| "negative proj index".to_string())?,
                            ),
                        }
                    };
                    self.st.mk(E::Proj(s, index, y))
                }
                other => return Err(format!("unexpected Expr tag {other} in .olean")),
            };
            self.expr_memo.insert(addr, built);
        }
        Ok(self.expr_memo[&root.addr()])
    }

    fn count_u32(n: Ref<'_, Nat>, what: &str) -> Result<u32, String> {
        n.small()
            .and_then(|v| u32::try_from(v).ok())
            .ok_or_else(|| format!("{what}: not a count below 2^32"))
    }

    fn constant(&mut self, info: Ref<'_, lean::ConstantInfo>) -> Result<Const, String> {
        use lean::ConstantInfoView as V;
        let cv = match info.view() {
            V::AxiomInfo(c) => c.val().to_constant_val(),
            V::DefnInfo(c) => c.val().to_constant_val(),
            V::ThmInfo(c) => c.val().to_constant_val(),
            V::OpaqueInfo(c) => c.val().to_constant_val(),
            V::QuotInfo(c) => c.val().to_constant_val(),
            V::InductInfo(c) => c.val().to_constant_val(),
            V::CtorInfo(c) => c.val().to_constant_val(),
            V::RecInfo(c) => c.val().to_constant_val(),
        };
        let name = self.name(cv.name())?;
        let lparams = self.name_list(cv.level_params())?;
        let ty = self.expr(cv.type_().erase())?;
        let (kind, unsafe_) = match info.view() {
            V::AxiomInfo(c) => (Kind::Axiom, c.val().is_unsafe()),
            V::DefnInfo(c) => {
                let v = c.val();
                let hints = match v.hints().view() {
                    lean::ReducibilityHintsView::Opaque => Hints::Opaque,
                    lean::ReducibilityHintsView::Abbrev => Hints::Abbrev,
                    lean::ReducibilityHintsView::Regular(r) => Hints::Regular(r.field0()),
                };
                let safety = v.safety();
                if safety > 2 {
                    return Err(format!("{}: invalid definition safety {safety}", self.st.names.display(name)));
                }
                let all = Block::of(name, self.name_list(v.all())?);
                (Kind::Def { value: self.expr(v.value().erase())?, hints, all, partial: safety == 2 }, safety == 0)
            }
            V::ThmInfo(c) => {
                let v = c.val();
                let all = Block::of(name, self.name_list(v.all())?);
                (Kind::Thm { value: self.expr(v.value().erase())?.into(), all }, false)
            }
            V::OpaqueInfo(c) => {
                let v = c.val();
                let all = Block::of(name, self.name_list(v.all())?);
                (Kind::Opaque { value: self.expr(v.value().erase())?, all }, v.is_unsafe())
            }
            V::QuotInfo(c) => {
                let q = c.val().kind();
                if q > 3 {
                    return Err(format!("{}: invalid quotient kind {q}", self.st.names.display(name)));
                }
                (Kind::Quot(q), false)
            }
            V::InductInfo(c) => {
                let v = c.val();
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nindices = Self::count_u32(v.num_indices(), "numIndices")?;
                let all = self.name_list(v.all())?;
                let ctors = self.name_list(v.ctors())?;
                let nnested = Self::count_u32(v.num_nested(), "numNested")?;
                (
                    Kind::Induct { nparams, nindices, all, ctors, is_rec: v.is_rec(), reflexive: v.is_reflexive(), nnested },
                    v.is_unsafe(),
                )
            }
            V::CtorInfo(c) => {
                let v = c.val();
                let induct = self.name(v.induct())?;
                let cidx = Self::count_u32(v.cidx(), "cidx")?;
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nfields = Self::count_u32(v.num_fields(), "numFields")?;
                (Kind::Ctor { induct, cidx, nparams, nfields }, v.is_unsafe())
            }
            V::RecInfo(c) => {
                let v = c.val();
                let all = self.name_list(v.all())?;
                let nparams = Self::count_u32(v.num_params(), "numParams")?;
                let nindices = Self::count_u32(v.num_indices(), "numIndices")?;
                let nmotives = Self::count_u32(v.num_motives(), "numMotives")?;
                let nminors = Self::count_u32(v.num_minors(), "numMinors")?;
                let mut rules = Vec::new();
                for r in v.rules().iter() {
                    rules.push(RecRule {
                        ctor: self.name(r.ctor())?,
                        nfields: Self::count_u32(r.nfields(), "nfields")?,
                        rhs: self.expr(r.rhs().erase())?,
                    });
                }
                (Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k: v.k() }, v.is_unsafe())
            }
        };
        Ok(Const { name, lparams, ty, kind, unsafe_ })
    }
}

// ---------------------------------------------------------------------------
// Module loading, `.olean` part-consistency checks, and all-or-nothing core fallback
// ---------------------------------------------------------------------------

struct LoadedModule {
    is_module: bool,
    /// Imports recorded in the exported part (`parts[0].imports`), used by stock default mode.
    exported_imports: Vec<PlanImport>,
    /// Union of imports across all parts (used by `--fresh` to traverse the full private import closure).
    all_imports: Vec<PlanImport>,
    /// Constants of the most private part present.
    consts: Vec<Const>,
    /// Non-partial definitions owned by this module that are exported as axioms in its exported part.
    unexposed_defs: Vec<Name>,
}

fn expr_alpha_eq(st: &Store, a: Expr, b: Expr) -> bool {
    let mut stack = vec![(a, b)];
    let mut visited: FxHashSet<(Expr, Expr)> = FxHashSet::default();
    while let Some((mut x, mut y)) = stack.pop() {
        while let E::MData(_, inner) = st.get(x) {
            x = inner;
        }
        while let E::MData(_, inner) = st.get(y) {
            y = inner;
        }
        if x == y || !visited.insert((x, y)) {
            continue;
        }
        match (st.get(x), st.get(y)) {
            (E::BVar(i), E::BVar(j)) => {
                if i != j {
                    return false;
                }
            }
            (E::Sort(l1), E::Sort(l2)) => {
                if !level_struct_eq(st, l1, l2) {
                    return false;
                }
            }
            (E::Const(n1, us1), E::Const(n2, us2)) => {
                if n1 != n2 {
                    return false;
                }
                let ls1 = st.lv.list_get(us1);
                let ls2 = st.lv.list_get(us2);
                if ls1.len() != ls2.len() || !ls1.iter().zip(ls2).all(|(&a, &b)| level_struct_eq(st, a, b)) {
                    return false;
                }
            }
            (E::App(f1, a1), E::App(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (E::Lam(_, _, t1, b1), E::Lam(_, _, t2, b2)) | (E::Pi(_, _, t1, b1), E::Pi(_, _, t2, b2)) => {
                stack.push((t1, t2));
                stack.push((b1, b2));
            }
            (E::Let(_, t1, v1, b1, _), E::Let(_, t2, v2, b2, _)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (E::Proj(s1, i1, e1), E::Proj(s2, i2, e2)) => {
                if s1 != s2 || i1 != i2 {
                    return false;
                }
                stack.push((e1, e2));
            }
            (E::Nat(n1), E::Nat(n2)) => {
                if n1 != n2 {
                    return false;
                }
            }
            (E::BigNat(i1), E::BigNat(i2)) => {
                if st.ex.bignats[i1 as usize] != st.ex.bignats[i2 as usize] {
                    return false;
                }
            }
            (E::Str(i1), E::Str(i2)) => {
                if st.ex.strs[i1 as usize] != st.ex.strs[i2 as usize] {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn level_struct_eq(st: &Store, a: Level, b: Level) -> bool {
    if a == b {
        return true;
    }
    match (st.lv.get(a), st.lv.get(b)) {
        (LNode::Zero, LNode::Zero) => true,
        (LNode::Succ(x), LNode::Succ(y)) => level_struct_eq(st, x, y),
        (LNode::Max(x1, y1), LNode::Max(x2, y2)) | (LNode::IMax(x1, y1), LNode::IMax(x2, y2)) => {
            level_struct_eq(st, x1, x2) && level_struct_eq(st, y1, y2)
        }
        (LNode::Param(n1), LNode::Param(n2)) => n1 == n2,
        _ => false,
    }
}

fn hints_eq(a: &Hints, b: &Hints) -> bool {
    match (a, b) {
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => true,
        (Hints::Regular(x), Hints::Regular(y)) => x == y,
        _ => false,
    }
}

/// Compare two `Const` entries for full structural equality (modulo binder names, binder infos, `mdata`, `let` nondep).
fn const_struct_eq(st: &Store, a: &Const, b: &Const) -> bool {
    if a.name != b.name || a.lparams != b.lparams || a.unsafe_ != b.unsafe_ || !expr_alpha_eq(st, a.ty, b.ty) {
        return false;
    }
    match (&a.kind, &b.kind) {
        (Kind::Axiom, Kind::Axiom) => true,
        (
            Kind::Def { value: v1, hints: h1, all: a1, partial: p1 },
            Kind::Def { value: v2, hints: h2, all: a2, partial: p2 },
        ) => p1 == p2 && hints_eq(h1, h2) && a1 == a2 && expr_alpha_eq(st, *v1, *v2),
        (Kind::Thm { value: v1, all: a1 }, Kind::Thm { value: v2, all: a2 }) => {
            a1 == a2 && expr_alpha_eq(st, v1.expect_ready(), v2.expect_ready())
        }
        (Kind::Opaque { value: v1, all: a1 }, Kind::Opaque { value: v2, all: a2 }) => {
            a1 == a2 && expr_alpha_eq(st, *v1, *v2)
        }
        (Kind::Quot(q1), Kind::Quot(q2)) => q1 == q2,
        (
            Kind::Induct { nparams: p1, nindices: i1, all: a1, ctors: c1, is_rec: r1, reflexive: x1, nnested: n1 },
            Kind::Induct { nparams: p2, nindices: i2, all: a2, ctors: c2, is_rec: r2, reflexive: x2, nnested: n2 },
        ) => p1 == p2 && i1 == i2 && a1 == a2 && c1 == c2 && r1 == r2 && x1 == x2 && n1 == n2,
        (
            Kind::Ctor { induct: i1, cidx: c1, nparams: p1, nfields: f1 },
            Kind::Ctor { induct: i2, cidx: c2, nparams: p2, nfields: f2 },
        ) => i1 == i2 && c1 == c2 && p1 == p2 && f1 == f2,
        (
            Kind::Rec { all: a1, nparams: p1, nindices: i1, nmotives: m1, nminors: mi1, rules: r1, k: k1 },
            Kind::Rec { all: a2, nparams: p2, nindices: i2, nmotives: m2, nminors: mi2, rules: r2, k: k2 },
        ) => {
            a1 == a2
                && p1 == p2
                && i1 == i2
                && m1 == m2
                && mi1 == mi2
                && k1 == k2
                && r1.len() == r2.len()
                && r1
                    .iter()
                    .zip(r2)
                    .all(|(x, y)| x.ctor == y.ctor && x.nfields == y.nfields && expr_alpha_eq(st, x.rhs, y.rhs))
        }
        _ => false,
    }
}

/// Verify that a constant in an exported or server `.olean` part is consistent with the private part:
/// - must exist in the private part with identical `levelParams` and `type`;
/// - if the shallower part carries a full body/inductive/ctor/rec/quot, it must equal the private part;
/// - otherwise an axiom stub in the shallower part is allowed only when the private part is a def, thm, or opaque
///   with matching `unsafe_` flag (unexposed definition/theorem stub under Lean's module system).
fn verify_part_constant(st: &Store, module: &str, part_name: &str, shallow: &Const, priv_map: &FxHashMap<Name, &Const>) -> Result<(), String> {
    let dname = st.names.display(shallow.name);
    let Some(&priv_c) = priv_map.get(&shallow.name) else {
        return Err(format!("{module}: {part_name} part declares '{dname}', absent from private part"));
    };
    if shallow.lparams != priv_c.lparams || !expr_alpha_eq(st, shallow.ty, priv_c.ty) {
        return Err(format!("{module}: {part_name} part disagrees with private part on signature of '{dname}'"));
    }
    if const_struct_eq(st, shallow, priv_c) {
        return Ok(());
    }
    // Under the module system (`Lean/AddDecl.lean:128-142`), an unexposed theorem, definition, or opaque constant is
    // exported as an axiom stub with `isUnsafe := safety != .safe` (so `partial` definitions export as `unsafe` axioms).
    if matches!(shallow.kind, Kind::Axiom) {
        let expected_unsafe = match &priv_c.kind {
            Kind::Thm { .. } => Some(false),
            Kind::Def { partial, .. } => Some(priv_c.unsafe_ || *partial),
            Kind::Opaque { .. } => Some(priv_c.unsafe_),
            _ => None,
        };
        if expected_unsafe == Some(shallow.unsafe_) {
            return Ok(());
        }
    }
    Err(format!("{module}: {part_name} part disagrees with private part on declaration '{dname}'"))
}

struct ModuleLoader {
    search_path: Vec<PathBuf>,
    release_core: Option<DependencySet>,
    release_core_index: FxHashMap<String, usize>,
    release_core_used: BTreeSet<String>,
}

impl ModuleLoader {
    fn new(sp: Vec<PathBuf>) -> Self {
        // All-or-nothing core fallback: if ANY core `.olean` exists on `LEAN_PATH`, never fall back to Leap's release.
        let any_core_olean = find_all_oleans(&sp).iter().any(|(m, _)| is_core_module(m));
        let (release_core, release_core_index) = if any_core_olean {
            (None, FxHashMap::default())
        } else {
            match crate::cli::try_toolchain_set() {
                Ok(dir) if dir.join("modules.txt").is_file() => {
                    let set = DependencySet::load(&dir);
                    let idx: FxHashMap<String, usize> =
                        set.modules.iter().enumerate().map(|(i, m)| (m.header.module.clone(), i)).collect();
                    (Some(set), idx)
                }
                _ => (None, FxHashMap::default()),
            }
        };
        Self { search_path: sp, release_core, release_core_index, release_core_used: BTreeSet::new() }
    }

    fn load(&mut self, st: &mut Store, module: &str) -> Result<LoadedModule, String> {
        if let Some(olean) = find_olean_on_path(module, &self.search_path) {
            return self.load_from_olean(st, module, &olean);
        }
        if is_core_module(module)
            && let Some(&k) = self.release_core_index.get(module)
        {
            self.release_core_used.insert(module.to_string());
            return self.load_from_release_core(st, module, k);
        }
        let expected = self
            .search_path
            .first()
            .map(|d| d.join(module_rel_olean(module)))
            .unwrap_or_else(|| module_rel_olean(module));
        Err(format!("object file '{}' of module {module} does not exist", expected.display()))
    }

    fn load_from_olean(&self, st: &mut Store, module: &str, olean: &Path) -> Result<LoadedModule, String> {
        let mut files: Vec<PathBuf> = vec![olean.to_path_buf()];
        let s_file = adjust_olean_level(olean, ".server");
        let has_server = s_file.is_file();
        let p_file = adjust_olean_level(olean, ".private");
        let has_private = has_server && p_file.is_file();
        if has_server {
            files.push(s_file);
            if has_private {
                files.push(p_file);
            }
        }
        let refs: Vec<&Path> = files.iter().map(PathBuf::as_path).collect();
        let image = Image::read_unhashed(&refs, &STOCK_TOOLCHAIN).map_err(|r| r.0)?;

        let n = files.len();
        let mut part_datas = Vec::with_capacity(n);
        for i in 0..n {
            part_datas.push(image.module_data(i).map_err(|e| format!("{module} part {i}: {e}"))?);
        }

        let decode_imports = |d: Ref<'_, lean::ModuleData>| -> Vec<PlanImport> {
            d.imports()
                .iter()
                .map(|imp| PlanImport {
                    module: crate::name::lean_module_text(imp.module()),
                    import_all: imp.import_all(),
                    is_exported: imp.is_exported(),
                    is_meta: imp.is_meta(),
                })
                .collect()
        };

        let exported_imports = decode_imports(part_datas[0]);
        let mut all_imports = exported_imports.clone();
        let mut seen_imp: FxHashSet<(String, bool, bool, bool)> =
            all_imports.iter().map(|i| (i.module.clone(), i.import_all, i.is_exported, i.is_meta)).collect();
        for d in &part_datas[1..] {
            for imp in decode_imports(*d) {
                if seen_imp.insert((imp.module.clone(), imp.import_all, imp.is_exported, imp.is_meta)) {
                    all_imports.push(imp);
                }
            }
        }

        let is_module = part_datas[n - 1].is_module();
        let mut dec = OleanDecoder::new(st);
        let mut private_consts = Vec::with_capacity(part_datas[n - 1].constants().len());
        for c in part_datas[n - 1].constants().iter() {
            private_consts.push(dec.constant(c)?);
        }

        let mut unexposed_defs = Vec::new();
        if n > 1 {
            let mut exported_consts = Vec::with_capacity(part_datas[0].constants().len());
            for c in part_datas[0].constants().iter() {
                exported_consts.push(dec.constant(c)?);
            }
            let server_consts = if n > 2 {
                let mut sc = Vec::with_capacity(part_datas[1].constants().len());
                for c in part_datas[1].constants().iter() {
                    sc.push(dec.constant(c)?);
                }
                Some(sc)
            } else {
                None
            };
            drop(dec);

            let priv_map: FxHashMap<Name, &Const> = private_consts.iter().map(|c| (c.name, c)).collect();
            let mut exported_is_axiom: FxHashMap<Name, bool> = FxHashMap::default();
            for ec in &exported_consts {
                verify_part_constant(st, module, "exported", ec, &priv_map)?;
                exported_is_axiom.insert(ec.name, matches!(ec.kind, Kind::Axiom));
            }
            if let Some(sc) = &server_consts {
                for c in sc {
                    verify_part_constant(st, module, "server", c, &priv_map)?;
                }
            }
            if is_module {
                for pc in &private_consts {
                    if let Kind::Def { partial: false, .. } = &pc.kind
                        && !pc.unsafe_
                    {
                        let exported_as_axiom = matches!(exported_is_axiom.get(&pc.name), Some(true) | None);
                        if exported_as_axiom {
                            unexposed_defs.push(pc.name);
                        }
                    }
                }
            }
        }

        Ok(LoadedModule {
            is_module,
            exported_imports,
            all_imports,
            consts: private_consts,
            unexposed_defs,
        })
    }

    /// Decode a Lean core module from Leap's release toolchain `Section::Module` and `Section::Constants` ONLY.
    /// Never reads `Section::Kernel`; every declaration is checked from scratch by `leap_kernel`.
    fn load_from_release_core(&self, st: &mut Store, module: &str, k: usize) -> Result<LoadedModule, String> {
        let set = self.release_core.as_ref().expect("release core set present");
        let art_entry = &set.modules[k];
        let art = art_entry.open_whole();
        let mod_bytes = art.section(ArtifactSection::Module).map_err(|e| format!("{module}: {e}"))?;
        let md: LeapModuleData =
            serde_json::from_slice(mod_bytes).map_err(|e| format!("{module}: decode ModuleData: {e}"))?;
        let is_module = md.visibility.get("module").and_then(|v| v.as_bool()).unwrap_or(false);
        let imports: Vec<PlanImport> = md
            .imports
            .iter()
            .map(|i| PlanImport {
                module: i.module.clone(),
                import_all: i.all,
                is_exported: i.exported,
                is_meta: false,
            })
            .collect();

        let sec = ConstSection::of_artifact(&art).map_err(|e| format!("{module}: {e}"))?;
        let mut memo = DecodeMemo::default();
        let empty_renames = FxHashMap::default();
        let mut sink = MutStoreSink { st, persist: false, renamed: &empty_renames };
        let mut consts = Vec::with_capacity(sec.const_count());
        for i in 0..sec.const_count() {
            consts.push(sec.decode_const(i, None, &mut sink, &mut memo));
        }

        let mut unexposed_defs = Vec::new();
        if is_module {
            let mut axiom_names = FxHashSet::default();
            for key in ["axioms", "absent"] {
                if let Some(arr) = md.visibility.get(key).and_then(|v| v.as_array()) {
                    for v in arr {
                        if let Some(n) = parse_name_json(&mut st.names, v) {
                            axiom_names.insert(n);
                        }
                    }
                }
            }
            for c in &consts {
                if let Kind::Def { partial: false, .. } = &c.kind
                    && !c.unsafe_
                    && axiom_names.contains(&c.name)
                {
                    unexposed_defs.push(c.name);
                }
            }
        }

        Ok(LoadedModule {
            is_module,
            exported_imports: imports.clone(),
            all_imports: imports,
            consts,
            unexposed_defs,
        })
    }

    fn report_release_core(&self) {
        if !self.release_core_used.is_empty() {
            eprintln!(
                "leanchecker: checked {} module(s) from Leap's own core, not stock Lean's core (no core .olean on LEAN_PATH)",
                self.release_core_used.len()
            );
        }
    }
}

fn parse_name_json(names: &mut crate::name::Names, v: &serde_json::Value) -> Option<Name> {
    if let Some(s) = v.as_str() {
        let mut cur = Name::ANON;
        for seg in s.split('.') {
            cur = names.str(cur, seg);
        }
        return Some(cur);
    }
    if let Some(arr) = v.as_array() {
        let mut cur = Name::ANON;
        for seg in arr {
            if let Some(s) = seg.as_str() {
                cur = names.str(cur, s);
            } else if let Some(n) = seg.as_u64() {
                cur = names.num(cur, n);
            } else {
                return None;
            }
        }
        return Some(cur);
    }
    None
}

// ---------------------------------------------------------------------------
// Kernel structural comparison & bidirectional inductive/ctor/rec verification
// ---------------------------------------------------------------------------

fn kname_eq(st: &Store, input: &Input, st_name: Name, k_name: kt::Name) -> bool {
    let mut parts = st.names.parts(st_name);
    let mut cur = k_name;
    while let Some(part) = parts.pop() {
        match (part, input.name_key(cur)) {
            (Part::Str(sym), leap_kernel::env::NameKey::Str(pre, s)) => {
                if st.names.sym_str(sym) != s.as_ref() {
                    return false;
                }
                cur = *pre;
            }
            (Part::Num(n), leap_kernel::env::NameKey::Num(pre, bn)) => {
                if bn != &BigUint::from(n) {
                    return false;
                }
                cur = *pre;
            }
            _ => return false,
        }
    }
    matches!(input.name_key(cur), leap_kernel::env::NameKey::Root)
}

fn klevel_eq(st: &Store, input: &Input, st_l: Level, k_l: kt::Level) -> bool {
    match (st.lv.get(st_l), input.get_level(k_l)) {
        (LNode::Zero, KUniv::Zero) => true,
        (LNode::Succ(a), KUniv::Succ(b)) => klevel_eq(st, input, a, b),
        (LNode::Max(a1, b1), KUniv::Max(a2, b2)) | (LNode::IMax(a1, b1), KUniv::IMax(a2, b2)) => {
            klevel_eq(st, input, a1, a2) && klevel_eq(st, input, b1, b2)
        }
        (LNode::Param(n1), KUniv::Param(n2)) => kname_eq(st, input, n1, n2),
        _ => false,
    }
}

fn kdisplay_eq(st: &Store, input: &mut Input, st_name: Name, k_name: kt::Name) -> bool {
    let disp = input.display_name(k_name);
    kname_eq(st, input, st_name, disp)
}

fn kexpr_eq(st: &Store, input: &mut Input, st_e: Expr, k_e: kt::Expr) -> bool {
    let mut stack = vec![(st_e, k_e)];
    let mut visited: FxHashSet<(Expr, kt::Expr)> = FxHashSet::default();
    while let Some((mut se, ke)) = stack.pop() {
        while let E::MData(_, inner) = st.get(se) {
            se = inner;
        }
        if !visited.insert((se, ke)) {
            continue;
        }
        let knode = input.get_node(ke);
        match (st.get(se), knode) {
            (E::BVar(i), KNode::Bound(j)) => {
                if i != j {
                    return false;
                }
            }
            (E::Sort(l1), KNode::Sort(l2)) => {
                if !klevel_eq(st, input, l1, l2) {
                    return false;
                }
            }
            (E::Const(n1, us1), KNode::Const(n2, us2)) => {
                if !kdisplay_eq(st, input, n1, n2) {
                    return false;
                }
                let ls1 = st.lv.list_get(us1);
                if ls1.len() != us2.len() || !ls1.iter().zip(us2.iter()).all(|(&a, &b)| klevel_eq(st, input, a, b)) {
                    return false;
                }
            }
            (E::App(f1, a1), KNode::App(f2, a2)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (E::Lam(_, _, t1, b1), KNode::Lam(t2, b2)) | (E::Pi(_, _, t1, b1), KNode::Pi(t2, b2)) => {
                stack.push((t1, t2));
                stack.push((b1, b2));
            }
            (E::Let(_, t1, v1, b1, _), KNode::Let(t2, v2, b2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (E::Proj(s1, i1, e1), KNode::Proj(s2, i2, e2)) => {
                if !kdisplay_eq(st, input, s1, s2) || i1.small() != Some(i2) {
                    return false;
                }
                stack.push((e1, e2));
            }
            (E::Nat(n1), KNode::Nat(n2)) => {
                if *n2 != BigUint::from(n1) {
                    return false;
                }
            }
            (E::BigNat(i1), KNode::Nat(n2)) => {
                if *n2 != st.ex.bignats[i1 as usize] {
                    return false;
                }
            }
            (E::Str(i1), KNode::Str(s2)) => {
                if st.ex.strs[i1 as usize].as_ref() != s2.as_str() {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn kparams_eq(st: &Store, input: &Input, st_params: &[Name], k_params: &[kt::Name]) -> bool {
    st_params.len() == k_params.len() && st_params.iter().zip(k_params).all(|(&a, &b)| kname_eq(st, input, a, b))
}

fn lookup_visible_decl<'a>(st: &Store, input: &'a mut Input, to: &mut ToKernel, name: Name) -> Option<&'a KDecl> {
    let kn = to.name(st, input, name);
    if !input.declared(kn) {
        return None;
    }
    let vis = input.visible_constant(kn);
    input.get_decl(vis).ok()
}

/// Compare every postponed inductive type, constructor, and recursor against what `leap_kernel` generated,
/// bidirectionally (every file entry matches the kernel, and every kernel-generated constructor/recursor for a
/// declared inductive block is present in the file).
fn verify_inductives_ctors_recs(
    st: &mut Store,
    input: &mut Input,
    to: &mut ToKernel,
    inducts: &[&Const],
    ctors: &[&Const],
    recs: &[&Const],
    all_consts: &FxHashMap<Name, &Const>,
) -> Result<(), String> {
    let ctor_names: FxHashSet<Name> = ctors.iter().map(|c| c.name).collect();
    let rec_names: FxHashSet<Name> = recs.iter().map(|c| c.name).collect();
    // Map each generated recursor (`<ind>.rec` and nested `<all[0]>.rec_1..nested`) to its enclosing block's `all`.
    let mut expected_rec_all: FxHashMap<Name, Vec<Name>> = FxHashMap::default();

    // 1. Check every inductive type's kernel-computed metadata and that all generated ctors/recs exist in the file.
    for ind in inducts {
        let dname = st.names.display(ind.name).to_string();
        let Kind::Induct { nparams, nindices, all, ctors: file_ctors, is_rec, reflexive, nnested } = &ind.kind else {
            continue;
        };
        let Some(kdecl) = lookup_visible_decl(st, input, to, ind.name).cloned() else {
            return Err(format!("No such inductive {dname}"));
        };
        let KKind::Inductive { params, indices, ctors: kctors, recursive, reflexive: kref, nested, all: kall, .. } =
            &kdecl.kind
        else {
            return Err(format!("Invalid inductive {dname}"));
        };
        let all_match = kall.len() == all.len()
            && kall.iter().zip(all).all(|(&kn, &sn)| kdisplay_eq(st, input, sn, kn));
        let ctors_match = kctors.len() == file_ctors.len()
            && kctors.iter().zip(file_ctors).all(|(&kn, &sn)| kdisplay_eq(st, input, sn, kn));
        let ok = kparams_eq(st, input, &ind.lparams, &kdecl.params)
            && kexpr_eq(st, input, ind.ty, kdecl.ty)
            && kdecl.unsafe_ == ind.unsafe_
            && *params == *nparams as usize
            && *indices == *nindices as usize
            && *recursive == *is_rec
            && *kref == *reflexive
            && *nested == *nnested as usize
            && all_match
            && ctors_match;
        if !ok {
            return Err(format!("Invalid inductive {dname}"));
        }
        for &cn in file_ctors {
            if !ctor_names.contains(&cn) {
                return Err(format!("No such constructor {}", st.names.display(cn)));
            }
        }
        // Check that every recursor generated by the kernel (`<ind>.rec` and nested `<all[0]>.rec_i`) exists in the file.
        let rec_name = st.names.str(ind.name, "rec");
        if lookup_visible_decl(st, input, to, rec_name).is_some() {
            expected_rec_all.insert(rec_name, all.clone());
            if !rec_names.contains(&rec_name) && !all_consts.contains_key(&rec_name) {
                return Err(format!("No such recursor {}", st.names.display(rec_name)));
            }
        }
        if *nested > 0 && all.first() == Some(&ind.name) {
            for i in 1..=*nested {
                let nrec = st.names.str(ind.name, &format!("rec_{i}"));
                if lookup_visible_decl(st, input, to, nrec).is_some() {
                    expected_rec_all.insert(nrec, all.clone());
                    if !rec_names.contains(&nrec) && !all_consts.contains_key(&nrec) {
                        return Err(format!("No such recursor {}", st.names.display(nrec)));
                    }
                }
            }
        }
    }

    // 2. Check every postponed constructor against the kernel's generated constructor.
    for c in ctors {
        let dname = st.names.display(c.name).to_string();
        let Kind::Ctor { induct, cidx, nparams, nfields } = &c.kind else { continue };
        let Some(kdecl) = lookup_visible_decl(st, input, to, c.name).cloned() else {
            return Err(format!("No such constructor {dname}"));
        };
        let KKind::Constructor { induct: kinduct, params, fields } = &kdecl.kind else {
            return Err(format!("No such constructor {dname}"));
        };
        let kth_ctor = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
            KKind::Inductive { ctors: kctors, .. } => kctors.get(*cidx as usize).copied(),
            _ => None,
        });
        let cidx_ok = kth_ctor.is_some_and(|kn| kdisplay_eq(st, input, c.name, kn));
        let ok = kparams_eq(st, input, &c.lparams, &kdecl.params)
            && kexpr_eq(st, input, c.ty, kdecl.ty)
            && kdecl.unsafe_ == c.unsafe_
            && kdisplay_eq(st, input, *induct, *kinduct)
            && *params == *nparams as usize
            && *fields == *nfields as usize
            && cidx_ok;
        if !ok {
            return Err(format!("Invalid constructor {dname}"));
        }
    }

    // 3. Check every postponed recursor against the kernel's generated recursor.
    for r in recs {
        let dname = st.names.display(r.name).to_string();
        let Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } = &r.kind else { continue };
        let Some(kdecl) = lookup_visible_decl(st, input, to, r.name).cloned() else {
            return Err(format!("No such recursor {dname}"));
        };
        let KKind::Recursor { params, indices, motives, minors, rules: krules, k: kk, induct: kinduct } = &kdecl.kind
        else {
            return Err(format!("No such recursor {dname}"));
        };
        let all_ok = if let Some(exp_all) = expected_rec_all.get(&r.name) {
            all == exp_all
        } else {
            let kall = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
                KKind::Inductive { all: kall, .. } => Some(kall.clone()),
                _ => None,
            });
            kall.is_some_and(|kall| {
                kall.len() == all.len()
                    && kall.iter().zip(all).all(|(&kn, &sn)| kdisplay_eq(st, input, sn, kn))
            })
        };
        let rules_ok = krules.len() == rules.len()
            && krules.iter().zip(rules).all(|(kr, sr)| {
                kdisplay_eq(st, input, sr.ctor, kr.ctor)
                    && kr.nfields == sr.nfields as usize
                    && kexpr_eq(st, input, sr.rhs, kr.rhs)
            });
        let ok = kparams_eq(st, input, &r.lparams, &kdecl.params)
            && kexpr_eq(st, input, r.ty, kdecl.ty)
            && kdecl.unsafe_ == r.unsafe_
            && *params == *nparams as usize
            && *indices == *nindices as usize
            && *motives == *nmotives as usize
            && *minors == *nminors as usize
            && *kk == *k
            && all_ok
            && rules_ok;
        if !ok {
            return Err(format!("Invalid recursor {dname}"));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Canonical quotient primitives & dependency-ordered replay into `Input`
// ---------------------------------------------------------------------------

/// Declare all four canonical quotient primitives (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`) matching Lean's
/// `Declaration.quotDecl`. `Eq` must already be declared in `input`.
fn declare_canonical_quotient(st: &mut Store, input: &mut Input, to: &mut ToKernel) -> Result<(), String> {
    let u = st.names.str(Name::ANON, "u");
    let v = st.names.str(Name::ANON, "v");
    let lu = st.lv.param(u);
    let lv = st.lv.param(v);
    let prop = st.sort(crate::level::LevelStore::ZERO);
    let sort_u = st.sort(lu);
    let sort_v = st.sort(lv);
    let a_n = st.names.str(Name::ANON, "α");
    let b_n = st.names.str(Name::ANON, "β");
    let r_n = st.names.str(Name::ANON, "r");
    let f_n = st.names.str(Name::ANON, "f");
    let x_n = st.names.str(Name::ANON, "a");
    let y_n = st.names.str(Name::ANON, "b");
    let q_n = st.names.str(Name::ANON, "q");

    let quot_n = st.names.str(Name::ANON, "Quot");
    let quot_mk_n = st.names.str(quot_n, "mk");
    let quot_lift_n = st.names.str(quot_n, "lift");
    let quot_ind_n = st.names.str(quot_n, "ind");
    let eq_n = st.names.str(Name::ANON, "Eq");

    // r : α → α → Prop (with α at bvar 0)
    let r_ty = {
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let inner = st.pi(Name::ANON, BI::Default, b1, prop);
        st.pi(Name::ANON, BI::Default, b0, inner)
    };

    // Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u
    let quot_ty = {
        let inner = st.pi(r_n, BI::Default, r_ty, sort_u);
        st.pi(a_n, BI::Implicit, sort_u, inner)
    };

    // Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot r
    let quot_mk_ty = {
        let q_c = st.cnst(quot_n, &[lu]);
        let b2 = st.bvar(2);
        let b1 = st.bvar(1);
        let q_a = st.app(q_c, b2);
        let q_ar = st.app(q_a, b1);
        let p_a = st.pi(x_n, BI::Default, b1, q_ar);
        let p_r = st.pi(r_n, BI::Default, r_ty, p_a);
        st.pi(a_n, BI::Implicit, sort_u, p_r)
    };

    // Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
    //   (∀ a b, r a b → f a = f b) → Quot r → β
    let quot_lift_ty = {
        // Depth under α(5), r(4), β(3), f(2), h(1), q(0) -> result β = bvar 3
        let b3 = st.bvar(3);
        let q_c = st.cnst(quot_n, &[lu]);
        // Under α(4), r(3), β(2), f(1), h(0): Quot.{u} α r = Quot #4 #3
        let b4 = st.bvar(4);
        let b3_1 = st.bvar(3);
        let q_ar = {
            let t = st.app(q_c, b4);
            st.app(t, b3_1)
        };
        let p_q = st.pi(q_n, BI::Default, q_ar, b3);
        // h : ∀ (a : α) (b : α), r a b → Eq.{v} β (f a) (f b)
        // Under α(3), r(2), β(1), f(0):
        //   a(2 -> α is 3), b(1 -> α is 4), _ : r a b (0 -> r is 4, a is 1, b is 0)
        //   body: Eq.{v} β(4) (f(3) a(2)) (f(3) b(1))
        let h_ty = {
            let eq_c = st.cnst(eq_n, &[lv]);
            let b4 = st.bvar(4);
            let b3 = st.bvar(3);
            let b2 = st.bvar(2);
            let b1 = st.bvar(1);
            let b0 = st.bvar(0);
            let eq_b = st.app(eq_c, b4);
            let fa = st.app(b3, b2);
            let fb = st.app(b3, b1);
            let eq_fa = st.app(eq_b, fa);
            let eq_fa_fb = st.app(eq_fa, fb);
            // r a b under α(5), r(4), β(3), f(2), a(1), b(0)
            let ra = st.app(b4, b1);
            let rab = st.app(ra, b0);
            let p_rab = st.pi(Name::ANON, BI::Default, rab, eq_fa_fb);
            let p_b = st.pi(y_n, BI::Default, b4, p_rab);
            st.pi(x_n, BI::Default, b3, p_b)
        };
        let p_h = st.pi(Name::ANON, BI::Default, h_ty, p_q);
        // f : α → β under α(2), r(1), β(0): α is #2, β is #1 under binder
        let b2_f = st.bvar(2);
        let b1_f = st.bvar(1);
        let f_ty = st.pi(Name::ANON, BI::Default, b2_f, b1_f);
        let p_f = st.pi(f_n, BI::Default, f_ty, p_h);
        let p_beta = st.pi(b_n, BI::Implicit, sort_v, p_f);
        let p_r = st.pi(r_n, BI::Implicit, r_ty, p_beta);
        st.pi(a_n, BI::Implicit, sort_u, p_r)
    };

    // Quot.ind.{u} : {α : Sort u} → {r : α → α → Prop} → {β : Quot r → Prop} →
    //   (∀ a, β (Quot.mk r a)) → ∀ q, β q
    let quot_ind_ty = {
        let q_c = st.cnst(quot_n, &[lu]);
        let qmk_c = st.cnst(quot_mk_n, &[lu]);
        let b3 = st.bvar(3);
        let b2 = st.bvar(2);
        let b1 = st.bvar(1);
        let b0 = st.bvar(0);
        // ∀ q : Quot α r, β q  (under α(3), r(2), β(1), h(0))
        let bq = st.app(b2, b0);
        let q_ar3 = {
            let t = st.app(q_c, b3);
            st.app(t, b2)
        };
        let p_q = st.pi(q_n, BI::Default, q_ar3, bq);
        // h : ∀ (a : α), β (Quot.mk.{u} α r a) (under α(2), r(1), β(0); inside a: α(3), r(2), β(1), a(0))
        let h_ty = {
            let mk_a = st.app(qmk_c, b3);
            let mk_ar = st.app(mk_a, b2);
            let mk_ara = st.app(mk_ar, b0);
            let beta_mk = st.app(b1, mk_ara);
            st.pi(x_n, BI::Default, b2, beta_mk)
        };
        let p_h = st.pi(Name::ANON, BI::Default, h_ty, p_q);
        // β : Quot α r → Prop (under α(1), r(0))
        let q_ar1 = {
            let t = st.app(q_c, b1);
            st.app(t, b0)
        };
        let beta_ty = st.pi(Name::ANON, BI::Default, q_ar1, prop);
        let p_beta = st.pi(b_n, BI::Implicit, beta_ty, p_h);
        let p_r = st.pi(r_n, BI::Implicit, r_ty, p_beta);
        st.pi(a_n, BI::Implicit, sort_u, p_r)
    };

    let entries: &[(Name, &[Name], Expr, QuotientKind)] = &[
        (quot_n, &[u], quot_ty, QuotientKind::Type),
        (quot_mk_n, &[u], quot_mk_ty, QuotientKind::Constructor),
        (quot_lift_n, &[u, v], quot_lift_ty, QuotientKind::Lift),
        (quot_ind_n, &[u], quot_ind_ty, QuotientKind::Induction),
    ];
    for &(name, lparams, ty, kind) in entries {
        let kn = to.name(st, input, name);
        let kn = input.declaration_name(kn);
        let params: Vec<_> = lparams.iter().map(|&p| to.name(st, input, p)).collect();
        let kty = to.expr(st, input, ty);
        input
            .declare(Declaration::Quotient { signature: Signature { name: kn, params, ty: kty }, kind })
            .map_err(|e| format!("while replaying declaration '{}':\n{e}", st.names.display(name)))?;
    }
    Ok(())
}

fn kernel_hints(h: &Hints) -> KHints {
    match h {
        Hints::Opaque => KHints::Opaque,
        Hints::Abbrev => KHints::Abbrev,
        Hints::Regular(n) => KHints::Regular(*n),
    }
}

fn collect_used_consts(st: &Store, root: Expr, out: &mut Vec<Name>) {
    let mut stack = vec![root];
    let mut seen: FxHashSet<Expr> = FxHashSet::default();
    while let Some(e) = stack.pop() {
        if !seen.insert(e) {
            continue;
        }
        match st.get(e) {
            E::Const(n, _) => out.push(n),
            E::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                stack.push(t);
                stack.push(b);
            }
            E::Let(_, t, v, b, _) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            E::Proj(s, _, x) => {
                out.push(s);
                stack.push(x);
            }
            E::MData(_, x) => stack.push(x),
            _ => {}
        }
    }
}

fn const_used_names(st: &Store, c: &Const) -> Vec<Name> {
    let mut out = Vec::new();
    collect_used_consts(st, c.ty, &mut out);
    if let Some(v) = c.eager_value() {
        collect_used_consts(st, v, &mut out);
    }
    if let Kind::Rec { rules, all, .. } = &c.kind {
        out.extend(all.iter().copied());
        for r in rules {
            out.push(r.ctor);
            collect_used_consts(st, r.rhs, &mut out);
        }
    }
    if let Kind::Ctor { induct, .. } = &c.kind {
        out.push(*induct);
    }
    out
}

/// Replay safe, non-partial `consts` into `input` in dependency order (matching `Lean/Replay.lean`: starting with
/// `String.ofList` and `Char.ofNat`, `Eq` before `Quot`), call `input.flush()`, and verify all inductive metadata,
/// constructors, recursors, and (when `verify_quots` is set) quotient constants bidirectionally.
/// Also checks any extra duplicate theorem proofs in `extra_thm_proofs` inside a rolled-back checkpoint.
/// Compact bitset over topological module indices `0..n` for O(n/64) transitive import closure unions.
#[derive(Clone)]
struct ModBitSet(Vec<u64>);

impl ModBitSet {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    fn insert(&mut self, idx: u32) {
        let i = idx as usize;
        self.0[i / 64] |= 1u64 << (i % 64);
    }
    fn union_with(&mut self, other: &Self) {
        for (a, &b) in self.0.iter_mut().zip(&other.0) {
            *a |= b;
        }
    }
    fn contains(&self, idx: u32) -> bool {
        let i = idx as usize;
        self.0.get(i / 64).is_some_and(|&w| (w & (1u64 << (i % 64))) != 0)
    }
    fn to_vec(&self) -> Vec<u32> {
        let mut out = Vec::new();
        for (wi, &word) in self.0.iter().enumerate() {
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros();
                out.push((wi * 64 + tz as usize) as u32);
                w &= w - 1;
            }
        }
        out
    }
}

/// O(1) query of safe non-partial constants declared in a module's transitive `.olean` import closure.
struct ImportLookup<'a> {
    owners: &'a FxHashMap<Name, Vec<(u32, Option<Block>)>>,
    trans: &'a ModBitSet,
}

impl<'a> ImportLookup<'a> {
    fn contains(&self, name: Name) -> bool {
        self.owners
            .get(&name)
            .is_some_and(|list| list.iter().any(|(m, _)| self.trans.contains(*m)))
    }

    /// Returns `None` if no transitive import declares `name`, `Some(Some(all))` if every visible
    /// imported copy is a safe theorem with identical `all`, or `Some(None)` otherwise.
    fn lookup(&self, name: Name) -> Option<Option<&'a Block>> {
        let list = self.owners.get(&name)?;
        let mut found: Option<Option<&'a Block>> = None;
        for (m, blk) in list {
            if !self.trans.contains(*m) {
                continue;
            }
            match found {
                None => found = Some(blk.as_ref()),
                Some(prev) => {
                    if prev != blk.as_ref() {
                        found = Some(None);
                    }
                }
            }
        }
        found
    }
}

fn replay_consts(
    st: &mut Store,
    input: &mut Input,
    to: &mut ToKernel,
    consts: &[Const],
    extra_thm_proofs: &[Const],
    visible_imports: Option<&ImportLookup<'_>>,
    verify_quots: bool,
) -> Result<(), String> {
    let by_name: FxHashMap<Name, &Const> = consts.iter().map(|c| (c.name, c)).collect();
    let mut remaining: BTreeSet<Name> = BTreeSet::new();
    let mut pending: FxHashSet<Name> = FxHashSet::default();
    let mut postponed_inducts: Vec<&Const> = Vec::new();
    let mut postponed_ctors: Vec<&Const> = Vec::new();
    let mut postponed_recs: Vec<&Const> = Vec::new();
    let mut postponed_quots: Vec<&Const> = Vec::new();
    let mut dup_view_thms: Vec<&Const> = Vec::new();
    let mut quot_declared = false;

    for c in consts {
        let is_partial = matches!(c.kind, Kind::Def { partial: true, .. });
        if !c.unsafe_ && !is_partial {
            remaining.insert(c.name);
        }
    }

    let string_n = st.names.str(Name::ANON, "String");
    let str_of_list = st.names.str(string_n, "ofList");
    let char_n = st.names.str(Name::ANON, "Char");
    let char_of_nat = st.names.str(char_n, "ofNat");
    let eq_name = st.names.str(Name::ANON, "Eq");

    #[allow(clippy::too_many_arguments)]
    fn replay_one<'a>(
        name: Name,
        st: &mut Store,
        input: &mut Input,
        to: &mut ToKernel,
        by_name: &FxHashMap<Name, &'a Const>,
        remaining: &mut BTreeSet<Name>,
        pending: &mut FxHashSet<Name>,
        postponed_inducts: &mut Vec<&'a Const>,
        postponed_ctors: &mut Vec<&'a Const>,
        postponed_recs: &mut Vec<&'a Const>,
        postponed_quots: &mut Vec<&'a Const>,
        dup_view_thms: &mut Vec<&'a Const>,
        visible_imports: Option<&ImportLookup<'_>>,
        quot_declared: &mut bool,
        eq_name: Name,
    ) -> Result<(), String> {
        if !remaining.remove(&name) {
            return Ok(());
        }
        pending.insert(name);
        let c = by_name[&name];
        let deps = const_used_names(st, c);
        for d in deps {
            if !by_name.contains_key(&d) && visible_imports.is_some_and(|vi| !vi.contains(d)) {
                return Err(format!("unknown constant '{}'", st.names.display(d)));
            }
            replay_one(
                d,
                st,
                input,
                to,
                by_name,
                remaining,
                pending,
                postponed_inducts,
                postponed_ctors,
                postponed_recs,
                postponed_quots,
                dup_view_thms,
                visible_imports,
                quot_declared,
                eq_name,
            )?;
        }
        if !pending.contains(&name) {
            return Ok(());
        }
        let dname = st.names.display(name).to_string();
        let res: Result<(), String> = (|| match &c.kind {
            Kind::Axiom => {
                let sig = make_sig(st, input, to, c);
                input.declare(Declaration::Axiom { signature: sig, unsafe_: c.unsafe_ }).map_err(|e| e.to_string())
            }
            Kind::Def { value, hints, .. } => {
                let sig = make_sig(st, input, to, c);
                let val = to.expr(st, input, *value);
                input
                    .declare(Declaration::Definition {
                        signature: sig,
                        value: val,
                        hints: kernel_hints(hints),
                        safety: Safety::Safe,
                    })
                    .map_err(|e| e.to_string())
            }
            Kind::Thm { value, all } => {
                // Match `Replay.lean:88-96`: skip a duplicate theorem only when the visible imported constant is a safe
                // theorem with the exact same `levelParams`, `type`, and `all` (never an imported `opaque`). Verify this
                // copy's proof after `input.flush()` in a rolled-back checkpoint so no checkpoint/rollback runs mid-module.
                let kn = to.name(st, input, c.name);
                if input.declared(kn) {
                    let is_matching_thm = visible_imports
                        .and_then(|vi| vi.lookup(c.name))
                        .and_then(|opt| opt)
                        .is_some_and(|imp_all| imp_all == all);
                    if is_matching_thm {
                        let vis = input.visible_constant(kn);
                        if let Some(existing) = input.get_decl(vis).ok().cloned()
                            && matches!(existing.kind, KKind::Opaque)
                            && !existing.unsafe_
                            && !existing.partial
                            && kparams_eq(st, input, &c.lparams, &existing.params)
                            && kexpr_eq(st, input, c.ty, existing.ty)
                        {
                            dup_view_thms.push(c);
                            return Ok(());
                        }
                    }
                    return Err(format!("environment already contains '{dname}'"));
                }
                let sig = make_sig(st, input, to, c);
                let val = to.expr(st, input, value.expect_ready());
                input.declare(Declaration::Theorem { signature: sig, value: val }).map_err(|e| e.to_string())
            }
            Kind::Opaque { value, .. } => {
                let sig = make_sig(st, input, to, c);
                let val = to.expr(st, input, *value);
                input
                    .declare(Declaration::Opaque { signature: sig, value: val, unsafe_: c.unsafe_ })
                    .map_err(|e| e.to_string())
            }
            Kind::Induct { nparams, all, .. } => {
                if !all.contains(&c.name) {
                    return Err(format!("inductive type '{dname}' is not listed in its own `all`"));
                }
                let mut block_types: Vec<&Const> = Vec::with_capacity(all.len());
                for n in all {
                    let t = by_name
                        .get(n)
                        .copied()
                        .ok_or_else(|| format!("missing mutual inductive type '{}'", st.names.display(*n)))?;
                    remaining.remove(&t.name);
                    pending.remove(&t.name);
                    block_types.push(t);
                }
                let mut ctor_lists: Vec<Vec<&Const>> = Vec::with_capacity(block_types.len());
                for t in &block_types {
                    let Kind::Induct { ctors, .. } = &t.kind else {
                        return Err(format!("expected inductive type for '{}'", st.names.display(t.name)));
                    };
                    let mut cs = Vec::with_capacity(ctors.len());
                    for cn in ctors {
                        let cc = by_name
                            .get(cn)
                            .copied()
                            .ok_or_else(|| format!("missing constructor '{}'", st.names.display(*cn)))?;
                        cs.push(cc);
                    }
                    ctor_lists.push(cs);
                }
                // Replay dependencies of every type and constructor in the mutual block first.
                for (t, cs) in block_types.iter().zip(&ctor_lists) {
                    for d in const_used_names(st, t) {
                        if !by_name.contains_key(&d) && visible_imports.is_some_and(|vi| !vi.contains(d)) {
                            return Err(format!("unknown constant '{}'", st.names.display(d)));
                        }
                        replay_one(
                            d,
                            st,
                            input,
                            to,
                            by_name,
                            remaining,
                            pending,
                            postponed_inducts,
                            postponed_ctors,
                            postponed_recs,
                            postponed_quots,
                            dup_view_thms,
                            visible_imports,
                            quot_declared,
                            eq_name,
                        )?;
                    }
                    for cc in cs {
                        for d in const_used_names(st, cc) {
                            if !by_name.contains_key(&d) && visible_imports.is_some_and(|vi| !vi.contains(d)) {
                                return Err(format!("unknown constant '{}'", st.names.display(d)));
                            }
                            replay_one(
                                d,
                                st,
                                input,
                                to,
                                by_name,
                                remaining,
                                pending,
                                postponed_inducts,
                                postponed_ctors,
                                postponed_recs,
                                postponed_quots,
                                dup_view_thms,
                                visible_imports,
                                quot_declared,
                                eq_name,
                            )?;
                        }
                    }
                }
                let sigs: Vec<Signature> = block_types.iter().map(|t| make_sig(st, input, to, t)).collect();
                let mut types = Vec::with_capacity(block_types.len());
                for ((t, cs), signature) in block_types.iter().zip(ctor_lists).zip(sigs) {
                    let Kind::Induct { nindices, .. } = &t.kind else { unreachable!() };
                    let mut constructors = Vec::with_capacity(cs.len());
                    for cc in cs {
                        let Kind::Ctor { nfields, .. } = &cc.kind else {
                            return Err(format!("expected constructor for '{}'", st.names.display(cc.name)));
                        };
                        constructors.push(Constructor {
                            signature: make_sig(st, input, to, cc),
                            fields: *nfields,
                            unsafe_: cc.unsafe_,
                        });
                    }
                    postponed_inducts.push(*t);
                    types.push(Inductive { signature, indices: *nindices, constructors, unsafe_: t.unsafe_ });
                }
                input.declare(Declaration::Inductive(InductiveBlock { params: *nparams, types })).map_err(|e| e.to_string())
            }
            Kind::Ctor { .. } => {
                postponed_ctors.push(c);
                Ok(())
            }
            Kind::Rec { .. } => {
                postponed_recs.push(c);
                Ok(())
            }
            Kind::Quot(_) => {
                postponed_quots.push(c);
                replay_one(
                    eq_name,
                    st,
                    input,
                    to,
                    by_name,
                    remaining,
                    pending,
                    postponed_inducts,
                    postponed_ctors,
                    postponed_recs,
                    postponed_quots,
                    dup_view_thms,
                    visible_imports,
                    quot_declared,
                    eq_name,
                )?;
                if !*quot_declared {
                    *quot_declared = true;
                    declare_canonical_quotient(st, input, to)?;
                }
                Ok(())
            }
        })();
        pending.remove(&name);
        res.map_err(|e| format!("while replaying declaration '{dname}':\n{e}"))
    }

    // String literals unfold to `String.ofList [Char.ofNat n, ...]`, so replay them first if present.
    for prelude_n in [str_of_list, char_of_nat] {
        replay_one(
            prelude_n,
            st,
            input,
            to,
            &by_name,
            &mut remaining,
            &mut pending,
            &mut postponed_inducts,
            &mut postponed_ctors,
            &mut postponed_recs,
            &mut postponed_quots,
            &mut dup_view_thms,
            visible_imports,
            &mut quot_declared,
            eq_name,
        )?;
    }

    let order: Vec<Name> = remaining.iter().copied().collect();
    for n in order {
        replay_one(
            n,
            st,
            input,
            to,
            &by_name,
            &mut remaining,
            &mut pending,
            &mut postponed_inducts,
            &mut postponed_ctors,
            &mut postponed_recs,
            &mut postponed_quots,
            &mut dup_view_thms,
            visible_imports,
            &mut quot_declared,
            eq_name,
        )?;
    }

    // Flush ALL queued checking jobs before any post-comparison or acceptance.
    input.flush().map_err(|e| e.to_string())?;

    // Check any duplicate theorems with distinct proofs inside a temporary checkpoint so every copy's proof is verified.
    for (idx, extra) in extra_thm_proofs.iter().chain(dup_view_thms.iter().copied()).enumerate() {
        let Kind::Thm { value, .. } = &extra.kind else { continue };
        let cp = input.checkpoint().map_err(|e| e.to_string())?;
        let memo = to.checkpoint();
        let fresh_name = st.names.str(extra.name, &format!("_leanchecker_dup_{idx}"));
        let kn = to.name(st, input, fresh_name);
        let kn = input.declaration_name(kn);
        let params: Vec<_> = extra.lparams.iter().map(|&p| to.name(st, input, p)).collect();
        let kty = to.expr(st, input, extra.ty);
        let kval = to.expr(st, input, value.expect_ready());
        let check = input
            .declare(Declaration::Theorem { signature: Signature { name: kn, params, ty: kty }, value: kval })
            .and_then(|()| input.flush());
        let rb = input.rollback(cp);
        to.rollback(memo);
        rb.map_err(|e| format!("while rolling back duplicate theorem '{}':\n{e}", st.names.display(extra.name)))?;
        check.map_err(|e| format!("while replaying duplicate theorem '{}':\n{e}", st.names.display(extra.name)))?;
    }

    if verify_quots {
        for q in &postponed_quots {
            let dname = st.names.display(q.name).to_string();
            let Kind::Quot(qkind) = q.kind else { continue };
            let Some(kdecl) = lookup_visible_decl(st, input, to, q.name).cloned() else {
                return Err(format!("Quotient constant mismatch on: {dname}"));
            };
            let kind_ok = matches!(
                (&kdecl.kind, qkind),
                (KKind::Quot(ks), 0) if ks == "type",
            ) || matches!(
                (&kdecl.kind, qkind),
                (KKind::Quot(ks), 1) if ks == "ctor",
            ) || matches!(
                (&kdecl.kind, qkind),
                (KKind::Quot(ks), 2) if ks == "lift",
            ) || matches!(
                (&kdecl.kind, qkind),
                (KKind::Quot(ks), 3) if ks == "ind",
            );
            let ok = kind_ok
                && !q.unsafe_
                && !kdecl.unsafe_
                && kparams_eq(st, input, &q.lparams, &kdecl.params)
                && kexpr_eq(st, input, q.ty, kdecl.ty);
            if !ok {
                return Err(format!("Quotient constant mismatch on: {dname}"));
            }
        }
    }

    verify_inductives_ctors_recs(st, input, to, &postponed_inducts, &postponed_ctors, &postponed_recs, &by_name)
}

fn make_sig(st: &Store, input: &mut Input, to: &mut ToKernel, c: &Const) -> Signature {
    let kn = to.name(st, input, c.name);
    let kn = input.declaration_name(kn);
    let params: Vec<_> = c.lparams.iter().map(|&p| to.name(st, input, p)).collect();
    let ty = to.expr(st, input, c.ty);
    Signature { name: kn, params, ty }
}

// ---------------------------------------------------------------------------
// Stock `subsumesInfo` for `--fresh` duplicate merge (`Lean/Environment.lean:2669`)
// ---------------------------------------------------------------------------

fn is_prop_cheap(st: &Store, env_map: &FxHashMap<Name, Const>, mut ty: Expr) -> bool {
    let mut args = 0usize;
    loop {
        match st.get(ty) {
            E::Pi(_, _, _, b) => ty = b,
            E::MData(_, x) => ty = x,
            _ => break,
        }
    }
    let mut head = ty;
    loop {
        match st.get(head) {
            E::App(f, _) => {
                args += 1;
                head = f;
            }
            E::MData(_, x) => head = x,
            _ => break,
        }
    }
    let E::Const(n, _) = st.get(head) else { return false };
    let Some(c) = env_map.get(&n) else { return false };
    let mut pty = c.ty;
    let mut p_args = 0usize;
    loop {
        match st.get(pty) {
            E::Pi(_, _, _, b) => {
                p_args += 1;
                pty = b;
            }
            E::MData(_, x) => pty = x,
            _ => break,
        }
    }
    p_args == args && matches!(st.get(pty), E::Sort(l) if matches!(st.lv.get(l), LNode::Zero))
}

fn subsumes_info(st: &Store, env_map: &FxHashMap<Name, Const>, c1: &Const, c2: &Const) -> bool {
    if c1.name != c2.name || c1.lparams != c2.lparams || !expr_alpha_eq(st, c1.ty, c2.ty) {
        return false;
    }
    match (&c1.kind, &c2.kind) {
        (Kind::Thm { all: a1, .. }, Kind::Thm { all: a2, .. }) => a1 == a2,
        (Kind::Thm { all: a1, .. }, Kind::Axiom) => *a1 == Block::Alone && !c2.unsafe_,
        (Kind::Axiom, Kind::Axiom) => c1.unsafe_ == c2.unsafe_ && is_prop_cheap(st, env_map, c1.ty),
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Mode 1 (`--fresh`) and Mode 2 (default: full in-run check of targets and imports)
// ---------------------------------------------------------------------------

fn check_olean(opts: &CliOpts) -> Result<i32, String> {
    let sp = search_path();
    let targets: Vec<String> = if opts.positional.is_empty() {
        vec![current_module_from_manifest()?]
    } else {
        let mut out = Vec::with_capacity(opts.positional.len());
        for arg in &opts.positional {
            if parse_module_name(arg).is_none() {
                return Err(format!("Could not resolve module: {arg}"));
            }
            out.push(arg.clone());
        }
        out
    };

    let all_oleans = find_all_oleans(&sp);
    let mut loader = ModuleLoader::new(sp);

    let mut target_modules: Vec<String> = Vec::new();
    let mut target_seen: FxHashSet<String> = FxHashSet::default();
    for target in &targets {
        let mut found = false;
        for (m, _) in &all_oleans {
            if (!opts.fresh && module_is_prefix_of(target, m)) || target == m {
                if target_seen.insert(m.clone()) {
                    target_modules.push(m.clone());
                }
                found = true;
            }
        }
        if !found
            && is_core_module(target)
            && let Some(set) = &loader.release_core
        {
            for m in &set.modules {
                let mn = &m.header.module;
                if (!opts.fresh && module_is_prefix_of(target, mn)) || target == mn {
                    if target_seen.insert(mn.clone()) {
                        target_modules.push(mn.clone());
                    }
                    found = true;
                }
            }
        }
        if !found {
            return Err(format!("Could not find any oleans for: {target}"));
        }
    }

    if opts.fresh {
        if target_modules.len() != 1 {
            return Err(format!(
                "--fresh flag is only valid when specifying a single module:\n[{}]",
                target_modules.join(", ")
            ));
        }
        let m = &target_modules[0];
        if opts.verbose {
            println_unless_silent(&format!("replaying {m} with --fresh"), opts.silent);
        }
        replay_from_fresh(&mut loader, m)?;
        loader.report_release_core();
        return Ok(0);
    }

    if target_modules.is_empty() {
        return Err("no target modules found".into());
    }

    replay_default_targets(&mut loader, &target_modules, opts.verbose, opts.silent)?;
    loader.report_release_core();
    Ok(0)
}

/// Mode 1: `--fresh <module>` — load full private transitive closure, apply stock's `subsumesInfo` duplicate rule,
/// check both proofs of any duplicate theorem with a distinct proof, and replay into a fresh `Input`.
fn replay_from_fresh(loader: &mut ModuleLoader, root_mod: &str) -> Result<(), String> {
    let mut st = Store::empty();
    let mut loaded: FxHashMap<String, LoadedModule> = FxHashMap::default();
    let mut order: Vec<String> = Vec::new();
    let mut visiting: FxHashSet<String> = FxHashSet::default();

    fn dfs(
        name: &str,
        loader: &mut ModuleLoader,
        st: &mut Store,
        loaded: &mut FxHashMap<String, LoadedModule>,
        order: &mut Vec<String>,
        visiting: &mut FxHashSet<String>,
    ) -> Result<(), String> {
        if loaded.contains_key(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(format!("cyclic module import involving {name}"));
        }
        let m = loader.load(st, name)?;
        let imps: Vec<String> = m.all_imports.iter().map(|i| i.module.clone()).collect();
        loaded.insert(name.to_string(), m);
        for imp in imps {
            dfs(&imp, loader, st, loaded, order, visiting)?;
        }
        visiting.remove(name);
        order.push(name.to_string());
        Ok(())
    }

    dfs(root_mod, loader, &mut st, &mut loaded, &mut order, &mut visiting)?;

    // Merge constants in topological import order enforcing stock's `subsumesInfo` rule.
    let mut merged: FxHashMap<Name, Const> = FxHashMap::default();
    let mut extra_thm_proofs: Vec<Const> = Vec::new();
    for mname in &order {
        let m = loaded.remove(mname).expect("loaded module");
        for c in m.consts {
            if let Some(prev) = merged.get(&c.name) {
                if subsumes_info(&st, &merged, prev, &c) {
                    if let (Kind::Thm { value: v1, .. }, Kind::Thm { value: v2, .. }) = (&prev.kind, &c.kind)
                        && !expr_alpha_eq(&st, v1.expect_ready(), v2.expect_ready())
                    {
                        extra_thm_proofs.push(c);
                    }
                    continue;
                }
                if subsumes_info(&st, &merged, &c, prev) {
                    if let (Kind::Thm { value: v1, .. }, Kind::Thm { value: v2, .. }) = (&c.kind, &prev.kind)
                        && !expr_alpha_eq(&st, v1.expect_ready(), v2.expect_ready())
                    {
                        extra_thm_proofs.push(prev.clone());
                    }
                    merged.insert(c.name, c);
                    continue;
                }
                return Err(format!(
                    "import {mname} failed, environment already contains '{}'",
                    st.names.display(c.name)
                ));
            }
            merged.insert(c.name, c);
        }
    }

    let consts: Vec<Const> = merged.into_values().collect();
    let mut input = Input::new(kernel_threads());
    let mut to = ToKernel::new();
    replay_consts(&mut st, &mut input, &mut to, &consts, &extra_thm_proofs, None, true)
}

/// Mode 2: default `[mods...]` — check targets and their transitive import DAG from scratch in a fresh `Input` using
/// per-module kernel views.
fn replay_default_targets(
    loader: &mut ModuleLoader,
    targets: &[String],
    verbose: bool,
    silent: bool,
) -> Result<(), String> {
    let mut st = Store::empty();
    let mut loaded: FxHashMap<String, LoadedModule> = FxHashMap::default();
    let mut topo: Vec<String> = Vec::new();
    let mut visiting: FxHashSet<String> = FxHashSet::default();
    let target_set: FxHashSet<&str> = targets.iter().map(String::as_str).collect();

    fn dfs(
        name: &str,
        loader: &mut ModuleLoader,
        st: &mut Store,
        loaded: &mut FxHashMap<String, LoadedModule>,
        topo: &mut Vec<String>,
        visiting: &mut FxHashSet<String>,
    ) -> Result<(), String> {
        if loaded.contains_key(name) {
            return Ok(());
        }
        if !visiting.insert(name.to_string()) {
            return Err(format!("cyclic module import involving {name}"));
        }
        let m = loader.load(st, name)?;
        let imps: Vec<String> = m.exported_imports.iter().map(|i| i.module.clone()).collect();
        loaded.insert(name.to_string(), m);
        for imp in imps {
            dfs(&imp, loader, st, loaded, topo, visiting)?;
        }
        visiting.remove(name);
        topo.push(name.to_string());
        Ok(())
    }

    for t in targets {
        if let Err(e) = dfs(t, loader, &mut st, &mut loaded, &mut topo, &mut visiting) {
            eprintln!("leanchecker found a problem in {t}");
            return Err(e);
        }
    }

    let mut input = Input::new(kernel_threads());
    let mut to = ToKernel::new();
    let mod_index: FxHashMap<String, u32> =
        topo.iter().enumerate().map(|(i, name)| (name.clone(), i as u32)).collect();
    for (i, name) in topo.iter().enumerate() {
        input.name_native_module(i as u32, name).map_err(|e| e.to_string())?;
    }

    // Track committed kernel section hashes, import-all closures, and constant-owner metadata
    // (for O(1) `Replay.lean:88-96` duplicate-theorem matching and closed-world `.olean` reference checks).
    let n_mods = topo.len();
    let mut section_hashes: Vec<Option<Hash>> = vec![None; n_mods];
    let mut mod_import_all_closure: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    let mut mod_trans_imports: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    // For each safe non-partial constant name: list of `(module_idx, Some(all) for Thm / None otherwise)`.
    let mut const_owners: FxHashMap<Name, Vec<(u32, Option<Block>)>> = FxHashMap::default();
    for (i, name) in topo.iter().enumerate() {
        let m = &loaded[name];
        for c in &m.consts {
            if c.unsafe_ || matches!(c.kind, Kind::Def { partial: true, .. }) {
                continue;
            }
            let entry = match &c.kind {
                Kind::Thm { all, .. } => (i as u32, Some(all.clone())),
                _ => (i as u32, None),
            };
            const_owners.entry(c.name).or_default().push(entry);
        }
    }

    // Determine which modules are imported by any downstream module in the DAG.
    let mut needed_downstream = vec![false; n_mods];
    for name in &topo {
        let m = &loaded[name];
        for imp in &m.exported_imports {
            if let Some(&j) = mod_index.get(&imp.module) {
                needed_downstream[j as usize] = true;
            }
        }
    }

    let toolchain = crate::artifact::toolchain();
    let total_imports = topo.iter().filter(|m| !target_set.contains(m.as_str())).count();
    let mut checked_imports = 0usize;
    let mut last_progress = Instant::now();

    for (idx, name) in topo.iter().enumerate() {
        let is_target = target_set.contains(name.as_str());
        let m = loaded.remove(name).expect("loaded module");

        let mut direct_k_imports: Vec<KImport> = Vec::with_capacity(m.exported_imports.len());
        let mut expose_private = ModBitSet::new(n_mods);
        let mut trans_imps = ModBitSet::new(n_mods);
        for imp in &m.exported_imports {
            let j = mod_index[&imp.module];
            let sh = section_hashes[j as usize]
                .ok_or_else(|| format!("{name}: import {} was not committed", imp.module))?;
            direct_k_imports.push(KImport { module: j, hash: sh });
            trans_imps.insert(j);
            trans_imps.union_with(&mod_trans_imports[j as usize]);
            if imp.import_all {
                expose_private.insert(j);
                expose_private.union_with(&mod_import_all_closure[j as usize]);
            }
        }
        let expose_all = !m.is_module;
        let expose_private_vec: Vec<u32> = if expose_all { Vec::new() } else { expose_private.to_vec() };
        mod_import_all_closure[idx] = expose_private;
        mod_trans_imports[idx] = trans_imps;
        let visible_imports = ImportLookup { owners: &const_owners, trans: &mod_trans_imports[idx] };

        let k_mod = KModule {
            index: idx as u32,
            name,
            toolchain,
            imports: &direct_k_imports,
            partial_axioms: &[],
            expose_all,
            expose_private_of: &expose_private_vec,
        };

        if is_target {
            if verbose {
                println_unless_silent(&format!("replaying {name}"), silent);
            }
        } else if verbose {
            println_unless_silent(&format!("rechecking import {name}"), silent);
        }

        // Check every module from its decoded `.olean` bytes in this run; no cached record is reused.
        let cp = input.begin_module_artifact(&k_mod).map_err(|e| {
            if is_target {
                eprintln!("leanchecker found a problem in {name}");
            }
            format!("{name}: {e}")
        })?;
        let memo_cp = to.checkpoint();

        let check_res = replay_consts(&mut st, &mut input, &mut to, &m.consts, &[], Some(&visible_imports), true);
        if let Err(e) = check_res {
            let rb = input.rollback_module_artifact(cp);
            to.rollback(memo_cp);
            if is_target {
                eprintln!("leanchecker found a problem in {name}");
            }
            if let Err(rbe) = rb {
                return Err(format!("{e}\nrollback failed for {name}: {rbe}"));
            }
            return Err(e);
        }

        if needed_downstream[idx] || !is_target {
            let section = input.commit_module_artifact(cp, &k_mod, Provenance::StandIn).map_err(|e| {
                if is_target {
                    eprintln!("leanchecker found a problem in {name}");
                }
                format!("{name}: {e}")
            })?;
            if !m.unexposed_defs.is_empty() {
                let unexp_k: Vec<kt::Name> = m.unexposed_defs.iter().map(|&n| to.name(&st, &mut input, n)).collect();
                input.register_unexposed_defs(idx as u32, &unexp_k).map_err(|e| format!("{name}: {e}"))?;
            }
            section_hashes[idx] = Some(section.hash);
        } else {
            // Leaf target not needed downstream: roll back its view cleanly.
            input.rollback_module_artifact(cp).map_err(|e| format!("{name}: {e}"))?;
            to.rollback(memo_cp);
        }

        if !is_target {
            checked_imports += 1;
            if total_imports > 10 && last_progress.elapsed() >= Duration::from_secs(5) {
                eprintln!("leanchecker: checking imports ({checked_imports}/{total_imports})...");
                last_progress = Instant::now();
            }
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Mode 3: `--from-export <file>` matching `LeanExport/Parse.lean` & `LeanChecker.lean`
// ---------------------------------------------------------------------------

struct ExportParser<'a> {
    st: &'a mut Store,
    names: FxHashMap<u64, Name>,
    levels: FxHashMap<u64, Level>,
    exprs: FxHashMap<u64, Expr>,
    consts: FxHashMap<Name, Const>,
    order: Vec<Name>,
}

impl<'a> ExportParser<'a> {
    fn new(st: &'a mut Store) -> Self {
        let mut names = FxHashMap::default();
        names.insert(0, Name::ANON);
        let mut levels = FxHashMap::default();
        levels.insert(0, crate::level::LevelStore::ZERO);
        Self { st, names, levels, exprs: FxHashMap::default(), consts: FxHashMap::default(), order: Vec::new() }
    }

    fn get_name(&self, idx: u64) -> Result<Name, String> {
        self.names.get(&idx).copied().ok_or_else(|| format!("Name not found {idx}"))
    }

    fn add_name(&mut self, idx: u64, n: Name) -> Result<(), String> {
        if self.names.contains_key(&idx) {
            return Err(format!("Name index {idx} bound twice"));
        }
        self.names.insert(idx, n);
        Ok(())
    }

    fn get_level(&self, idx: u64) -> Result<Level, String> {
        self.levels.get(&idx).copied().ok_or_else(|| format!("Level not found {idx}"))
    }

    fn add_level(&mut self, idx: u64, l: Level) -> Result<(), String> {
        if self.levels.contains_key(&idx) {
            return Err(format!("Level index {idx} bound twice"));
        }
        self.levels.insert(idx, l);
        Ok(())
    }

    fn get_expr(&self, idx: u64) -> Result<Expr, String> {
        self.exprs.get(&idx).copied().ok_or_else(|| format!("Expr not found {idx}"))
    }

    fn add_expr(&mut self, idx: u64, e: Expr) -> Result<(), String> {
        if self.exprs.contains_key(&idx) {
            return Err(format!("Expr index {idx} bound twice"));
        }
        self.exprs.insert(idx, e);
        Ok(())
    }

    fn add_const(&mut self, c: Const) -> Result<(), String> {
        if self.consts.contains_key(&c.name) {
            return Err(format!("Duplicate declaration: {}", self.st.names.display(c.name)));
        }
        self.order.push(c.name);
        self.consts.insert(c.name, c);
        Ok(())
    }

    fn req_u64(v: &serde_json::Value, what: &str) -> Result<u64, String> {
        v.as_u64().ok_or_else(|| what.to_string())
    }

    fn req_field<'b>(obj: &'b serde_json::Map<String, serde_json::Value>, k: &str, what: &str) -> Result<&'b serde_json::Value, String> {
        obj.get(k).ok_or_else(|| what.to_string())
    }

    fn get_name_list(&self, arr: &[serde_json::Value]) -> Result<Vec<Name>, String> {
        arr.iter()
            .map(|v| {
                let i = Self::req_u64(v, "failed to convert to name idx")?;
                self.get_name(i)
            })
            .collect()
    }

    fn parse_line(&mut self, line: &str) -> Result<(), String> {
        let val: serde_json::Value = serde_json::from_str(line).map_err(|e| format!("Invalid JSON: {e}"))?;
        let obj = val.as_object().ok_or_else(|| "Expected JSON object".to_string())?;
        if obj.len() == 1 {
            let (k, v) = obj.iter().next().unwrap();
            let data = v.as_object().ok_or_else(|| format!("Unknown export object with keys [{k}]"))?;
            return match k.as_str() {
                "axiom" => self.parse_axiom(data),
                "def" => self.parse_def(data),
                "thm" => self.parse_thm(data),
                "opaque" => self.parse_opaque(data),
                "quot" => self.parse_quot(data),
                "inductive" => self.parse_inductive(data),
                _ => Err(format!("Unknown export object with keys [{k}]")),
            };
        }
        if obj.len() == 2 {
            if let Some(iv) = obj.get("in") {
                let idx = Self::req_u64(iv, "Name index invalid")?;
                if let Some(d) = obj.get("str") {
                    let m = d.as_object().ok_or("Name.str invalid")?;
                    let pre = self.get_name(Self::req_u64(Self::req_field(m, "pre", "Name.str invalid")?, "Name.str invalid")?)?;
                    let s = Self::req_field(m, "str", "Name.str invalid")?.as_str().ok_or("Name.str invalid")?;
                    let n = self.st.names.str(pre, s);
                    return self.add_name(idx, n);
                }
                if let Some(d) = obj.get("num") {
                    let m = d.as_object().ok_or("Name.num invalid")?;
                    let pre = self.get_name(Self::req_u64(Self::req_field(m, "pre", "Name.str invalid")?, "Name.str invalid")?)?;
                    let i = Self::req_u64(Self::req_field(m, "i", "Name.num invalid")?, "Name.num invalid")?;
                    let n = self.st.names.num(pre, i);
                    return self.add_name(idx, n);
                }
            } else if let Some(iv) = obj.get("il") {
                let idx = Self::req_u64(iv, "Level index invalid")?;
                if let Some(d) = obj.get("succ") {
                    let u = self.get_level(Self::req_u64(d, "Level.succ invalid")?)?;
                    let l = self.st.lv.succ(u);
                    return self.add_level(idx, l);
                }
                if let Some(d) = obj.get("max") {
                    let a = d.as_array().filter(|x| x.len() == 2).ok_or("Level.max invalid")?;
                    let u = self.get_level(Self::req_u64(&a[0], "Level.max invalid")?)?;
                    let v = self.get_level(Self::req_u64(&a[1], "Level.max invalid")?)?;
                    let l = self.st.lv.max_raw(u, v);
                    return self.add_level(idx, l);
                }
                if let Some(d) = obj.get("imax") {
                    let a = d.as_array().filter(|x| x.len() == 2).ok_or("Level.imax invalid")?;
                    let u = self.get_level(Self::req_u64(&a[0], "Level.imax invalid")?)?;
                    let v = self.get_level(Self::req_u64(&a[1], "Level.imax invalid")?)?;
                    let l = self.st.lv.imax_raw(u, v);
                    return self.add_level(idx, l);
                }
                if let Some(d) = obj.get("param") {
                    let n = self.get_name(Self::req_u64(d, "Level.param invalid")?)?;
                    let l = self.st.lv.param(n);
                    return self.add_level(idx, l);
                }
            } else if let Some(iv) = obj.get("ie") {
                let idx = Self::req_u64(iv, "Expr index invalid")?;
                if let Some(d) = obj.get("bvar") {
                    let i = u32::try_from(Self::req_u64(d, "Expr.bvar invalid")?).map_err(|_| "Expr.bvar invalid")?;
                    let e = self.st.bvar(i);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("sort") {
                    let u = self.get_level(Self::req_u64(d, "Expr.sort invalid")?)?;
                    let e = self.st.sort(u);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("const") {
                    let m = d.as_object().ok_or("Expr.const invalid")?;
                    let n = self.get_name(Self::req_u64(Self::req_field(m, "name", "Expr.const invalid")?, "Expr.const invalid")?)?;
                    let us_arr = Self::req_field(m, "us", "Expr.const invalid")?.as_array().ok_or("Expr.const invalid")?;
                    let mut us = Vec::with_capacity(us_arr.len());
                    for u in us_arr {
                        us.push(self.get_level(Self::req_u64(u, "Expr.const invalid")?)?);
                    }
                    let e = self.st.cnst(n, &us);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("app") {
                    let m = d.as_object().ok_or("Expr.app invalid")?;
                    let f = self.get_expr(Self::req_u64(Self::req_field(m, "fn", "Expr.app invalid")?, "Expr.app invalid")?)?;
                    let a = self.get_expr(Self::req_u64(Self::req_field(m, "arg", "Expr.app invalid")?, "Expr.app invalid")?)?;
                    let e = self.st.app(f, a);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("lam") {
                    let m = d.as_object().ok_or("Expr.lam invalid")?;
                    let n = self.get_name(Self::req_u64(Self::req_field(m, "name", "Expr.lam invalid")?, "Expr.lam invalid")?)?;
                    let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "Expr.lam invalid")?, "Expr.lam invalid")?)?;
                    let body = self.get_expr(Self::req_u64(Self::req_field(m, "body", "Expr.lam invalid")?, "Expr.lam invalid")?)?;
                    let bi = parse_bi(Self::req_field(m, "binderInfo", "Expr.lam invalid")?.as_str().ok_or("Expr.lam invalid")?)?;
                    let e = self.st.lam(n, bi, ty, body);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("forallE") {
                    let m = d.as_object().ok_or("Expr.forallE invalid")?;
                    let n = self.get_name(Self::req_u64(Self::req_field(m, "name", "Expr.forallE invalid")?, "Expr.forallE invalid")?)?;
                    let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "Expr.forallE invalid")?, "Expr.forallE invalid")?)?;
                    let body = self.get_expr(Self::req_u64(Self::req_field(m, "body", "Expr.forallE invalid")?, "Expr.forallE invalid")?)?;
                    let bi = parse_bi(Self::req_field(m, "binderInfo", "Expr.forallE invalid")?.as_str().ok_or("Expr.forallE invalid")?)?;
                    let e = self.st.pi(n, bi, ty, body);
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("letE") {
                    let m = d.as_object().ok_or("Expr.letE invalid")?;
                    let n = self.get_name(Self::req_u64(Self::req_field(m, "name", "Expr.letE invalid")?, "Expr.letE invalid")?)?;
                    let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "Expr.letE invalid")?, "Expr.letE invalid")?)?;
                    let v = self.get_expr(Self::req_u64(Self::req_field(m, "value", "Expr.letE invalid")?, "Expr.letE invalid")?)?;
                    let b = self.get_expr(Self::req_u64(Self::req_field(m, "body", "Expr.letE invalid")?, "Expr.letE invalid")?)?;
                    let nd = Self::req_field(m, "nondep", "Expr.letE invalid")?.as_bool().ok_or("Expr.letE invalid")?;
                    let e = self.st.mk(E::Let(n, ty, v, b, nd));
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("proj") {
                    let m = d.as_object().ok_or("Expr.proj invalid")?;
                    let tn = self.get_name(Self::req_u64(Self::req_field(m, "typeName", "Expr.proj invalid")?, "Expr.proj invalid")?)?;
                    let pidx = Self::req_u64(Self::req_field(m, "idx", "Expr.proj invalid")?, "Expr.proj invalid")?;
                    let s = self.get_expr(Self::req_u64(Self::req_field(m, "struct", "Expr.proj invalid")?, "Expr.proj invalid")?)?;
                    let pi = match u32::try_from(pidx) {
                        Ok(i) => ProjIndex::Small(i),
                        Err(_) => self.st.ex.proj_index(BigUint::from(pidx)),
                    };
                    let e = self.st.mk(E::Proj(tn, pi, s));
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("natVal") {
                    let s = d.as_str().ok_or("Expr.lit natVal invalid")?;
                    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                        return Err("Expr.lit natVal invalid".into());
                    }
                    let e = if let Ok(n) = s.parse::<u64>() {
                        self.st.nat_lit(n)
                    } else {
                        let big = s.parse::<BigUint>().map_err(|_| "Expr.lit natVal invalid")?;
                        let i = self.st.ex.bignats.intern(big);
                        self.st.mk(E::BigNat(i))
                    };
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("strVal") {
                    let s = d.as_str().ok_or("Expr.lit strVal invalid")?;
                    let i = self.st.ex.strs.intern(s.into());
                    let e = self.st.mk(E::Str(i));
                    return self.add_expr(idx, e);
                }
                if let Some(d) = obj.get("mdata") {
                    let m = d.as_object().ok_or("Expr.mdata invalid")?;
                    let inner = self.get_expr(Self::req_u64(Self::req_field(m, "expr", "Expr.mdata invalid")?, "Expr.mdata invalid")?)?;
                    let _ = Self::req_field(m, "data", "Expr.mdata invalid")?.as_object().ok_or("Expr.mdata invalid")?;
                    let e = self.st.mdata(KV(0), inner);
                    return self.add_expr(idx, e);
                }
            }
        }
        let keys: Vec<_> = obj.keys().cloned().collect();
        Err(format!("Unknown export object with keys [{}]", keys.join(", ")))
    }

    fn parse_axiom(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let name = self.get_name(Self::req_u64(Self::req_field(data, "name", "axiomInfo invalid")?, "axiomInfo invalid")?)?;
        let lparams = self.get_name_list(Self::req_field(data, "levelParams", "axiomInfo invalid")?.as_array().ok_or("axiomInfo invalid")?)?;
        let ty = self.get_expr(Self::req_u64(Self::req_field(data, "type", "axiomInfo invalid")?, "axiomInfo invalid")?)?;
        let is_unsafe = Self::req_field(data, "isUnsafe", "axiomInfo invalid")?.as_bool().ok_or("axiomInfo invalid")?;
        self.add_const(Const { name, lparams, ty, kind: Kind::Axiom, unsafe_: is_unsafe })
    }

    fn parse_def(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let name = self.get_name(Self::req_u64(Self::req_field(data, "name", "defnInfo invalid")?, "defnInfo invalid")?)?;
        let lparams = self.get_name_list(Self::req_field(data, "levelParams", "defnInfo invalid")?.as_array().ok_or("defnInfo invalid")?)?;
        let ty = self.get_expr(Self::req_u64(Self::req_field(data, "type", "defnInfo invalid")?, "defnInfo invalid")?)?;
        let value = self.get_expr(Self::req_u64(Self::req_field(data, "value", "defnInfo invalid")?, "defnInfo invalid")?)?;
        let hints = match Self::req_field(data, "hints", "defnInfo invalid")? {
            serde_json::Value::String(s) if s == "opaque" => Hints::Opaque,
            serde_json::Value::String(s) if s == "abbrev" => Hints::Abbrev,
            serde_json::Value::Object(m) => {
                let h = u32::try_from(Self::req_u64(
                    Self::req_field(m, "regular", "defnInfo invalid")?,
                    "defnInfo invalid",
                )?)
                .map_err(|_| "defnInfo invalid")?;
                Hints::Regular(h)
            }
            _ => return Err("defnInfo invalid".into()),
        };
        let safety_s = Self::req_field(data, "safety", "defnInfo invalid")?.as_str().ok_or("defnInfo invalid")?;
        let (unsafe_, partial) = match safety_s {
            "unsafe" => (true, false),
            "safe" => (false, false),
            "partial" => (false, true),
            other => return Err(format!("Unknown safety parameter: {other}")),
        };
        let all = Block::of(
            name,
            self.get_name_list(Self::req_field(data, "all", "defnInfo invalid")?.as_array().ok_or("defnInfo invalid")?)?,
        );
        self.add_const(Const { name, lparams, ty, kind: Kind::Def { value, hints, all, partial }, unsafe_ })
    }

    fn parse_thm(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let name = self.get_name(Self::req_u64(Self::req_field(data, "name", "thmInfo invalid")?, "thmInfo invalid")?)?;
        let lparams = self.get_name_list(Self::req_field(data, "levelParams", "thmInfo invalid")?.as_array().ok_or("thmInfo invalid")?)?;
        let ty = self.get_expr(Self::req_u64(Self::req_field(data, "type", "thmInfo invalid")?, "thmInfo invalid")?)?;
        let value = self.get_expr(Self::req_u64(Self::req_field(data, "value", "thmInfo invalid")?, "thmInfo invalid")?)?;
        let all = Block::of(
            name,
            self.get_name_list(Self::req_field(data, "all", "thmInfo invalid")?.as_array().ok_or("thmInfo invalid")?)?,
        );
        self.add_const(Const { name, lparams, ty, kind: Kind::Thm { value: value.into(), all }, unsafe_: false })
    }

    fn parse_opaque(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let name = self.get_name(Self::req_u64(Self::req_field(data, "name", "opaqueInfo invalid")?, "opaqueInfo invalid")?)?;
        let lparams = self.get_name_list(Self::req_field(data, "levelParams", "opaqueInfo invalid")?.as_array().ok_or("opaqueInfo invalid")?)?;
        let ty = self.get_expr(Self::req_u64(Self::req_field(data, "type", "opaqueInfo invalid")?, "opaqueInfo invalid")?)?;
        let value = self.get_expr(Self::req_u64(Self::req_field(data, "value", "opaqueInfo invalid")?, "opaqueInfo invalid")?)?;
        let is_unsafe = match data.get("isUnsafe") {
            None => false,
            Some(v) => v.as_bool().ok_or("axiomInfo invalid")?,
        };
        let all = Block::of(
            name,
            self.get_name_list(Self::req_field(data, "all", "opaqueInfo invalid")?.as_array().ok_or("opaqueInfo invalid")?)?,
        );
        self.add_const(Const { name, lparams, ty, kind: Kind::Opaque { value, all }, unsafe_: is_unsafe })
    }

    fn parse_quot(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let name = self.get_name(Self::req_u64(Self::req_field(data, "name", "quotInfo invalid")?, "quotInfo invalid")?)?;
        let lparams = self.get_name_list(Self::req_field(data, "levelParams", "quotInfo invalid")?.as_array().ok_or("quotInfo invalid")?)?;
        let ty = self.get_expr(Self::req_u64(Self::req_field(data, "type", "quotInfo invalid")?, "quotInfo invalid")?)?;
        let kind = match Self::req_field(data, "kind", "quotInfo invalid")?.as_str().ok_or("quotInfo invalid")? {
            "type" => 0,
            "ctor" => 1,
            "lift" => 2,
            "ind" => 3,
            other => return Err(format!("unknown quot kind: {other}")),
        };
        self.add_const(Const { name, lparams, ty, kind: Kind::Quot(kind), unsafe_: false })
    }

    fn parse_inductive(&mut self, data: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
        let types = Self::req_field(data, "types", "Inductive invalid, no `types`")?.as_array().ok_or("Inductive invalid, no `types`")?;
        let ctors = Self::req_field(data, "ctors", "Inductive invalid, no `ctors`")?.as_array().ok_or("Inductive invalid, no `ctors`")?;
        let recs = Self::req_field(data, "recs", "Inductive invalid, no `recs`")?.as_array().ok_or("Inductive invalid, no `recs`")?;
        for t in types {
            let m = t.as_object().ok_or("inductInfo invalid: Expected JSON object")?;
            let name = self.get_name(Self::req_u64(Self::req_field(m, "name", "inductInfo invalid")?, "inductInfo invalid")?)?;
            let lparams = self.get_name_list(Self::req_field(m, "levelParams", "inductInfo invalid")?.as_array().ok_or("inductInfo invalid")?)?;
            let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "inductInfo invalid")?, "inductInfo invalid")?)?;
            let nparams = u32::try_from(Self::req_u64(Self::req_field(m, "numParams", "inductInfo invalid")?, "inductInfo invalid")?)
                .map_err(|_| "inductInfo invalid")?;
            let nindices = u32::try_from(Self::req_u64(Self::req_field(m, "numIndices", "inductInfo invalid")?, "inductInfo invalid")?)
                .map_err(|_| "inductInfo invalid")?;
            let all = self.get_name_list(Self::req_field(m, "all", "inductInfo invalid")?.as_array().ok_or("inductInfo invalid")?)?;
            let ctors_n = self.get_name_list(Self::req_field(m, "ctors", "inductInfo invalid")?.as_array().ok_or("inductInfo invalid")?)?;
            let nnested = u32::try_from(Self::req_u64(Self::req_field(m, "numNested", "inductInfo invalid")?, "inductInfo invalid")?)
                .map_err(|_| "inductInfo invalid")?;
            let is_rec = Self::req_field(m, "isRec", "inductInfo invalid")?.as_bool().ok_or("inductInfo invalid")?;
            let is_unsafe = Self::req_field(m, "isUnsafe", "inductInfo invalid")?.as_bool().ok_or("inductInfo invalid")?;
            let reflexive = Self::req_field(m, "isReflexive", "inductInfo invalid")?.as_bool().ok_or("inductInfo invalid")?;
            self.add_const(Const {
                name,
                lparams,
                ty,
                kind: Kind::Induct { nparams, nindices, all, ctors: ctors_n, is_rec, reflexive, nnested },
                unsafe_: is_unsafe,
            })?;
        }
        for c in ctors {
            let m = c.as_object().ok_or("ctorInfo invalid")?;
            let name = self.get_name(Self::req_u64(Self::req_field(m, "name", "ctorInfo invalid")?, "ctorInfo invalid")?)?;
            let lparams = self.get_name_list(Self::req_field(m, "levelParams", "ctorInfo invalid")?.as_array().ok_or("ctorInfo invalid")?)?;
            let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "ctorInfo invalid")?, "ctorInfo invalid")?)?;
            let induct = self.get_name(Self::req_u64(Self::req_field(m, "induct", "ctorInfo invalid")?, "ctorInfo invalid")?)?;
            let cidx = u32::try_from(Self::req_u64(Self::req_field(m, "cidx", "ctorInfo invalid")?, "ctorInfo invalid")?)
                .map_err(|_| "ctorInfo invalid")?;
            let nparams = u32::try_from(Self::req_u64(Self::req_field(m, "numParams", "ctorInfo invalid")?, "ctorInfo invalid")?)
                .map_err(|_| "ctorInfo invalid")?;
            let nfields = u32::try_from(Self::req_u64(Self::req_field(m, "numFields", "ctorInfo invalid")?, "ctorInfo invalid")?)
                .map_err(|_| "ctorInfo invalid")?;
            let is_unsafe = Self::req_field(m, "isUnsafe", "ctorInfo invalid")?.as_bool().ok_or("ctorInfo invalid")?;
            self.add_const(Const { name, lparams, ty, kind: Kind::Ctor { induct, cidx, nparams, nfields }, unsafe_: is_unsafe })?;
        }
        for r in recs {
            let m = r.as_object().ok_or("recInfo invalid")?;
            let name = self.get_name(Self::req_u64(Self::req_field(m, "name", "recInfo invalid")?, "recInfo invalid")?)?;
            let lparams = self.get_name_list(Self::req_field(m, "levelParams", "recInfo invalid")?.as_array().ok_or("recInfo invalid")?)?;
            let ty = self.get_expr(Self::req_u64(Self::req_field(m, "type", "recInfo invalid")?, "recInfo invalid")?)?;
            let all = self.get_name_list(Self::req_field(m, "all", "recInfo invalid")?.as_array().ok_or("recInfo invalid")?)?;
            let nparams = u32::try_from(Self::req_u64(Self::req_field(m, "numParams", "recInfo invalid")?, "recInfo invalid")?)
                .map_err(|_| "recInfo invalid")?;
            let nindices = u32::try_from(Self::req_u64(Self::req_field(m, "numIndices", "recInfo invalid")?, "recInfo invalid")?)
                .map_err(|_| "recInfo invalid")?;
            let nmotives = u32::try_from(Self::req_u64(Self::req_field(m, "numMotives", "recInfo invalid")?, "recInfo invalid")?)
                .map_err(|_| "recInfo invalid")?;
            let nminors = u32::try_from(Self::req_u64(Self::req_field(m, "numMinors", "recInfo invalid")?, "recInfo invalid")?)
                .map_err(|_| "recInfo invalid")?;
            let k = Self::req_field(m, "k", "recInfo invalid")?.as_bool().ok_or("recInfo invalid")?;
            let is_unsafe = Self::req_field(m, "isUnsafe", "recInfo invalid")?.as_bool().ok_or("recInfo invalid")?;
            let rules_arr = Self::req_field(m, "rules", "recInfo invalid")?.as_array().ok_or("recInfo invalid")?;
            let mut rules = Vec::with_capacity(rules_arr.len());
            for rv in rules_arr {
                let rm = rv.as_object().ok_or("recInfo invalid")?;
                let ctor = self.get_name(Self::req_u64(Self::req_field(rm, "ctor", "recInfo invalid")?, "recInfo invalid")?)?;
                let nfields = u32::try_from(Self::req_u64(Self::req_field(rm, "nfields", "recInfo invalid")?, "recInfo invalid")?)
                    .map_err(|_| "recInfo invalid")?;
                let rhs = self.get_expr(Self::req_u64(Self::req_field(rm, "rhs", "recInfo invalid")?, "recInfo invalid")?)?;
                rules.push(RecRule { ctor, nfields, rhs });
            }
            self.add_const(Const {
                name,
                lparams,
                ty,
                kind: Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k },
                unsafe_: is_unsafe,
            })?;
        }
        Ok(())
    }
}

fn parse_bi(s: &str) -> Result<BI, String> {
    match s {
        "default" => Ok(BI::Default),
        "implicit" => Ok(BI::Implicit),
        "strictImplicit" => Ok(BI::StrictImplicit),
        "instImplicit" => Ok(BI::Inst),
        other => Err(format!("Invalid binder info: {other}")),
    }
}

fn parse_export_reader(st: &mut Store, reader: impl BufRead) -> Result<FxHashMap<Name, Const>, String> {
    let mut parser = ExportParser::new(st);
    let mut lines = reader.lines();
    // Skip metadata header line (matching `LeanExport.Parse.parseMdata`).
    let _ = lines.next().transpose().map_err(|e| format!("failed to read export header: {e}"))?;
    for line in lines {
        let line = line.map_err(|e| format!("failed to read export line: {e}"))?;
        parser.parse_line(&line)?;
    }
    Ok(parser.consts)
}

fn check_export(args: &[String], silent: bool) -> Result<i32, String> {
    if args.len() != 1 {
        return Err(format!("Exactly one export file expected but got: [{}]", args.join(", ")));
    }
    let file = File::open(&args[0]).map_err(|e| format!("{}: {e}", args[0]))?;
    let mut st = Store::empty();
    let orig_consts = parse_export_reader(&mut st, BufReader::new(file))?;

    let quot_n = st.names.str(Name::ANON, "Quot");
    let quot_mk_n = st.names.str(quot_n, "mk");
    let quot_lift_n = st.names.str(quot_n, "lift");
    let quot_ind_n = st.names.str(quot_n, "ind");
    let stripped = [quot_mk_n, quot_lift_n, quot_ind_n];

    let replay_list: Vec<Const> = orig_consts
        .iter()
        .filter(|&(n, _)| !stripped.contains(n))
        .map(|(_, c)| c.clone())
        .collect();

    let mut input = Input::new(kernel_threads());
    let mut to = ToKernel::new();
    if let Err(e) = replay_consts(&mut st, &mut input, &mut to, &replay_list, &[], None, false) {
        println_unless_silent(&format!("Lean default kernel rejects the solution: {e}"), silent);
        return Ok(1);
    }
    println_unless_silent("Lean default kernel accepts the solution", silent);

    let verify_targets = [
        (quot_n, "type"),
        (quot_mk_n, "ctor"),
        (quot_lift_n, "lift"),
        (quot_ind_n, "ind"),
    ];
    for (qn, expected_kind_str) in verify_targets {
        if let Some(orig) = orig_consts.get(&qn) {
            let dname = st.names.display(qn);
            let Some(kdecl) = lookup_visible_decl(&st, &mut input, &mut to, qn).cloned() else {
                println_unless_silent(
                    &format!("Quotient post-check rejects the solution: Could not find quotient constant in final kernel env: {dname}"),
                    silent,
                );
                return Ok(1);
            };
            let kind_ok = matches!(
                (&orig.kind, &kdecl.kind),
                (Kind::Quot(q), KKind::Quot(ks))
                    if ks == expected_kind_str
                        && matches!((q, expected_kind_str), (0, "type") | (1, "ctor") | (2, "lift") | (3, "ind"))
            );
            let ok = kind_ok
                && !orig.unsafe_
                && !kdecl.unsafe_
                && kparams_eq(&st, &input, &orig.lparams, &kdecl.params)
                && kexpr_eq(&st, &mut input, orig.ty, kdecl.ty);
            if !ok {
                println_unless_silent(
                    &format!("Quotient post-check rejects the solution: Quotient constant mismatch on: {dname}"),
                    silent,
                );
                return Ok(1);
            }
        }
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_parses_stock_flags() {
        let a: Vec<String> = ["--fresh", "-v", "Mathlib.Logic.Relation"].iter().map(|s| s.to_string()).collect();
        let o = parse_cli(&a);
        assert!(o.fresh && o.verbose && !o.from_export && !o.silent);
        assert_eq!(o.positional, vec!["Mathlib.Logic.Relation"]);

        let b: Vec<String> = ["--from-export", "--silent", "out.ndjson"].iter().map(|s| s.to_string()).collect();
        let o = parse_cli(&b);
        assert!(o.from_export && o.silent && !o.fresh && !o.verbose);
        assert_eq!(o.positional, vec!["out.ndjson"]);
    }

    #[test]
    fn export_parser_valid_and_malformed() {
        let valid = "\
{\"meta\":{\"formatVersion\":\"3.1.0\"}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"P\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n";
        let mut st = Store::empty();
        let consts = parse_export_reader(&mut st, valid.as_bytes()).expect("valid export");
        assert_eq!(consts.len(), 1);

        // Duplicate declaration must fail.
        let dup = format!("{valid}{{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}}}\n");
        let mut st2 = Store::empty();
        let err = parse_export_reader(&mut st2, dup.as_bytes()).unwrap_err();
        assert!(err.contains("Duplicate declaration"), "unexpected error: {err}");

        // Unknown key must fail.
        let bad = "{\"meta\":{}}\n{\"bogus\":1}\n";
        let mut st3 = Store::empty();
        assert!(parse_export_reader(&mut st3, bad.as_bytes()).is_err());
    }

    #[test]
    fn export_replay_accepts_valid_and_rejects_bad_proof() {
        let good = "\
{\"meta\":{\"formatVersion\":\"3.1.0\"}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n\
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"a\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n\
{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n\
{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n\
{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":2,\"all\":[3]}}\n";
        let mut st = Store::empty();
        let cs = parse_export_reader(&mut st, good.as_bytes()).unwrap();
        let list: Vec<Const> = cs.into_values().collect();
        let mut input = Input::new(NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        replay_consts(&mut st, &mut input, &mut to, &list, &[], None, true).expect("good proof");

        // Bad proof: theorem `t : A := A` (wrong type).
        let bad = "\
{\"meta\":{\"formatVersion\":\"3.1.0\"}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n\
{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n\
{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n\
{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":1,\"all\":[3]}}\n";
        let mut st2 = Store::empty();
        let cs2 = parse_export_reader(&mut st2, bad.as_bytes()).unwrap();
        let list2: Vec<Const> = cs2.into_values().collect();
        let mut input2 = Input::new(NonZeroUsize::MIN);
        let mut to2 = ToKernel::new();
        assert!(replay_consts(&mut st2, &mut input2, &mut to2, &list2, &[], None, true).is_err());
    }

    #[test]
    fn part_consistency_rejects_mismatched_body() {
        let mut st = Store::empty();
        let f = st.names.str(Name::ANON, "f");
        let prop = st.sort(crate::level::LevelStore::ZERO);
        let v1 = st.nat_lit(1);
        let v2 = st.nat_lit(2);
        let priv_c = Const {
            name: f,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: v2, hints: Hints::Opaque, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let exp_mismatch = Const {
            name: f,
            lparams: vec![],
            ty: prop,
            kind: Kind::Def { value: v1, hints: Hints::Opaque, all: Block::Alone, partial: false },
            unsafe_: false,
        };
        let exp_stub = Const { name: f, lparams: vec![], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let mut priv_map = FxHashMap::default();
        priv_map.insert(f, &priv_c);

        assert!(verify_part_constant(&st, "M", "exported", &exp_stub, &priv_map).is_ok());
        assert!(verify_part_constant(&st, "M", "exported", &exp_mismatch, &priv_map).is_err());
    }

    #[test]
    fn export_parser_rejects_signed_nat_and_overflow_hint_and_missing_self_induct() {
        let signed_nat = "{\"meta\":{\"formatVersion\":\"3.1.0\"}}\n{\"ie\":0,\"natVal\":\"+5\"}\n";
        let mut st = Store::empty();
        assert!(parse_export_reader(&mut st, signed_nat.as_bytes()).is_err());

        let big_hint = "\
{\"meta\":{\"formatVersion\":\"3.1.0\"}}\n\
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n\
{\"ie\":0,\"sort\":0}\n\
{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":{\"regular\":4294967296},\"safety\":\"safe\",\"all\":[1]}}\n";
        let mut st2 = Store::empty();
        assert!(parse_export_reader(&mut st2, big_hint.as_bytes()).is_err());

        // Inductive whose `all` omits itself must be refused rather than silently skipped.
        let mut st3 = Store::empty();
        let a_n = st3.names.str(Name::ANON, "A");
        let b_n = st3.names.str(Name::ANON, "B");
        let prop = st3.sort(crate::level::LevelStore::ZERO);
        let consts = vec![
            Const {
                name: a_n,
                lparams: vec![],
                ty: prop,
                kind: Kind::Induct {
                    nparams: 0,
                    nindices: 0,
                    all: vec![b_n],
                    ctors: vec![],
                    is_rec: false,
                    reflexive: false,
                    nnested: 0,
                },
                unsafe_: false,
            },
            Const {
                name: b_n,
                lparams: vec![],
                ty: prop,
                kind: Kind::Induct {
                    nparams: 0,
                    nindices: 0,
                    all: vec![b_n],
                    ctors: vec![],
                    is_rec: false,
                    reflexive: false,
                    nnested: 0,
                },
                unsafe_: false,
            },
        ];
        let mut inp = Input::new(NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        let err = replay_consts(&mut st3, &mut inp, &mut to, &consts, &[], None, true).unwrap_err();
        assert!(err.contains("not listed in its own `all`"), "unexpected error: {err}");
    }
}
