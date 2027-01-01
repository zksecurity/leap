#![forbid(unsafe_code)]
//! `bin/leanchecker`: verify Lean `.olean` files and NDJSON exports with Leap's kernel (`leap_kernel::parse::Input`).
//!
//! Matches stock Lean 4's `leanchecker` CLI (`--fresh`, `--from-export`, `-v`/`--verbose`, `--silent`, default
//! `lake-manifest.json` target, exit codes and machine-parsed stdout), while always announcing on `stderr` that
//! Leap's kernel performed the check.
//!
//! Verification rules:
//! - `--fresh`, `--from-export`, and `leap check` verify every declaration and proof from scratch in this run
//!   using Leap's kernel; no prior check, bootstrap image, or cached record is reused.
//! - Default mode (`leanchecker [mods...]`) checks every target module in full (including its theorem proofs)
//!   while trusting the proofs of imported theorems (declaring omitted imported theorems as safe axioms, so a
//!   target's proof may depend on them without verifying their proofs), matching stock Lean's `leanchecker`.
//! - A module's constants use only constants of the module and of what it imports, directly or not, and none rests on itself within its module.
//!   Stock's `--fresh`, which has the constants of all modules in one environment, accepts a proof that uses another module's.
//! - Every `.olean` module's exported and server parts are checked for consistency against its most private part.
//! - Every inductive type's metadata and every constructor and recursor are verified bidirectionally against what
//!   `leap_kernel` generated, after `input.flush()` succeeds. Expression comparison erases binder names, binder info,
//!   `let` non-dependence flags, and `mdata` nodes (as `leap_kernel` does).
//! - When no Lean core (`Init`/`Std`/`Lean`/`Lake`) `.olean` exists on `LEAN_PATH`, core modules are decoded from
//!   Leap's release toolchain `Section::Constants` (never `Section::Kernel`), all-or-nothing (checked from scratch
//!   with `--fresh`, or with imported theorem proofs omitted in default mode).

use crate::env::{Block, Const, Hints, Kind, RecRule, Store};
use crate::expr::{BI, E, Expr, KV, ProjIndex};
use crate::kernel::ToKernel;
use crate::level::{LNode, Level, Levels};
use crate::name::{Name, Part};
use lean_rt::verified::Toolchain;
use leap_kernel::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature,
};
use leap_kernel::env::{Decl as KDecl, Hints as KHints, Kind as KKind};
use leap_kernel::parse::Input;
use leap_kernel::term::{self as kt, Node as KNode, Univ as KUniv};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{BufRead, BufReader};
use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

pub(super) const STOCK_TOOLCHAIN: Toolchain<'static> =
    Toolchain { version: env!("LEAN_VERSION"), githash: env!("LEAN_GITHASH") };
/// Literal-support constant names matching `kernel/src/term.rs` (`NAT_LITERAL_NAMES`,
/// `BYTE_ARRAY_LITERAL_NAMES`, `STRING_LITERAL_NAMES`). Shared by both `leanchecker.rs` and
/// `leanchecker_stream.rs`.
pub(super) const NAT_LITERAL_SUPPORT_NAMES: [&str; 3] = ["Nat", "Nat.zero", "Nat.succ"];
pub(super) const BYTE_ARRAY_LITERAL_SUPPORT_NAMES: [&str; 12] = [
    "ByteArray", "ByteArray.mk", "Array", "Array.mk", "UInt8", "UInt8.ofNat",
    "List", "List.nil", "List.cons", "Nat", "Nat.zero", "Nat.succ",
];
pub(super) const STRING_LITERAL_SUPPORT_NAMES: [&str; 16] = [
    "String", "String.ofList", "Char", "Char.ofNat",
    "ByteArray", "ByteArray.mk", "Array", "Array.mk", "UInt8", "UInt8.ofNat",
    "List", "List.nil", "List.cons", "Nat", "Nat.zero", "Nat.succ",
];

const CORE_ROOTS: &[&str] = &["Init", "Std", "Lean", "Lake"];

const HELP: &str = "\
leanchecker (Leap) — verify Lean .oleap/.olean files and NDJSON exports using Leap's kernel.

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

Note: checking is performed by Leap's kernel, not Lean's C++ kernel. By default Leap checks the
targets and the imported declarations they need, trusting imported theorem proofs (omitted
imported theorems are declared as axioms); use `--fresh` or `leap check` to check every
declaration, proof, and axiom from scratch. File decoding runs in a separate process apart from
the kernel.";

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
    set_dir: Option<PathBuf>,
    positional: Vec<String>,
}

fn parse_cli(args: &[String]) -> CliOpts {
    let mut from_export = false;
    let mut fresh = false;
    let mut verbose = false;
    let mut silent = false;
    let mut set_dir = None;
    let mut positional = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--from-export" => from_export = true,
            "--fresh" => fresh = true,
            "-v" | "--verbose" => verbose = true,
            "--silent" => silent = true,
            "--set" => {
                if let Some(next) = args.get(i + 1) {
                    set_dir = Some(PathBuf::from(next));
                    i += 1;
                }
            }
            s if s.starts_with("--set=") => {
                set_dir = Some(PathBuf::from(&s["--set=".len()..]));
            }
            s if s.starts_with('-') => {}
            _ => positional.push(args[i].clone()),
        }
        i += 1;
    }
    CliOpts { from_export, fresh, verbose, silent, set_dir, positional }
}

pub(super) fn println_unless_silent(msg: &str, silent: bool) {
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

pub(super) fn kernel_threads() -> NonZeroUsize {
    if let Ok(v) = std::env::var("LEAN_NUM_THREADS")
        && let Ok(n) = v.trim().parse::<usize>()
        && let Some(nz) = NonZeroUsize::new(n)
    {
        return nz;
    }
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

/// Find `.olean` modules matching `target` (exact match, plus `<target>.*` submodules when `include_prefix` is true)
/// without scanning unrelated subtrees on `LEAN_PATH`.
fn find_oleans_for_target(sp: &[PathBuf], target: &str, include_prefix: bool) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    let segs: Vec<&str> = target.split('.').collect();
    let mut rel_dir = PathBuf::new();
    for s in &segs {
        rel_dir.push(s);
    }
    let mut rel_file = rel_dir.clone();
    rel_file.set_extension("olean");

    for root in sp {
        if !root.is_dir() {
            continue;
        }
        let exact = root.join(&rel_file);
        if exact.is_file() && seen.insert(target.to_string()) {
            out.push(target.to_string());
        }
        if include_prefix {
            let sub_root = root.join(&rel_dir);
            if sub_root.is_dir() {
                let mut stack = vec![(sub_root, segs.iter().map(|s| (*s).to_string()).collect::<Vec<_>>())];
                while let Some((dir, cur_segs)) = stack.pop() {
                    let Ok(rd) = fs::read_dir(&dir) else { continue };
                    let mut entries: Vec<_> = rd.flatten().collect();
                    entries.sort_by_key(|e| e.file_name());
                    for entry in entries {
                        let path = entry.path();
                        let Ok(ft) = entry.file_type() else { continue };
                        let fname = entry.file_name();
                        let Some(fstr) = fname.to_str() else { continue };
                        if ft.is_dir() {
                            let mut next = cur_segs.clone();
                            next.push(fstr.to_string());
                            stack.push((path, next));
                        } else if ft.is_file() && let Some(stem) = fstr.strip_suffix(".olean") {
                            let mut next = cur_segs.clone();
                            next.push(stem.to_string());
                            let mod_name = next.join(".");
                            if seen.insert(mod_name.clone()) {
                                out.push(mod_name);
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

pub(super) fn adjust_olean_level(olean: &Path, suffix: &str) -> PathBuf {
    let mut os = olean.as_os_str().to_os_string();
    os.push(suffix);
    PathBuf::from(os)
}

fn has_any_core_olean(sp: &[PathBuf]) -> bool {
    fn dir_has_olean(dir: &Path) -> bool {
        let Ok(rd) = fs::read_dir(dir) else { return false };
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                if dir_has_olean(&p) {
                    return true;
                }
            } else if p.extension().is_some_and(|e| e == "olean") {
                return true;
            }
        }
        false
    }
    for root in sp {
        for core in CORE_ROOTS {
            if root.join(format!("{core}.olean")).is_file() {
                return true;
            }
            let sub = root.join(core);
            if sub.is_dir() && dir_has_olean(&sub) {
                return true;
            }
        }
    }
    false
}

pub(super) fn parse_name_json(names: &mut crate::name::Names, v: &serde_json::Value) -> Option<Name> {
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
            (E::ByteArray(i1), KNode::ByteArray(b2)) => {
                if st.ex.byte_arrays[i1 as usize].as_ref() != b2.as_slice() {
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
        let Kind::Induct { nparams, nindices, all, ctors: file_ctors, is_rec, flags, nnested } = &ind.kind else {
            continue;
        };
        let Some(kdecl) = lookup_visible_decl(st, input, to, ind.name).cloned() else {
            return Err(format!("No such inductive {dname}"));
        };
        let KKind::Inductive {
            params, indices, ctors: kctors, recursive, nested, all: kall,
            is_impredicative, is_k, has_projections, has_eta, has_large_elim, ..
        } = &kdecl.kind
        else {
            return Err(format!("Invalid inductive {dname}"));
        };
        let kflags = crate::env::InductFlags {
            is_impredicative: *is_impredicative,
            is_k: *is_k,
            has_projections: *has_projections,
            has_eta: *has_eta,
            has_large_elim: *has_large_elim,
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
            && kflags == *flags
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
    let one = st.lv.succ(crate::level::LevelStore::ZERO);
    let max_1_u = st.lv.max(one, lu);
    let prop = st.sort(crate::level::LevelStore::ZERO);
    let sort_u = st.sort(lu);
    let sort_max_1_u = st.sort(max_1_u);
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

    // Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort (max 1 u)
    let quot_ty = {
        let inner = st.pi(r_n, BI::Default, r_ty, sort_max_1_u);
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
/// `String`, `ByteArray`, and `UInt8.ofNat`, `Eq` before `Quot`), call `input.flush()`, and verify all inductive metadata,
/// constructors, recursors, and (when `verify_quots` is set) quotient constants bidirectionally.
/// Also checks any extra duplicate theorem proofs in `extra_thm_proofs` inside a rolled-back checkpoint.
fn replay_consts(
    st: &mut Store,
    input: &mut Input,
    to: &mut ToKernel,
    consts: &[Const],
    verify_quots: bool,
) -> Result<(), String> {
    let by_name: FxHashMap<Name, &Const> = consts.iter().map(|c| (c.name, c)).collect();
    let mut remaining: BTreeSet<Name> = BTreeSet::new();
    let mut pending: FxHashSet<Name> = FxHashSet::default();
    let mut postponed_inducts: Vec<&Const> = Vec::new();
    let mut postponed_ctors: Vec<&Const> = Vec::new();
    let mut postponed_recs: Vec<&Const> = Vec::new();
    let mut postponed_quots: Vec<&Const> = Vec::new();
    let mut quot_declared = false;

    for c in consts {
        let is_partial = matches!(c.kind, Kind::Def { partial: true, .. });
        if !c.unsafe_ && !is_partial {
            remaining.insert(c.name);
        }
    }

    let literal_support: [Name; 16] = STRING_LITERAL_SUPPORT_NAMES.map(|s| st.names.of(s));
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
            Kind::Thm { value, .. } => {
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
                            quot_declared,
                            eq_name,
                        )?;
                    }
                    for cc in cs {
                        for d in const_used_names(st, cc) {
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
                                quot_declared,
                                eq_name,
                            )?;
                        }
                    }
                }
                let sigs: Vec<Signature> = block_types.iter().map(|t| make_sig(st, input, to, t)).collect();
                let mut types = Vec::with_capacity(block_types.len());
                for ((t, cs), signature) in block_types.iter().zip(ctor_lists).zip(sigs) {
                    let Kind::Induct { nindices, flags, .. } = &t.kind else { unreachable!() };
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
                    types.push(Inductive {
                        signature,
                        indices: *nindices,
                        constructors,
                        unsafe_: t.unsafe_,
                        is_impredicative: flags.is_impredicative,
                        is_k: flags.is_k,
                        has_projections: flags.has_projections,
                        has_eta: flags.has_eta,
                        has_large_elim: flags.has_large_elim,
                    });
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

<<<<<<< HEAD
    // Literal checking requires the canonical Nat/ByteArray/String support constants before declarations
=======
    // Literal checking requires the canonical Nat/String support constants before declarations
>>>>>>> origin/main
    // containing literals in the same module (e.g. `Init.Prelude`), so replay them first if present.
    for prelude_n in literal_support {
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
            &mut quot_declared,
            eq_name,
        )?;
    }

    // Flush ALL queued checking jobs before any post-comparison or acceptance.
    input.flush().map_err(|e| e.to_string())?;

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

    let release_core_dir = if !has_any_core_olean(&sp) {
        crate::cli::try_toolchain_set().ok().filter(|d| d.join("modules.txt").is_file())
    } else {
        None
    };

    let auto_set = PathBuf::from(".lake/leap/set");
    let explicit_set = opts.set_dir.clone();
    let set_dir = explicit_set.or_else(|| auto_set.join("modules.txt").is_file().then_some(auto_set));

    let list_set_modules = |dir: &Path| -> Vec<String> {
        let Ok(text) = fs::read_to_string(dir.join("modules.txt")) else { return Vec::new() };
        text.lines()
            .filter_map(|l| l.trim().rsplit_once(' ').map(|(m, _)| m.to_string()))
            .collect()
    };

    let set_modules = set_dir.as_deref().map(list_set_modules).unwrap_or_default();
    let release_core_modules = release_core_dir.as_deref().map(list_set_modules).unwrap_or_default();

    let mut target_modules: Vec<String> = Vec::new();
    let mut target_seen: FxHashSet<String> = FxHashSet::default();
    let mut use_oleap_set = opts.set_dir.is_some();

    for target in &targets {
        let mut found = false;
        if opts.set_dir.is_some() {
            for m in &set_modules {
                if (!opts.fresh && module_is_prefix_of(target, m)) || target == m {
                    if target_seen.insert(m.clone()) {
                        target_modules.push(m.clone());
                    }
                    found = true;
                }
            }
        }
        if !found {
            for m in find_oleans_for_target(&sp, target, !opts.fresh) {
                if target_seen.insert(m.clone()) {
                    target_modules.push(m);
                }
                found = true;
            }
        }
        if !found && !set_modules.is_empty() {
            for m in &set_modules {
                if (!opts.fresh && module_is_prefix_of(target, m)) || target == m {
                    if target_seen.insert(m.clone()) {
                        target_modules.push(m.clone());
                    }
                    found = true;
                    use_oleap_set = true;
                }
            }
        }
        if !found && is_core_module(target) {
            for mn in &release_core_modules {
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
        let req = super::leanchecker_stream::DecodeRequest {
            fresh: true,
            skip_import_thm_proofs: false,
            targets: vec![m.clone()],
            oleap_set_dir: if use_oleap_set { set_dir } else { None },
            lean_path: sp,
            release_core_dir,
            report_target_err: false,
            decode_threads: None,
            sandbox_ro_paths: None,
        };
        let used_core = super::leanchecker_stream::run_isolated_check(&req, opts.verbose, opts.silent)?;
        if used_core {
            eprintln!("leanchecker: checked leap's own core modules from scratch (no Lean core .olean found on LEAN_PATH)");
        }
        return Ok(0);
    }

    if target_modules.is_empty() {
        return Err("no target modules found".into());
    }

    let req = super::leanchecker_stream::DecodeRequest {
        fresh: false,
        skip_import_thm_proofs: true,
        targets: target_modules,
        oleap_set_dir: if use_oleap_set { set_dir } else { None },
        lean_path: sp,
        release_core_dir,
        report_target_err: true,
        decode_threads: None,
        sandbox_ro_paths: None,
    };
    let used_core = super::leanchecker_stream::run_isolated_check(&req, opts.verbose, opts.silent)?;
    if used_core {
        eprintln!("leanchecker: loaded leap's own core modules (no Lean core .olean found on LEAN_PATH; imported theorem proofs trusted in default mode)");
    }
    Ok(0)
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
            let opt_bool = |k: &str| -> Result<bool, String> {
                match m.get(k) {
                    Some(v) => v.as_bool().ok_or_else(|| "inductInfo invalid".to_string()),
                    None => Ok(false),
                }
            };
            let flags = crate::env::InductFlags {
                is_impredicative: opt_bool("isImpredicative")?,
                is_k: opt_bool("isK")?,
                has_projections: opt_bool("hasProjections")?,
                has_eta: opt_bool("hasEta")?,
                has_large_elim: opt_bool("hasLargeElim")?,
            };
            self.add_const(Const {
                name,
                lparams,
                ty,
                kind: Kind::Induct { nparams, nindices, all, ctors: ctors_n, is_rec, flags, nnested },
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
    if let Err(e) = replay_consts(&mut st, &mut input, &mut to, &replay_list, false) {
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

/// Exact Lean 4 `Name.cmp` on `crate::name::Names`.
fn cmp_st_name(names: &crate::name::Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    if a.is_anon() {
        return Ordering::Less;
    }
    if b.is_anon() {
        return Ordering::Greater;
    }
    match (names.part(a), names.part(b)) {
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Num(i1), Part::Num(i2)) => match cmp_st_name(names, names.prefix(a), names.prefix(b)) {
            Ordering::Equal => i1.cmp(&i2),
            ord => ord,
        },
        (Part::Str(s1), Part::Str(s2)) => match cmp_st_name(names, names.prefix(a), names.prefix(b)) {
            Ordering::Equal => names.sym_str(s1).cmp(names.sym_str(s2)),
            ord => ord,
        },
    }
}

/// Collect all axioms referenced by any other constant in an exported environment, sorted by Lean `Name.cmp`,
/// each paired with the least referring constant by Lean `Name.cmp` (`Lake/Check/Axioms.lean:62-75`).
fn export_used_axioms(st: &Store, consts: &FxHashMap<Name, Const>) -> Vec<(Name, Name)> {
    let mut best_ref: FxHashMap<Name, Name> = FxHashMap::default();
    let mut stack: Vec<Expr> = Vec::new();
    let mut seen: FxHashSet<Expr> = FxHashSet::default();
    for (&cname, c) in consts {
        stack.clear();
        seen.clear();
        stack.push(c.ty);
        match &c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => stack.push(*value),
            Kind::Thm { value, .. } => {
                stack.push(value.expect_ready());
            }
            Kind::Rec { rules, .. } => {
                for r in rules {
                    stack.push(r.rhs);
                }
            }
            _ => {}
        }
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            match st.get(e) {
                E::Const(ref_n, _) => {
                    if ref_n != cname && matches!(consts.get(&ref_n).map(|x| &x.kind), Some(Kind::Axiom)) {
                        best_ref
                            .entry(ref_n)
                            .and_modify(|cur| {
                                if cmp_st_name(&st.names, cname, *cur) == std::cmp::Ordering::Less {
                                    *cur = cname;
                                }
                            })
                            .or_insert(cname);
                    }
                }
                E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                E::Let(_, t, v, b, _) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                E::MData(_, inner) | E::Proj(_, _, inner) => stack.push(inner),
                _ => {}
            }
        }
    }
    let mut pairs: Vec<(Name, Name)> = best_ref.into_iter().collect();
    pairs.sort_by(|(a, _), (b, _)| cmp_st_name(&st.names, *a, *b));
    pairs
}

fn find_dotted_st_name(names: &crate::name::Names, dotted: &str) -> Option<Name> {
    let mut cur = Name::ANON;
    for seg in dotted.split('.') {
        cur = names.find_str(cur, seg)?;
    }
    Some(cur)
}

/// Outcome of `check_export_for_lake_check` (`leap check --from-export`).
pub(super) struct ExportAxiomCheckResult {
    pub(super) used_axioms: Vec<(String, String)>,
    pub(super) illegal_axioms: Vec<(String, String)>,
    pub(super) kernel_error: Option<String>,
}

/// Parse an NDJSON export file, compute `usedAxioms` first, and if all axioms are permitted replay it
/// through Leap's kernel (`leap_kernel::parse::Input`) with full quotient post-check.
pub(super) fn check_export_for_lake_check(
    path: &Path,
    allowed_axioms: &[&str],
) -> Result<ExportAxiomCheckResult, String> {
    let file = File::open(path).map_err(|e| format!("{}: {e}", path.display()))?;
    check_export_reader_for_lake_check(BufReader::new(file), allowed_axioms)
}

fn check_export_reader_for_lake_check<R: BufRead>(
    reader: R,
    allowed_axioms: &[&str],
) -> Result<ExportAxiomCheckResult, String> {
    let mut st = Store::empty();
    let orig_consts = parse_export_reader(&mut st, reader)?;

    let allowed_names: FxHashSet<Name> = allowed_axioms
        .iter()
        .filter_map(|s| find_dotted_st_name(&st.names, s))
        .collect();
    let used_pairs = export_used_axioms(&st, &orig_consts);
    let mut used_axioms = Vec::with_capacity(used_pairs.len());
    let mut illegal_axioms = Vec::new();
    for (ax, rf) in used_pairs {
        let ax_s = st.names.display(ax);
        let rf_s = st.names.display(rf);
        if !allowed_names.contains(&ax) {
            illegal_axioms.push((ax_s.clone(), rf_s.clone()));
        }
        used_axioms.push((ax_s, rf_s));
    }
    if !illegal_axioms.is_empty() {
        return Ok(ExportAxiomCheckResult { used_axioms, illegal_axioms, kernel_error: None });
    }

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
    if let Err(e) = replay_consts(&mut st, &mut input, &mut to, &replay_list, false) {
        return Ok(ExportAxiomCheckResult {
            used_axioms,
            illegal_axioms,
            kernel_error: Some(format!("Lean default kernel rejects the solution: {e}")),
        });
    }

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
                return Ok(ExportAxiomCheckResult {
                    used_axioms,
                    illegal_axioms,
                    kernel_error: Some(format!(
                        "Quotient post-check rejects the solution: Could not find quotient constant in final kernel env: {dname}"
                    )),
                });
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
                return Ok(ExportAxiomCheckResult {
                    used_axioms,
                    illegal_axioms,
                    kernel_error: Some(format!(
                        "Quotient post-check rejects the solution: Quotient constant mismatch on: {dname}"
                    )),
                });
            }
        }
    }
    Ok(ExportAxiomCheckResult { used_axioms, illegal_axioms, kernel_error: None })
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
        replay_consts(&mut st, &mut input, &mut to, &list, true).expect("good proof");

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
        assert!(replay_consts(&mut st2, &mut input2, &mut to2, &list2, true).is_err());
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
                    flags: crate::env::InductFlags::default(),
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
                    flags: crate::env::InductFlags::default(),
                    nnested: 0,
                },
                unsafe_: false,
            },
        ];
        let mut inp = Input::new(NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        let err = replay_consts(&mut st3, &mut inp, &mut to, &consts, true).unwrap_err();
        assert!(err.contains("not listed in its own `all`"), "unexpected error: {err}");
    }

    #[test]
    fn check_export_rejects_single_component_spoofed_standard_axiom() {
        let standard = &["propext", "Classical.choice", "Quot.sound"];
        for spoof in ["Quot.sound", "Classical.choice"] {
            let export = format!(
                concat!(
                    "{{\"meta\":{{\"format\":{{\"version\":\"3.1.1\"}}}}}}\n",
                    "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{spoof}\"}}}}\n",
                    "{{\"in\":2,\"str\":{{\"pre\":0,\"str\":\"p\"}}}}\n",
                    "{{\"in\":3,\"str\":{{\"pre\":0,\"str\":\"bad\"}}}}\n",
                    "{{\"ie\":0,\"sort\":0}}\n",
                    "{{\"ie\":1,\"bvar\":0}}\n",
                    "{{\"ie\":2,\"forallE\":{{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}}}\n",
                    "{{\"ie\":3,\"const\":{{\"name\":1,\"us\":[]}}}}\n",
                    "{{\"axiom\":{{\"name\":1,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}}}\n",
                    "{{\"thm\":{{\"name\":3,\"levelParams\":[],\"type\":2,\"value\":3,\"all\":[3]}}}}\n",
                ),
                spoof = spoof,
            );
            let res = check_export_reader_for_lake_check(export.as_bytes(), standard).unwrap();
            assert_eq!(
                res.illegal_axioms,
                vec![(spoof.to_string(), "bad".to_string())],
                "single-component `{spoof}` must be rejected as an illegal axiom",
            );
        }

        // Properly structured multi-component name is permitted when listed in `allowed_axioms`,
        // while a single-component name with the same display string is rejected.
        let structured_ok = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.1\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Foo\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"bar\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"p\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"thm\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"forallE\":{\"name\":3,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
            "{\"ie\":3,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":2,\"isUnsafe\":false}}\n",
            "{\"thm\":{\"name\":4,\"levelParams\":[],\"type\":2,\"value\":3,\"all\":[4]}}\n",
        );
        let res_ok = check_export_reader_for_lake_check(structured_ok.as_bytes(), &["Foo.bar"]).unwrap();
        assert!(res_ok.illegal_axioms.is_empty(), "structured Foo.bar should be allowed: {:?}", res_ok.illegal_axioms);
        assert!(res_ok.kernel_error.is_none(), "unexpected kernel error: {:?}", res_ok.kernel_error);
    }

    #[test]
    fn canonical_quotient_declarations_match_kernel() {
        let mut st = Store::empty();
        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        let mut to = ToKernel::new();
        let u = st.names.of("u");
        let lu = st.lv.param(u);
        let sort_u = st.sort(lu);
        let prop = st.prop();
        let b0 = st.bvar(0);
        let b1 = st.bvar(1);
        let eq_n = st.names.of("Eq");
        let eq_refl_n = st.names.of("Eq.refl");
        let eq_p2 = st.pi(Name::ANON, BI::Default, b1, prop);
        let eq_p1 = st.pi(Name::ANON, BI::Default, b0, eq_p2);
        let eq_ty = st.pi(Name::ANON, BI::Implicit, sort_u, eq_p1);
        let eq_c = st.cnst(eq_n, &[lu]);
        let eq_a1 = st.app(eq_c, b1);
        let eq_a2 = st.app(eq_a1, b0);
        let eq_app = st.app(eq_a2, b0);
        let eq_refl_p1 = st.pi(Name::ANON, BI::Default, b0, eq_app);
        let eq_refl_ty = st.pi(Name::ANON, BI::Implicit, sort_u, eq_refl_p1);
        let eq_ind = Declaration::Inductive(InductiveBlock {
            params: 2,
            types: vec![Inductive {
                signature: Signature {
                    name: to.name(&st, &mut input, eq_n),
                    params: vec![to.name(&st, &mut input, u)],
                    ty: to.expr(&st, &mut input, eq_ty),
                },
                indices: 1,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: to.name(&st, &mut input, eq_refl_n),
                        params: vec![to.name(&st, &mut input, u)],
                        ty: to.expr(&st, &mut input, eq_refl_ty),
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
<<<<<<< HEAD
                is_impredicative: true,
                is_k: true,
                has_projections: false,
                has_eta: false,
                has_large_elim: false,
=======
>>>>>>> origin/main
            }],
        });
        input.declare(eq_ind).unwrap();
        declare_canonical_quotient(&mut st, &mut input, &mut to).expect("declare_canonical_quotient must match kernel");
    }
}
