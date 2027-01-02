#![forbid(unsafe_code)]
//! Isolated decoder child and fast streaming checker for `bin/leanchecker` / `leap check`.
//!
//! Architecture:
//! - The clean parent process runs the modeled typed `leap_kernel::parse::Input` API, closed-world checks,
//!   duplicate-theorem checks, post-flush inductive/constructor/recursor/quotient comparisons, and exit status.
//!   Only the child decodes declarations from `.olean` or `.oleap` files for replay.
//! - A fresh child executable (`--leanchecker-decode-child`) discovers the transitive import graph in parallel,
//!   decodes `.oleap` (`Section::Module` + `Section::Constants` only, never `Section::Kernel`) and `.olean`
//!   files in parallel across worker threads, deduplicates names and universe levels globally across the stream,
//!   and writes validated binary module frames over a stdout pipe to the parent.
//! - Acceptance requires a complete stream with valid indices and proof coverage, and a successful child exit.
//!   A restart with exact module views discards the flat attempt and checks a new stream.

use super::const_section::{ConstSection, RawConstKind};
use super::olean_safe::{ObjRef, OleanBufPool, SafeOlean, Val};
use super::plan::Import as PlanImport;
use crate::artifact::{Artifact, Hash, Section as ArtifactSection};
use crate::env::{Hints, InductFlags};
use crate::expr::{E, ProjIndex};
use leap_kernel::declaration::{
    Constructor, Declaration, Inductive, InductiveBlock, QuotientKind, Safety, Signature,
};
use leap_kernel::env::{Hints as KHints, Kind as KKind};
use leap_kernel::parse::Input;
use leap_kernel::parse::artifact::{Import as KImport, Module as KModule, Provenance};
use leap_kernel::term::{self as kt, Node as KNode, Univ as KUniv};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::collections::{BTreeMap, VecDeque};
use std::fs;
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::time::{Duration, Instant};

use super::leanchecker::{STOCK_TOOLCHAIN, kernel_threads, println_unless_silent};

// ---------------------------------------------------------------------------
// IPC request & binary wire format constants
// ---------------------------------------------------------------------------

#[derive(Clone, serde::Serialize, serde::Deserialize)]
pub(super) struct DecodeRequest {
    pub(super) fresh: bool,
    pub(super) skip_import_thm_proofs: bool,
    pub(super) targets: Vec<String>,
    pub(super) oleap_set_dir: Option<PathBuf>,
    pub(super) lean_path: Vec<PathBuf>,
    pub(super) release_core_dir: Option<PathBuf>,
    pub(super) report_target_err: bool,
    #[serde(default)]
    pub(super) decode_threads: Option<usize>,
    /// Optional read-only Landlock allowlist for confining the decoder child itself with
    /// strict seccomp (no network, no `AF_UNIX` sockets), narrowed `/proc`, and zero writable
    /// paths before opening any file.
    #[serde(default)]
    pub(super) sandbox_ro_paths: Option<Vec<PathBuf>>,
}

const TAG_HEADER: u8 = 0x01;
const TAG_DEF_NAME_STR: u8 = 0x02;
const TAG_DEF_NAME_NUM: u8 = 0x03;
const TAG_DEF_LEVEL: u8 = 0x04;
const TAG_PARTIAL: u8 = 0x05;
const TAG_MODULE: u8 = 0x10;
const TAG_ERROR: u8 = 0xFE;
const TAG_EOF: u8 = 0xFF;

// One batch must accommodate large import closures, but each hash costs the parent cache lookups.
const MAX_PARTIAL_HASHES: usize = 32 * 1024;
const MAX_WIRE_BYTES: usize = 64 * 1024 * 1024;
const MAX_WIRE_COUNT: usize = 32 * 1024 * 1024;

fn current_vm_hwm_kib() -> u64 {
    let Ok(status) = fs::read_to_string("/proc/self/status") else { return 0 };
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            return rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
        }
    }
    0
}

// ---------------------------------------------------------------------------
// Per-module compact decoded representation (used inside child workers)
// ---------------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq, Hash)]
enum ModName {
    Anon,
    Str(u32, Box<str>),
    Num(u32, u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ModLevel {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

#[derive(Clone)]
enum ModExpr {
    BVar(u32),
    Sort(u32),
    Const(u32, u32, u32), // (name_id, u32_pool start, len)
    App(u32, u32),
    /// Domain, body, binder name and binder information (0 through 3 in Lean order).
    Lam(u32, u32, u32, u8),
    Pi(u32, u32, u32, u8),
    /// Type, value, body, binder name and whether the value is non-dependent.
    Let(u32, u32, u32, u32, bool),
    Nat(u64),
    BigNat(Box<BigUint>),
    Str(Box<str>),
    ByteArray(Box<[u8]>),
    Proj(u32, u32, u32), // (struct name_id, field idx, inner expr_id)
}

struct ModArena {
    names: Vec<ModName>,
    name_intern: FxHashMap<ModName, u32>,
    levels: Vec<ModLevel>,
    exprs: Vec<ModExpr>,
    u32_pool: Vec<u32>,
}

impl ModArena {
    fn new() -> Self {
        let mut name_intern = FxHashMap::default();
        name_intern.insert(ModName::Anon, 0);
        Self {
            names: vec![ModName::Anon],
            name_intern,
            levels: vec![ModLevel::Zero],
            exprs: Vec::new(),
            u32_pool: Vec::new(),
        }
    }

    fn with_raw_tables(names: Vec<ModName>, levels: Vec<ModLevel>, expr_cap: usize) -> Self {
        Self {
            names,
            name_intern: FxHashMap::default(),
            levels,
            exprs: Vec::with_capacity(expr_cap),
            u32_pool: Vec::new(),
        }
    }

    fn intern_name(&mut self, n: ModName) -> u32 {
        if let Some(&id) = self.name_intern.get(&n) {
            return id;
        }
        let id = self.names.len() as u32;
        self.names.push(n.clone());
        self.name_intern.insert(n, id);
        id
    }

    fn push_level(&mut self, l: ModLevel) -> u32 {
        if matches!(l, ModLevel::Zero) {
            return 0;
        }
        let id = self.levels.len() as u32;
        self.levels.push(l);
        id
    }

    fn push_expr(&mut self, e: ModExpr) -> u32 {
        let id = self.exprs.len() as u32;
        self.exprs.push(e);
        id
    }

    fn push_u32_slice(&mut self, xs: &[u32]) -> (u32, u32) {
        let start = self.u32_pool.len() as u32;
        self.u32_pool.extend_from_slice(xs);
        (start, xs.len() as u32)
    }

    fn display_name(&self, mut id: u32) -> String {
        let mut parts: Vec<String> = Vec::new();
        let mut guard = 0usize;
        while id != 0 && guard < 1024 {
            guard += 1;
            match self.names.get(id as usize) {
                Some(ModName::Str(pre, s)) => {
                    parts.push(s.to_string());
                    id = *pre;
                }
                Some(ModName::Num(pre, n)) => {
                    parts.push(n.to_string());
                    id = *pre;
                }
                _ => break,
            }
        }
        parts.reverse();
        if parts.is_empty() { "[anonymous]".into() } else { parts.join(".") }
    }
}

struct ModRecRule {
    ctor: u32,
    nfields: u32,
    rhs: u32,
}

enum ModKind {
    Axiom,
    Def { value: u32, hints: Hints, all: Vec<u32>, partial: bool },
    Thm { value: u32, all: Vec<u32> },
    ThmOmitted { all: Vec<u32> },
    Opaque { value: u32, all: Vec<u32> },
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, flags: InductFlags, nnested: u32 },
    Ctor { induct: u32, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<u32>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<ModRecRule>, k: bool },
}

struct ModConst {
    name: u32,
    lparams: Vec<u32>,
    ty: u32,
    kind: ModKind,
    unsafe_: bool,
    used_consts: Vec<u32>,
}

struct DecodedMod {
    consts: Vec<ModConst>,
    arena: ModArena,
    unexposed_defs: Vec<u32>,
}

/// Decoded module received by the parent over the pipe: all name/level IDs are stream-global (`kt::Name`/`kt::Level`).
struct PipeMod {
    exprs: Vec<ModExpr>,
    u32_pool: Vec<u32>,
    consts: Vec<ModConst>,
    unexposed_defs: Vec<u32>,
}

struct PipeHeaderMod {
    name: String,
    is_module: bool,
    is_target: bool,
    imports: Vec<(u32, u8)>, // (imp_mod_idx, flags: bit0=import_all, bit1=is_exported, bit2=is_meta)
}

struct PipeHeader {
    used_release_core: bool,
    mods: Vec<PipeHeaderMod>,
}

// ---------------------------------------------------------------------------
// Child-side source resolution (`.oleap` workspace set, `.olean`, release core)
// ---------------------------------------------------------------------------

#[derive(Clone)]
enum ChildModSource {
    Oleap { path: PathBuf, hash: Hash },
    Olean(PathBuf),
}

struct ChildResolver {
    oleap_set: FxHashMap<String, (PathBuf, Hash)>,
    lean_path: Vec<PathBuf>,
    release_core: FxHashMap<String, (PathBuf, Hash)>,
    used_release_core: bool,
}

/// Open `path` non-blocking and verify it is a regular file so an attacker-planted FIFO or device
/// node inside `.lake` fails immediately instead of blocking the decoder child.
fn ensure_regular_file(path: &Path) -> Result<fs::File, String> {
    use std::os::unix::fs::OpenOptionsExt;
    let f = fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NONBLOCK)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let meta = f.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: not a regular file", path.display()));
    }
    Ok(f)
}

fn open_regular_artifact(module: &str, path: &Path, hash: &Hash) -> Result<Artifact, String> {
    let file = ensure_regular_file(path).map_err(|e| format!("{module}: {e}"))?;
    Artifact::map_file(path, file, hash).map_err(|e| format!("{module}: {e}"))
}

fn load_set_index(set_dir: &Path) -> Result<FxHashMap<String, (PathBuf, Hash)>, String> {
    let mod_file = set_dir.join("modules.txt");
    let mut f = ensure_regular_file(&mod_file)?;
    let mut text = String::new();
    f.read_to_string(&mut text).map_err(|e| format!("{}: {e}", mod_file.display()))?;
    let arts_dir = set_dir.join("artifacts");
    let mut map = FxHashMap::default();
    for (lineno, line) in text.lines().enumerate() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let Some((module, hex)) = line.rsplit_once(' ') else {
            return Err(format!("{}:{}: malformed modules.txt line", mod_file.display(), lineno + 1));
        };
        let hash = crate::artifact::of_hex(hex)
            .map_err(|_| format!("{}:{}: invalid artifact hash", mod_file.display(), lineno + 1))?;
        let path = arts_dir.join(format!("{hex}.oleap"));
        map.insert(module.to_string(), (path, hash));
    }
    Ok(map)
}

fn is_core_module_name(name: &str) -> bool {
    matches!(name.split('.').next(), Some("Init" | "Std" | "Lean" | "Lake"))
}

fn find_olean_on_path(name: &str, sp: &[PathBuf]) -> Option<PathBuf> {
    let mut rel = PathBuf::new();
    for seg in name.split('.') {
        rel.push(seg);
    }
    rel.set_extension("olean");
    for dir in sp {
        let cand = dir.join(&rel);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

impl ChildResolver {
    fn new(req: &DecodeRequest) -> Result<Self, String> {
        let oleap_set = match &req.oleap_set_dir {
            Some(dir) => load_set_index(dir)?,
            None => FxHashMap::default(),
        };
        let has_stock_core = find_olean_on_path("Init.Prelude", &req.lean_path).is_some()
            || find_olean_on_path("Init", &req.lean_path).is_some();
        let release_core = if oleap_set.is_empty() && !has_stock_core {
            match &req.release_core_dir {
                Some(dir) if dir.join("modules.txt").is_file() => load_set_index(dir)?,
                _ => FxHashMap::default(),
            }
        } else {
            FxHashMap::default()
        };
        Ok(Self { oleap_set, lean_path: req.lean_path.clone(), release_core, used_release_core: false })
    }

    fn resolve(&mut self, name: &str) -> Result<ChildModSource, String> {
        if let Some((path, hash)) = self.oleap_set.get(name) {
            return Ok(ChildModSource::Oleap { path: path.clone(), hash: *hash });
        }
        if let Some(p) = find_olean_on_path(name, &self.lean_path) {
            return Ok(ChildModSource::Olean(p));
        }
        if is_core_module_name(name)
            && let Some((path, hash)) = self.release_core.get(name)
        {
            self.used_release_core = true;
            return Ok(ChildModSource::Oleap { path: path.clone(), hash: *hash });
        }
        Err(format!("unknown module '{name}'"))
    }
}

// ---------------------------------------------------------------------------
// Child-side `.olean` & `.oleap` metadata + declaration decoding
// ---------------------------------------------------------------------------

#[derive(serde::Deserialize)]
struct FastModImport {
    module: String,
    #[serde(default)]
    all: bool,
    #[serde(default)]
    exported: bool,
}

#[derive(serde::Deserialize, Default)]
struct FastModVis {
    #[serde(default)]
    module: bool,
}

#[derive(serde::Deserialize)]
struct FastModHeader {
    #[serde(default)]
    imports: Vec<FastModImport>,
    #[serde(default)]
    visibility: FastModVis,
}

#[derive(serde::Deserialize)]
#[serde(untagged)]
enum JsonNameSeg {
    Str(String),
    Num(u64),
}

#[derive(serde::Deserialize)]
#[serde(untagged)]
enum JsonName {
    Dotted(String),
    Parts(Vec<JsonNameSeg>),
}

impl JsonName {
    fn into_key(self) -> Vec<(bool, u64, String)> {
        match self {
            JsonName::Dotted(s) => s.split('.').map(|seg| (false, 0, seg.to_string())).collect(),
            JsonName::Parts(parts) => parts
                .into_iter()
                .map(|p| match p {
                    JsonNameSeg::Str(s) => (false, 0, s),
                    JsonNameSeg::Num(n) => (true, n, String::new()),
                })
                .collect(),
        }
    }
}

#[derive(serde::Deserialize, Default)]
struct FastModVisFull {
    #[serde(default)]
    module: bool,
    #[serde(default)]
    axioms: Vec<JsonName>,
    #[serde(default)]
    absent: Vec<JsonName>,
}

#[derive(serde::Deserialize)]
struct FastModVisWrap {
    #[serde(default)]
    visibility: FastModVisFull,
}

fn collect_oleap_unexposed_defs(
    module: &str,
    art: &Artifact,
    consts: &[ModConst],
    arena: &ModArena,
) -> Result<Vec<u32>, String> {
    let mut by_key: FxHashMap<Vec<(bool, u64, String)>, u32> = FxHashMap::default();
    for c in consts {
        if matches!(c.kind, ModKind::Def { partial: false, .. }) && !c.unsafe_ {
            let mut key = Vec::new();
            let mut cur = c.name;
            while cur != 0 {
                match &arena.names[cur as usize] {
                    ModName::Str(pre, s) => {
                        key.push((false, 0, s.to_string()));
                        cur = *pre;
                    }
                    ModName::Num(pre, k) => {
                        key.push((true, *k, String::new()));
                        cur = *pre;
                    }
                    ModName::Anon => break,
                }
            }
            key.reverse();
            by_key.insert(key, c.name);
        }
    }
    if by_key.is_empty() {
        return Ok(Vec::new());
    }
    let mod_bytes = art.section_lazy(ArtifactSection::Module).map_err(|e| format!("{module}: {e}"))?;
    let md: FastModVisWrap =
        serde_json::from_slice(mod_bytes).map_err(|e| format!("{module}: decode ModuleData: {e}"))?;
    if !md.visibility.module {
        return Ok(Vec::new());
    }
    let mut unexposed_defs = Vec::new();
    let mut seen_unexp = FxHashSet::default();
    for v in md.visibility.axioms.into_iter().chain(md.visibility.absent.into_iter()) {
        let k = v.into_key();
        if let Some(&nid) = by_key.get(&k)
            && seen_unexp.insert(nid)
        {
            unexposed_defs.push(nid);
        }
    }
    Ok(unexposed_defs)
}

fn read_module_meta(
    module: &str,
    source: &mut ChildModSource,
    partials: Option<&Mutex<Vec<Hash>>>,
    all_parts: bool,
    scan_index: bool,
    olean_pool: &mut OleanBufPool,
) -> Result<(bool, Vec<PlanImport>, Option<Vec<ImportedConstEntry>>), String> {
    match source {
        ChildModSource::Olean(olean) => {
            let olean_img = SafeOlean::open_with_pool(olean, all_parts || scan_index, &STOCK_TOOLCHAIN, olean_pool)?;
            let n = olean_img.num_parts();
            let (mut is_module, imp0) =
                olean_img.module_header(0).map_err(|e| format!("{module} part 0: {e}"))?;
            let mut imports = olean_img.decode_imports(imp0).map_err(|e| format!("{module} part 0: {e}"))?;
            if n > 1 && all_parts {
                let mut seen: FxHashSet<(String, bool, bool, bool)> =
                    imports.iter().map(|i| (i.module.clone(), i.import_all, i.is_exported, i.is_meta)).collect();
                for i in 1..n {
                    let (im, imps) =
                        olean_img.module_header(i).map_err(|e| format!("{module} part {i}: {e}"))?;
                    if i == n - 1 {
                        is_module = im;
                    }
                    for imp in olean_img.decode_imports(imps).map_err(|e| format!("{module} part {i}: {e}"))? {
                        if seen.insert((imp.module.clone(), imp.import_all, imp.is_exported, imp.is_meta)) {
                            imports.push(imp);
                        }
                    }
                }
            }
            let index = if scan_index {
                Some(scan_olean_index_from_safe(module, &olean_img, n - 1)?)
            } else {
                None
            };
            Ok((is_module, imports, index))
        }
        ChildModSource::Oleap { path, hash } => {
            let mut art = open_regular_artifact(module, path, hash)?;
            if let Some(partials) = partials && art.is_partial() {
                // The sandbox cannot relink the set. Discover and decode from the user's
                // store, where a completed artifact replaces the prefix by rename.
                *path = crate::artifact::path(&crate::artifact::user_cache().join("artifacts"), hash);
                art = open_regular_artifact(module, path, hash)?;
                if art.is_partial() {
                    partials.lock().unwrap().push(*hash);
                }
            }
            let mod_bytes = art.section_lazy(ArtifactSection::Module).map_err(|e| format!("{module}: {e}"))?;
            let md: FastModHeader =
                serde_json::from_slice(mod_bytes).map_err(|e| format!("{module}: decode ModuleData: {e}"))?;
            let is_module = md.visibility.module;
            let imports = md
                .imports
                .into_iter()
                .map(|i| PlanImport {
                    module: i.module,
                    import_all: i.all,
                    is_exported: i.exported,
                    is_meta: false,
                })
                .collect();
            let index = if scan_index {
                Some(scan_oleap_index_from_art(module, &art)?)
            } else {
                None
            };
            Ok((is_module, imports, index))
        }
    }
}

/// Direct zero-`Store` decoding of an `.oleap` artifact's `Section::Module` + `Section::Constants` into `DecodedMod`.
/// Never reads `Section::Kernel`. When `skip_thm_proofs` is true, stops at `non_proof_node_count()` and never touches
/// theorem proof pages (works even on partial `.oleap` artifacts).
fn decode_oleap_mod_direct(
    module: &str,
    path: &Path,
    hash: &Hash,
    skip_thm_proofs: bool,
) -> Result<DecodedMod, String> {
    let mut art = open_regular_artifact(module, path, hash)?;
    if !skip_thm_proofs && art.is_partial() {
        art = super::partial::whole_artifact(art).map_err(|e| format!("{module}: complete partial artifact: {e}"))?;
    }

    let sec = ConstSection::of_artifact(&art).map_err(|e| format!("{module}: {e}"))?;
    let num_names = sec.name_count();
    let num_levels = sec.level_count();
    if num_names == 0 || num_levels == 0 {
        return Err(format!("{module}: empty constants name/level table"));
    }

    let mut names = Vec::with_capacity(num_names);
    names.push(ModName::Anon);
    for id in 1..num_names {
        let (pre, is_num, val) = sec.raw_name(id as u32)?;
        if (pre as usize) >= id {
            return Err(format!("{module}: non-topological name parent {pre} >= {id}"));
        }
        if is_num {
            names.push(ModName::Num(pre, val));
        } else {
            let s = sec.raw_sym(val as u32)?;
            names.push(ModName::Str(pre, s.into()));
        }
    }

    let mut levels = Vec::with_capacity(num_levels);
    levels.push(ModLevel::Zero);
    for id in 1..num_levels {
        let (tag, a, b) = sec.raw_level(id as u32)?;
        let lv = match tag {
            1 => {
                if (a as usize) >= id {
                    return Err(format!("{module}: non-topological level Succ({a}) >= {id}"));
                }
                ModLevel::Succ(a)
            }
            2 => {
                if (a as usize) >= id || (b as usize) >= id {
                    return Err(format!("{module}: non-topological level Max({a},{b}) >= {id}"));
                }
                ModLevel::Max(a, b)
            }
            3 => {
                if (a as usize) >= id || (b as usize) >= id {
                    return Err(format!("{module}: non-topological level IMax({a},{b}) >= {id}"));
                }
                ModLevel::IMax(a, b)
            }
            4 => {
                if (a as usize) >= num_names {
                    return Err(format!("{module}: level param name {a} out of range {num_names}"));
                }
                ModLevel::Param(a)
            }
            t => return Err(format!("{module}: unknown local level tag {t}")),
        };
        levels.push(lv);
    }

    let node_limit = if skip_thm_proofs { sec.non_proof_node_count() } else { sec.total_node_count() };
    let mut arena = ModArena::with_raw_tables(names, levels, node_limit);
    let mut expr_map: Vec<u32> = vec![u32::MAX; node_limit];
    let mut lv_buf: SmallVec<[u32; 8]> = SmallVec::new();

    for i in 0..node_limit {
        let e = sec.raw_expr_node(i as u32)?;
        let mapped = match e {
            E::BVar(k) => arena.push_expr(ModExpr::BVar(k)),
            E::Sort(l) => {
                if (l.0 as usize) >= num_levels {
                    return Err(format!("{module}: Sort level {} out of range", l.0));
                }
                arena.push_expr(ModExpr::Sort(l.0))
            }
            E::Const(n, us) => {
                if (n.0 as usize) >= num_names {
                    return Err(format!("{module}: Const name {} out of range", n.0));
                }
                sec.raw_level_list_ids(us.0, &mut lv_buf)?;
                for &lid in &lv_buf {
                    if (lid as usize) >= num_levels {
                        return Err(format!("{module}: Const level {lid} out of range"));
                    }
                }
                let (s, len) = if lv_buf.is_empty() { (0, 0) } else { arena.push_u32_slice(&lv_buf) };
                arena.push_expr(ModExpr::Const(n.0, s, len))
            }
            E::App(f, a) => {
                let fi = *expr_map.get(f.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: App child {} out of range at node {i}", f.0)
                })?;
                let ai = *expr_map.get(a.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: App child {} out of range at node {i}", a.0)
                })?;
                arena.push_expr(ModExpr::App(fi, ai))
            }
            E::Lam(n, bi, t, b) => {
                if (n.0 as usize) >= num_names {
                    return Err(format!("{module}: Lam binder name {} out of range", n.0));
                }
                let ti = *expr_map.get(t.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Lam domain {} out of range at node {i}", t.0)
                })?;
                let bi_e = *expr_map.get(b.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Lam body {} out of range at node {i}", b.0)
                })?;
                arena.push_expr(ModExpr::Lam(ti, bi_e, n.0, bi.code()))
            }
            E::Pi(n, bi, t, b) => {
                if (n.0 as usize) >= num_names {
                    return Err(format!("{module}: Pi binder name {} out of range", n.0));
                }
                let ti = *expr_map.get(t.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Pi domain {} out of range at node {i}", t.0)
                })?;
                let bi_e = *expr_map.get(b.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Pi body {} out of range at node {i}", b.0)
                })?;
                arena.push_expr(ModExpr::Pi(ti, bi_e, n.0, bi.code()))
            }
            E::Let(n, t, v, b, nd) => {
                if (n.0 as usize) >= num_names {
                    return Err(format!("{module}: Let binder name {} out of range", n.0));
                }
                let ti = *expr_map.get(t.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Let type {} out of range at node {i}", t.0)
                })?;
                let vi = *expr_map.get(v.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Let value {} out of range at node {i}", v.0)
                })?;
                let bi_e = *expr_map.get(b.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Let body {} out of range at node {i}", b.0)
                })?;
                arena.push_expr(ModExpr::Let(ti, vi, bi_e, n.0, nd))
            }
            E::Nat(k) => arena.push_expr(ModExpr::Nat(k)),
            E::BigNat(bi) => arena.push_expr(ModExpr::BigNat(Box::new(sec.raw_bignat(bi)?))),
            E::Str(si) => arena.push_expr(ModExpr::Str(sec.raw_str_lit(si)?.into())),
            E::ByteArray(bi) => arena.push_expr(ModExpr::ByteArray(sec.raw_byte_array_lit(bi)?.into())),
            E::MData(_, inner) => {
                *expr_map.get(inner.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: MData child {} out of range at node {i}", inner.0)
                })?
            }
            E::Proj(s, idx, inner) => {
                if (s.0 as usize) >= num_names {
                    return Err(format!("{module}: Proj struct name {} out of range", s.0));
                }
                let ii = *expr_map.get(inner.0 as usize).filter(|&&v| v != u32::MAX).ok_or_else(|| {
                    format!("{module}: Proj inner {} out of range at node {i}", inner.0)
                })?;
                let field_idx = match idx {
                    ProjIndex::Small(k) => k,
                    ProjIndex::Big(bi) => {
                        let big = sec.raw_bignat(bi)?;
                        u32::try_from(&big).map_err(|_| format!("{module}: proj index exceeds u32"))?
                    }
                };
                arena.push_expr(ModExpr::Proj(s.0, field_idx, ii))
            }
            E::FVar(_) | E::MVar(_) => {
                return Err(format!("{module}: unexpected free/meta variable in constants section"));
            }
        };
        expr_map[i] = mapped;
    }

    let map_expr = |raw_id: u32, what: &str| -> Result<u32, String> {
        expr_map
            .get(raw_id as usize)
            .copied()
            .filter(|&v| v != u32::MAX)
            .ok_or_else(|| format!("{module}: {what} expr {raw_id} out of range {node_limit}"))
    };
    let check_name = |raw_id: u32, what: &str| -> Result<u32, String> {
        if (raw_id as usize) >= num_names {
            return Err(format!("{module}: {what} name {raw_id} out of range {num_names}"));
        }
        Ok(raw_id)
    };
    let check_names = |ids: Vec<u32>, what: &str| -> Result<Vec<u32>, String> {
        for &id in &ids {
            if (id as usize) >= num_names {
                return Err(format!("{module}: {what} name {id} out of range {num_names}"));
            }
        }
        Ok(ids)
    };

    let mut consts = Vec::with_capacity(sec.const_count());
    for ci in 0..sec.const_count() {
        let rec = sec.raw_const_record(ci)?;
        let name = check_name(rec.name, "const")?;
        let lparams = check_names(rec.lparams, "lparam")?;
        let ty = map_expr(rec.ty, "const type")?;
        let kind = match rec.kind {
            RawConstKind::Axiom => ModKind::Axiom,
            RawConstKind::Def { value, hints, mut all, partial } => {
                if all.is_empty() {
                    all.push(name);
                }
                ModKind::Def { value: map_expr(value, "def value")?, hints, all: check_names(all, "def all")?, partial }
            }
            RawConstKind::Thm { value, mut all } => {
                if all.is_empty() {
                    all.push(name);
                }
                let all = check_names(all, "thm all")?;
                if skip_thm_proofs {
                    ModKind::ThmOmitted { all }
                } else {
                    ModKind::Thm { value: map_expr(value, "thm value")?, all }
                }
            }
            RawConstKind::Opaque { value, mut all } => {
                if all.is_empty() {
                    all.push(name);
                }
                ModKind::Opaque { value: map_expr(value, "opaque value")?, all: check_names(all, "opaque all")? }
            }
            RawConstKind::Quot(q) => {
                if q > 3 {
                    return Err(format!("{module}: invalid quotient kind {q}"));
                }
                ModKind::Quot(q)
            }
            RawConstKind::Induct { nparams, nindices, nnested, all, ctors, is_rec, flags } => ModKind::Induct {
                nparams,
                nindices,
                all: check_names(all, "induct all")?,
                ctors: check_names(ctors, "induct ctors")?,
                is_rec,
                flags,
                nnested,
            },
            RawConstKind::Ctor { induct, cidx, nparams, nfields } => ModKind::Ctor {
                induct: check_name(induct, "ctor induct")?,
                cidx,
                nparams,
                nfields,
            },
            RawConstKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let mut mrules = Vec::with_capacity(rules.len());
                for (ctor, nfields, rhs) in rules {
                    mrules.push(ModRecRule {
                        ctor: check_name(ctor, "rec rule ctor")?,
                        nfields,
                        rhs: map_expr(rhs, "rec rule rhs")?,
                    });
                }
                ModKind::Rec {
                    all: check_names(all, "rec all")?,
                    nparams,
                    nindices,
                    nmotives,
                    nminors,
                    rules: mrules,
                    k,
                }
            }
        };
        if rec.unsafe_ && matches!(kind, ModKind::Thm { .. } | ModKind::ThmOmitted { .. } | ModKind::Quot(_)) {
            return Err(format!("{module}: unsafe flag set on theorem or quotient record"));
        }
        consts.push(ModConst { name, lparams, ty, kind, unsafe_: rec.unsafe_, used_consts: Vec::new() });
    }

    let unexposed_defs = collect_oleap_unexposed_defs(module, &art, &consts, &arena)?;

    Ok(DecodedMod { consts, arena, unexposed_defs })
}

struct ModOleanDecoder<'a, 'b, 'o> {
    img: &'b SafeOlean<'o>,
    arena: &'a mut ModArena,
    name_memo: FxHashMap<u64, u32>,
    level_memo: FxHashMap<u64, u32>,
    expr_memo: FxHashMap<u64, u32>,
    skip_thm_proofs: bool,
}

impl<'a, 'b, 'o> ModOleanDecoder<'a, 'b, 'o> {
    fn new(img: &'b SafeOlean<'o>, arena: &'a mut ModArena, skip_thm_proofs: bool) -> Self {
        Self {
            img,
            arena,
            name_memo: FxHashMap::default(),
            level_memo: FxHashMap::default(),
            expr_memo: FxHashMap::default(),
            skip_thm_proofs,
        }
    }

    fn name(&mut self, val: Val) -> Result<u32, String> {
        let o = match val {
            Val::Scalar(0) => return Ok(0),
            Val::Scalar(s) => return Err(format!("invalid Lean.Name scalar {s}")),
            Val::Heap(o) => o,
        };
        if let Some(&cached) = self.name_memo.get(&o.addr) {
            return Ok(cached);
        }
        let res = match o.tag {
            1 => {
                self.img.check_ctor(o, 1, 2, 32, "Lean.Name.str")?;
                let pre = self.name(self.img.field(o, 0)?)?;
                let s = self.img.string_str(self.img.field(o, 1)?)?;
                self.arena.intern_name(ModName::Str(pre, s.into()))
            }
            2 => {
                self.img.check_ctor(o, 2, 2, 32, "Lean.Name.num")?;
                let pre = self.name(self.img.field(o, 0)?)?;
                let v = self.img.nat_u64(self.img.field(o, 1)?)?;
                self.arena.intern_name(ModName::Num(pre, v))
            }
            t => return Err(format!("unexpected Lean.Name tag {t} in .olean")),
        };
        self.name_memo.insert(o.addr, res);
        Ok(res)
    }

    fn name_list(&mut self, val: Val) -> Result<Vec<u32>, String> {
        let mut out = Vec::new();
        self.img.for_each_list(val, |elem| {
            out.push(self.name(elem)?);
            Ok(())
        })?;
        Ok(out)
    }

    fn level(&mut self, val: Val) -> Result<u32, String> {
        let o = match val {
            Val::Scalar(0) => return Ok(0),
            Val::Scalar(s) => return Err(format!("invalid Lean.Level scalar {s}")),
            Val::Heap(o) => o,
        };
        if let Some(&cached) = self.level_memo.get(&o.addr) {
            return Ok(cached);
        }
        let res = match o.tag {
            0 => 0,
            1 => {
                self.img.check_ctor(o, 1, 1, 24, "Lean.Level.succ")?;
                let u = self.level(self.img.field(o, 0)?)?;
                self.arena.push_level(ModLevel::Succ(u))
            }
            2 => {
                self.img.check_ctor(o, 2, 2, 32, "Lean.Level.max")?;
                let u = self.level(self.img.field(o, 0)?)?;
                let v = self.level(self.img.field(o, 1)?)?;
                self.arena.push_level(ModLevel::Max(u, v))
            }
            3 => {
                self.img.check_ctor(o, 3, 2, 32, "Lean.Level.imax")?;
                let u = self.level(self.img.field(o, 0)?)?;
                let v = self.level(self.img.field(o, 1)?)?;
                self.arena.push_level(ModLevel::IMax(u, v))
            }
            4 => {
                self.img.check_ctor(o, 4, 1, 24, "Lean.Level.param")?;
                let n = self.name(self.img.field(o, 0)?)?;
                self.arena.push_level(ModLevel::Param(n))
            }
            5 => return Err("unexpected level metavariable in .olean".into()),
            t => return Err(format!("unexpected level tag {t} in .olean")),
        };
        self.level_memo.insert(o.addr, res);
        Ok(res)
    }

    fn expr(&mut self, root_val: Val) -> Result<u32, String> {
        let Val::Heap(root) = root_val else {
            return Err("unexpected scalar object as Expr in .olean".into());
        };
        if let Some(&id) = self.expr_memo.get(&root.addr) {
            return Ok(id);
        }
        let mut stack: Vec<(ObjRef, bool)> = vec![(root, false)];
        let mut lv_buf: SmallVec<[u32; 8]> = SmallVec::new();
        while let Some((o, expanded)) = stack.pop() {
            if self.expr_memo.contains_key(&o.addr) {
                continue;
            }
            let t = o.tag;
            if !expanded {
                match t {
                    5 => {
                        self.img.check_ctor(o, 5, 2, 32, "Lean.Expr.app")?;
                        let f = self.img.field_heap(o, 0, "Expr.app.fn")?;
                        let a = self.img.field_heap(o, 1, "Expr.app.arg")?;
                        stack.push((o, true));
                        stack.push((a, false));
                        stack.push((f, false));
                        continue;
                    }
                    6 | 7 => {
                        self.img.check_ctor(o, t, 3, 41, "Lean.Expr.binder")?;
                        let ty = self.img.field_heap(o, 1, "Expr.binder.ty")?;
                        let b = self.img.field_heap(o, 2, "Expr.binder.body")?;
                        stack.push((o, true));
                        stack.push((b, false));
                        stack.push((ty, false));
                        continue;
                    }
                    8 => {
                        self.img.check_ctor(o, 8, 4, 49, "Lean.Expr.letE")?;
                        let ty = self.img.field_heap(o, 1, "Expr.letE.ty")?;
                        let v = self.img.field_heap(o, 2, "Expr.letE.val")?;
                        let b = self.img.field_heap(o, 3, "Expr.letE.body")?;
                        stack.push((o, true));
                        stack.push((b, false));
                        stack.push((v, false));
                        stack.push((ty, false));
                        continue;
                    }
                    10 => {
                        self.img.check_ctor(o, 10, 2, 32, "Lean.Expr.mdata")?;
                        let inner = self.img.field_heap(o, 1, "Expr.mdata.expr")?;
                        stack.push((o, true));
                        stack.push((inner, false));
                        continue;
                    }
                    11 => {
                        self.img.check_ctor(o, 11, 3, 40, "Lean.Expr.proj")?;
                        let inner = self.img.field_heap(o, 2, "Expr.proj.struct")?;
                        stack.push((o, true));
                        stack.push((inner, false));
                        continue;
                    }
                    _ => {}
                }
            }
            let built = match t {
                0 => {
                    self.img.check_ctor(o, 0, 1, 24, "Lean.Expr.bvar")?;
                    let i = self.img.nat_u32(self.img.field(o, 0)?, "bvar index")?;
                    self.arena.push_expr(ModExpr::BVar(i))
                }
                1 => return Err("unexpected free variable in .olean constant".into()),
                2 => return Err("unexpected metavariable in .olean constant".into()),
                3 => {
                    self.img.check_ctor(o, 3, 1, 24, "Lean.Expr.sort")?;
                    let l = self.level(self.img.field(o, 0)?)?;
                    self.arena.push_expr(ModExpr::Sort(l))
                }
                4 => {
                    self.img.check_ctor(o, 4, 2, 32, "Lean.Expr.const")?;
                    let n = self.name(self.img.field(o, 0)?)?;
                    let l = self.img.field(o, 1)?;
                    if matches!(l, Val::Scalar(0)) {
                        self.arena.push_expr(ModExpr::Const(n, 0, 0))
                    } else {
                        lv_buf.clear();
                        self.img.for_each_list(l, |elem| {
                            lv_buf.push(self.level(elem)?);
                            Ok(())
                        })?;
                        let (start, len) = self.arena.push_u32_slice(&lv_buf);
                        self.arena.push_expr(ModExpr::Const(n, start, len))
                    }
                }
                5 => {
                    let f_obj = self.img.field_heap(o, 0, "Expr.app.fn")?;
                    let a_obj = self.img.field_heap(o, 1, "Expr.app.arg")?;
                    let f = self.expr_memo[&f_obj.addr];
                    let a = self.expr_memo[&a_obj.addr];
                    self.arena.push_expr(ModExpr::App(f, a))
                }
                6 => {
                    let n = self.name(self.img.field(o, 0)?)?;
                    let ty_obj = self.img.field_heap(o, 1, "Expr.lam.ty")?;
                    let b_obj = self.img.field_heap(o, 2, "Expr.lam.body")?;
                    let ty = self.expr_memo[&ty_obj.addr];
                    let b = self.expr_memo[&b_obj.addr];
                    let bi = self.img.scalar_u8(o, 8);
                    if bi > 3 {
                        return Err(format!("invalid Expr.lam binderInfo {bi} in .olean"));
                    }
                    self.arena.push_expr(ModExpr::Lam(ty, b, n, bi))
                }
                7 => {
                    let n = self.name(self.img.field(o, 0)?)?;
                    let ty_obj = self.img.field_heap(o, 1, "Expr.forallE.ty")?;
                    let b_obj = self.img.field_heap(o, 2, "Expr.forallE.body")?;
                    let ty = self.expr_memo[&ty_obj.addr];
                    let b = self.expr_memo[&b_obj.addr];
                    let bi = self.img.scalar_u8(o, 8);
                    if bi > 3 {
                        return Err(format!("invalid Expr.forallE binderInfo {bi} in .olean"));
                    }
                    self.arena.push_expr(ModExpr::Pi(ty, b, n, bi))
                }
                8 => {
                    let n = self.name(self.img.field(o, 0)?)?;
                    let ty_obj = self.img.field_heap(o, 1, "Expr.letE.ty")?;
                    let v_obj = self.img.field_heap(o, 2, "Expr.letE.val")?;
                    let b_obj = self.img.field_heap(o, 3, "Expr.letE.body")?;
                    let ty = self.expr_memo[&ty_obj.addr];
                    let v = self.expr_memo[&v_obj.addr];
                    let b = self.expr_memo[&b_obj.addr];
                    let nondep = self.img.scalar_u8(o, 8) != 0;
                    self.arena.push_expr(ModExpr::Let(ty, v, b, n, nondep))
                }
                9 => {
                    self.img.check_ctor(o, 9, 1, 24, "Lean.Expr.lit")?;
                    let lit = self.img.field_heap(o, 0, "Expr.lit.val")?;
                    if lit.tag == 0 {
                        self.img.check_ctor(lit, 0, 1, 16, "Lean.Literal.natVal")?;
                        match self.img.field(lit, 0)? {
                            Val::Scalar(s) => self.arena.push_expr(ModExpr::Nat(s)),
                            Val::Heap(big_nat) => {
                                let big = self.img.big_nat_biguint(big_nat)?;
                                self.arena.push_expr(ModExpr::BigNat(Box::new(big)))
                            }
                        }
                    } else if lit.tag == 1 {
                        self.img.check_ctor(lit, 1, 1, 16, "Lean.Literal.strVal")?;
                        let s = self.img.string_str(self.img.field(lit, 0)?)?;
                        self.arena.push_expr(ModExpr::Str(s.into()))
                    } else if lit.tag == 2 {
                        self.img.check_ctor(lit, 2, 1, 16, "Lean.Literal.byteArrayVal")?;
                        let bs = self.img.byte_array_bytes(self.img.field(lit, 0)?)?;
                        self.arena.push_expr(ModExpr::ByteArray(bs.into()))
                    } else {
                        return Err(format!("unexpected Literal tag {} in .olean", lit.tag));
                    }
                }
                10 => {
                    let inner = self.img.field_heap(o, 1, "Expr.mdata.expr")?;
                    self.expr_memo[&inner.addr]
                }
                11 => {
                    let s = self.name(self.img.field(o, 0)?)?;
                    let i = self.img.nat_u32(self.img.field(o, 1)?, "proj index")?;
                    let y_obj = self.img.field_heap(o, 2, "Expr.proj.struct")?;
                    let y = self.expr_memo[&y_obj.addr];
                    self.arena.push_expr(ModExpr::Proj(s, i, y))
                }
                other => return Err(format!("unexpected Expr tag {other} in .olean")),
            };
            self.expr_memo.insert(o.addr, built);
        }
        Ok(self.expr_memo[&root.addr])
    }

    fn constant_name_only(&mut self, info_val: Val) -> Result<u32, String> {
        let Val::Heap(info) = info_val else {
            return Err("expected ConstantInfo, got scalar".into());
        };
        if info.tag > 7 || info.objs != 1 || info.cs_sz < 16 {
            return Err(format!("invalid ConstantInfo tag={} objs={} size={}", info.tag, info.objs, info.cs_sz));
        }
        let inner = self.img.field_heap(info, 0, "ConstantInfo.val")?;
        let cv = self.img.expect_ctor(self.img.field(inner, 0)?, 0, 3, 32, "Lean.ConstantVal")?;
        self.name(self.img.field(cv, 0)?)
    }

    fn constant(&mut self, info_val: Val) -> Result<ModConst, String> {
        let Val::Heap(info) = info_val else {
            return Err("expected ConstantInfo, got scalar".into());
        };
        if info.tag > 7 || info.objs != 1 || info.cs_sz < 16 {
            return Err(format!("invalid ConstantInfo tag={} objs={} size={}", info.tag, info.objs, info.cs_sz));
        }
        let v = self.img.field_heap(info, 0, "ConstantInfo.val")?;
        let cv = self.img.expect_ctor(self.img.field(v, 0)?, 0, 3, 32, "Lean.ConstantVal")?;
        let name = self.name(self.img.field(cv, 0)?)?;
        let lparams = self.name_list(self.img.field(cv, 1)?)?;
        let ty = self.expr(self.img.field(cv, 2)?)?;
        let (kind, unsafe_) = match info.tag {
            0 => {
                self.img.check_ctor(v, 0, 1, 17, "Lean.AxiomVal")?;
                (ModKind::Axiom, self.img.scalar_u8(v, 0) != 0)
            }
            1 => {
                self.img.check_ctor(v, 0, 4, 41, "Lean.DefinitionVal")?;
                let hints = match self.img.field(v, 2)? {
                    Val::Scalar(0) => Hints::Opaque,
                    Val::Scalar(1) => Hints::Abbrev,
                    Val::Heap(h) => {
                        self.img.check_ctor(h, 2, 0, 12, "Lean.ReducibilityHints.regular")?;
                        Hints::Regular(self.img.scalar_u32(h, 0))
                    }
                    Val::Scalar(s) => return Err(format!("invalid ReducibilityHints scalar {s}")),
                };
                let safety = self.img.scalar_u8(v, 0);
                if safety > 2 {
                    return Err(format!("{}: invalid definition safety {safety}", self.arena.display_name(name)));
                }
                let mut all = self.name_list(self.img.field(v, 3)?)?;
                if all.is_empty() {
                    all.push(name);
                }
                let val_expr = self.expr(self.img.field(v, 1)?)?;
                (ModKind::Def { value: val_expr, hints, all, partial: safety == 2 }, safety == 0)
            }
            2 => {
                self.img.check_ctor(v, 0, 3, 32, "Lean.TheoremVal")?;
                let mut all = self.name_list(self.img.field(v, 2)?)?;
                if all.is_empty() {
                    all.push(name);
                }
                if self.skip_thm_proofs {
                    (ModKind::ThmOmitted { all }, false)
                } else {
                    (ModKind::Thm { value: self.expr(self.img.field(v, 1)?)?, all }, false)
                }
            }
            3 => {
                self.img.check_ctor(v, 0, 3, 33, "Lean.OpaqueVal")?;
                let mut all = self.name_list(self.img.field(v, 2)?)?;
                if all.is_empty() {
                    all.push(name);
                }
                let is_unsafe = self.img.scalar_u8(v, 0) != 0;
                (ModKind::Opaque { value: self.expr(self.img.field(v, 1)?)?, all }, is_unsafe)
            }
            4 => {
                self.img.check_ctor(v, 0, 1, 17, "Lean.QuotVal")?;
                let q = self.img.scalar_u8(v, 0);
                if q > 3 {
                    return Err(format!("{}: invalid quotient kind {q}", self.arena.display_name(name)));
                }
                (ModKind::Quot(q), false)
            }
            5 => {
                self.img.check_ctor(v, 0, 6, 63, "Lean.InductiveVal")?;
                let nparams = self.img.nat_u32(self.img.field(v, 1)?, "numParams")?;
                let nindices = self.img.nat_u32(self.img.field(v, 2)?, "numIndices")?;
                let all = self.name_list(self.img.field(v, 3)?)?;
                let ctors = self.name_list(self.img.field(v, 4)?)?;
                let nnested = self.img.nat_u32(self.img.field(v, 5)?, "numNested")?;
                let is_rec = self.img.scalar_u8(v, 0) != 0;
                let is_unsafe = self.img.scalar_u8(v, 1) != 0;
                let flags = InductFlags {
                    is_impredicative: self.img.scalar_u8(v, 2) != 0,
                    is_k: self.img.scalar_u8(v, 3) != 0,
                    has_projections: self.img.scalar_u8(v, 4) != 0,
                    has_eta: self.img.scalar_u8(v, 5) != 0,
                    has_large_elim: self.img.scalar_u8(v, 6) != 0,
                };
                (ModKind::Induct { nparams, nindices, all, ctors, is_rec, flags, nnested }, is_unsafe)
            }
            6 => {
                self.img.check_ctor(v, 0, 5, 49, "Lean.ConstructorVal")?;
                let induct = self.name(self.img.field(v, 1)?)?;
                let cidx = self.img.nat_u32(self.img.field(v, 2)?, "cidx")?;
                let nparams = self.img.nat_u32(self.img.field(v, 3)?, "numParams")?;
                let nfields = self.img.nat_u32(self.img.field(v, 4)?, "numFields")?;
                let is_unsafe = self.img.scalar_u8(v, 0) != 0;
                (ModKind::Ctor { induct, cidx, nparams, nfields }, is_unsafe)
            }
            7 => {
                self.img.check_ctor(v, 0, 7, 66, "Lean.RecursorVal")?;
                let all = self.name_list(self.img.field(v, 1)?)?;
                let nparams = self.img.nat_u32(self.img.field(v, 2)?, "numParams")?;
                let nindices = self.img.nat_u32(self.img.field(v, 3)?, "numIndices")?;
                let nmotives = self.img.nat_u32(self.img.field(v, 4)?, "numMotives")?;
                let nminors = self.img.nat_u32(self.img.field(v, 5)?, "numMinors")?;
                let mut rules = Vec::new();
                let rules_val = self.img.field(v, 6)?;
                self.img.for_each_list(rules_val, |r_val| {
                    let r = self.img.expect_ctor(r_val, 0, 3, 32, "Lean.RecursorRule")?;
                    rules.push(ModRecRule {
                        ctor: self.name(self.img.field(r, 0)?)?,
                        nfields: self.img.nat_u32(self.img.field(r, 1)?, "nfields")?,
                        rhs: self.expr(self.img.field(r, 2)?)?,
                    });
                    Ok(())
                })?;
                let k = self.img.scalar_u8(v, 0) != 0;
                let is_unsafe = self.img.scalar_u8(v, 1) != 0;
                (ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }, is_unsafe)
            }
            _ => unreachable!(),
        };
        Ok(ModConst { name, lparams, ty, kind, unsafe_, used_consts: Vec::new() })
    }
}

fn mod_level_eq(arena: &ModArena, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (arena.levels[a as usize], arena.levels[b as usize]) {
        (ModLevel::Zero, ModLevel::Zero) => true,
        (ModLevel::Succ(x), ModLevel::Succ(y)) => mod_level_eq(arena, x, y),
        (ModLevel::Max(x1, y1), ModLevel::Max(x2, y2)) | (ModLevel::IMax(x1, y1), ModLevel::IMax(x2, y2)) => {
            mod_level_eq(arena, x1, x2) && mod_level_eq(arena, y1, y2)
        }
        (ModLevel::Param(n1), ModLevel::Param(n2)) => n1 == n2,
        _ => false,
    }
}

fn mod_expr_eq(arena: &ModArena, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let mut stack = vec![(a, b)];
    let mut seen: FxHashSet<(u32, u32)> = FxHashSet::default();
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        match (&arena.exprs[x as usize], &arena.exprs[y as usize]) {
            (ModExpr::BVar(i), ModExpr::BVar(j)) if i == j => {}
            (ModExpr::Sort(l1), ModExpr::Sort(l2)) if mod_level_eq(arena, *l1, *l2) => {}
            (ModExpr::Const(n1, s1, l1), ModExpr::Const(n2, s2, l2)) if n1 == n2 && l1 == l2 => {
                let u1 = &arena.u32_pool[*s1 as usize..(*s1 + *l1) as usize];
                let u2 = &arena.u32_pool[*s2 as usize..(*s2 + *l2) as usize];
                if !u1.iter().zip(u2).all(|(&x, &y)| mod_level_eq(arena, x, y)) {
                    return false;
                }
            }
            (ModExpr::App(f1, a1), ModExpr::App(f2, a2)) => {
                stack.push((*f1, *f2));
                stack.push((*a1, *a2));
            }
            (ModExpr::Lam(f1, a1, n1, bi1), ModExpr::Lam(f2, a2, n2, bi2))
            | (ModExpr::Pi(f1, a1, n1, bi1), ModExpr::Pi(f2, a2, n2, bi2))
                if n1 == n2 && bi1 == bi2 =>
            {
                stack.push((*f1, *f2));
                stack.push((*a1, *a2));
            }
            (ModExpr::Let(t1, v1, b1, n1, nd1), ModExpr::Let(t2, v2, b2, n2, nd2)) if n1 == n2 && nd1 == nd2 => {
                stack.push((*t1, *t2));
                stack.push((*v1, *v2));
                stack.push((*b1, *b2));
            }
            (ModExpr::Nat(n1), ModExpr::Nat(n2)) if n1 == n2 => {}
            (ModExpr::BigNat(n1), ModExpr::BigNat(n2)) if n1 == n2 => {}
            (ModExpr::Nat(n1), ModExpr::BigNat(n2)) if &BigUint::from(*n1) == n2.as_ref() => {}
            (ModExpr::BigNat(n1), ModExpr::Nat(n2)) if n1.as_ref() == &BigUint::from(*n2) => {}
            (ModExpr::Str(s1), ModExpr::Str(s2)) if s1 == s2 => {}
            (ModExpr::ByteArray(b1), ModExpr::ByteArray(b2)) if b1 == b2 => {}
            (ModExpr::Proj(s1, i1, e1), ModExpr::Proj(s2, i2, e2)) if s1 == s2 && i1 == i2 => {
                stack.push((*e1, *e2));
            }
            _ => return false,
        }
    }
    true
}

fn hints_eq(a: &Hints, b: &Hints) -> bool {
    match (a, b) {
        (Hints::Opaque, Hints::Opaque) | (Hints::Abbrev, Hints::Abbrev) => true,
        (Hints::Regular(x), Hints::Regular(y)) => x == y,
        _ => false,
    }
}

fn mod_const_struct_eq(arena: &ModArena, a: &ModConst, b: &ModConst) -> bool {
    if a.name != b.name || a.lparams != b.lparams || a.unsafe_ != b.unsafe_ || !mod_expr_eq(arena, a.ty, b.ty) {
        return false;
    }
    match (&a.kind, &b.kind) {
        (ModKind::Axiom, ModKind::Axiom) => true,
        (
            ModKind::Def { value: v1, hints: h1, all: a1, partial: p1 },
            ModKind::Def { value: v2, hints: h2, all: a2, partial: p2 },
        ) => p1 == p2 && hints_eq(h1, h2) && a1 == a2 && mod_expr_eq(arena, *v1, *v2),
        (ModKind::Thm { value: v1, all: a1 }, ModKind::Thm { value: v2, all: a2 }) => {
            a1 == a2 && mod_expr_eq(arena, *v1, *v2)
        }
        (ModKind::ThmOmitted { all: a1 }, ModKind::ThmOmitted { all: a2 }) => a1 == a2,
        (ModKind::Opaque { value: v1, all: a1 }, ModKind::Opaque { value: v2, all: a2 }) => {
            a1 == a2 && mod_expr_eq(arena, *v1, *v2)
        }
        (ModKind::Quot(q1), ModKind::Quot(q2)) => q1 == q2,
        (
            ModKind::Induct { nparams: p1, nindices: i1, all: a1, ctors: c1, is_rec: r1, flags: f1, nnested: n1 },
            ModKind::Induct { nparams: p2, nindices: i2, all: a2, ctors: c2, is_rec: r2, flags: f2, nnested: n2 },
        ) => p1 == p2 && i1 == i2 && a1 == a2 && c1 == c2 && r1 == r2 && f1 == f2 && n1 == n2,
        (
            ModKind::Ctor { induct: i1, cidx: c1, nparams: p1, nfields: f1 },
            ModKind::Ctor { induct: i2, cidx: c2, nparams: p2, nfields: f2 },
        ) => i1 == i2 && c1 == c2 && p1 == p2 && f1 == f2,
        (
            ModKind::Rec { all: a1, nparams: p1, nindices: i1, nmotives: m1, nminors: mi1, rules: r1, k: k1 },
            ModKind::Rec { all: a2, nparams: p2, nindices: i2, nmotives: m2, nminors: mi2, rules: r2, k: k2 },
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
                    .all(|(x, y)| x.ctor == y.ctor && x.nfields == y.nfields && mod_expr_eq(arena, x.rhs, y.rhs))
        }
        _ => false,
    }
}

fn verify_mod_part_constant(
    arena: &ModArena,
    module: &str,
    part_name: &str,
    shallow: &ModConst,
    priv_map: &FxHashMap<u32, &ModConst>,
) -> Result<(), String> {
    let dname = arena.display_name(shallow.name);
    let Some(&priv_c) = priv_map.get(&shallow.name) else {
        return Err(format!("{module}: {part_name} part declares '{dname}', absent from private part"));
    };
    if shallow.lparams != priv_c.lparams || !mod_expr_eq(arena, shallow.ty, priv_c.ty) {
        return Err(format!("{module}: {part_name} part disagrees with private part on signature of '{dname}'"));
    }
    if mod_const_struct_eq(arena, shallow, priv_c) {
        return Ok(());
    }
    if matches!(shallow.kind, ModKind::Axiom) {
        let expected_unsafe = match &priv_c.kind {
            ModKind::Thm { .. } | ModKind::ThmOmitted { .. } => Some(false),
            ModKind::Def { partial, .. } => Some(priv_c.unsafe_ || *partial),
            ModKind::Opaque { .. } => Some(priv_c.unsafe_),
            _ => None,
        };
        if expected_unsafe == Some(shallow.unsafe_) {
            return Ok(());
        }
    }
    Err(format!("{module}: {part_name} part disagrees with private part on declaration '{dname}'"))
}

fn decode_module_child(
    module: &str,
    source: &ChildModSource,
    skip_thm_proofs: bool,
    olean_pool: &mut OleanBufPool,
) -> Result<DecodedMod, String> {
    match source {
        ChildModSource::Oleap { path, hash } => decode_oleap_mod_direct(module, path, hash, skip_thm_proofs),
        ChildModSource::Olean(olean) => {
            let img = SafeOlean::open_with_pool(olean, true, &STOCK_TOOLCHAIN, olean_pool)?;
            let n = img.num_parts();
            let mut part_consts = Vec::with_capacity(n);
            let mut is_module = false;
            for i in 0..n {
                let (im, cs) = img.module_constants(i).map_err(|e| format!("{module} part {i}: {e}"))?;
                if i == n - 1 {
                    is_module = im;
                }
                part_consts.push(cs);
            }

            let mut arena = ModArena::new();
            let mut dec = ModOleanDecoder::new(&img, &mut arena, skip_thm_proofs);
            let last_cs = part_consts[n - 1];
            let last_len = img.array_len(last_cs)?;
            let mut private_consts = Vec::with_capacity(last_len);
            for i in 0..last_len {
                private_consts.push(dec.constant(img.array_get(last_cs, i)?)?);
            }

            let mut unexposed_defs = Vec::new();
            if n > 1 {
                let len0 = img.array_len(part_consts[0])?;
                let mut exported_consts = Vec::with_capacity(len0);
                for i in 0..len0 {
                    exported_consts.push(dec.constant(img.array_get(part_consts[0], i)?)?);
                }
                let server_consts = if n > 2 {
                    let len1 = img.array_len(part_consts[1])?;
                    let mut sc = Vec::with_capacity(len1);
                    for i in 0..len1 {
                        sc.push(dec.constant(img.array_get(part_consts[1], i)?)?);
                    }
                    Some(sc)
                } else {
                    None
                };
                drop(dec);

                let priv_map: FxHashMap<u32, &ModConst> = private_consts.iter().map(|c| (c.name, c)).collect();
                let mut exported_is_axiom: FxHashMap<u32, bool> = FxHashMap::default();
                for ec in &exported_consts {
                    verify_mod_part_constant(&arena, module, "exported", ec, &priv_map)?;
                    exported_is_axiom.insert(ec.name, matches!(ec.kind, ModKind::Axiom));
                }
                if let Some(sc) = &server_consts {
                    for c in sc {
                        verify_mod_part_constant(&arena, module, "server", c, &priv_map)?;
                    }
                }
                if is_module {
                    for pc in &private_consts {
                        if let ModKind::Def { partial: false, .. } = &pc.kind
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
            Ok(DecodedMod { consts: private_consts, arena, unexposed_defs })
        }
    }
}

struct ChildTopoNode {
    name: String,
    source: ChildModSource,
    is_module: bool,
    is_target: bool,
    imports: Vec<PlanImport>,
    pre_scanned_index: Option<Vec<ImportedConstEntry>>,
}

fn child_discover_topo(
    resolver: &mut ChildResolver,
    partials: Option<&Mutex<Vec<Hash>>>,
    targets: &[String],
    all_parts: bool,
    pre_scan_imports: bool,
    report_target_err: bool,
    n_threads: usize,
) -> Result<Vec<ChildTopoNode>, String> {
    let target_set: FxHashSet<&str> = targets.iter().map(String::as_str).collect();
    struct DiscState {
        queue: VecDeque<(String, ChildModSource, bool)>,
        seen: FxHashSet<String>,
        resolved: FxHashMap<String, ChildModSource>,
        metas: FxHashMap<String, (bool, Vec<PlanImport>, Option<Vec<ImportedConstEntry>>)>,
        in_flight: usize,
        err: Option<String>,
    }

    let mut init_state = DiscState {
        queue: VecDeque::new(),
        seen: FxHashSet::default(),
        resolved: FxHashMap::default(),
        metas: FxHashMap::default(),
        in_flight: 0,
        err: None,
    };
    for r in targets {
        if init_state.seen.insert(r.clone()) {
            let src = resolver.resolve(r).map_err(|e| {
                if report_target_err {
                    eprintln!("leanchecker found a problem in {r}");
                }
                e
            })?;
            init_state.queue.push_back((r.clone(), src, false));
        }
    }

    let n_threads = n_threads.max(1);
    let state = Mutex::new(init_state);
    let cv = Condvar::new();
    let resolver_mx = Mutex::new(resolver);

    std::thread::scope(|s| {
        for _ in 0..n_threads {
            let state = &state;
            let cv = &cv;
            let resolver_mx = &resolver_mx;
            let target_set = &target_set;
            s.spawn(move || {
                let mut olean_pool = OleanBufPool::default();
                loop {
                let task = {
                    let mut g = state.lock().unwrap();
                    loop {
                        if g.err.is_some() {
                            return;
                        }
                        if let Some(item) = g.queue.pop_front() {
                            g.in_flight += 1;
                            break item;
                        }
                        if g.in_flight == 0 {
                            cv.notify_all();
                            return;
                        }
                        g = cv.wait(g).unwrap();
                    }
                };
                let (name, mut src, scan) = task;
                let res = read_module_meta(&name, &mut src, partials, all_parts, scan, &mut olean_pool);
                match res {
                    Ok((is_module, imports, pre_idx)) => {
                        // Identify newly discovered imports under `state`, resolve their paths under `resolver_mx`.
                        let new_names: Vec<(String, bool)> = {
                            let mut g = state.lock().unwrap();
                            let mut v = Vec::new();
                            for imp in &imports {
                                if g.seen.insert(imp.module.clone()) {
                                    let is_t = target_set.contains(imp.module.as_str());
                                    v.push((imp.module.clone(), pre_scan_imports && !is_t));
                                }
                            }
                            g.resolved.insert(name.clone(), src);
                            g.metas.insert(name, (is_module, imports, pre_idx));
                            v
                        };
                        let mut resolved_batch = Vec::with_capacity(new_names.len());
                        let mut res_err = None;
                        if !new_names.is_empty() {
                            let mut r = resolver_mx.lock().unwrap();
                            for (n, sc) in new_names {
                                match r.resolve(&n) {
                                    Ok(s) => resolved_batch.push((n, s, sc)),
                                    Err(e) => {
                                        res_err = Some(e);
                                        break;
                                    }
                                }
                            }
                        }
                        let mut g = state.lock().unwrap();
                        if let Some(e) = res_err {
                            if g.err.is_none() {
                                g.err = Some(e);
                            }
                        } else {
                            for (n, s, sc) in resolved_batch {
                                g.queue.push_back((n, s, sc));
                            }
                        }
                        g.in_flight -= 1;
                        cv.notify_all();
                    }
                    Err(e) => {
                        let mut g = state.lock().unwrap();
                        if g.err.is_none() {
                            g.err = Some(e);
                        }
                        g.in_flight -= 1;
                        cv.notify_all();
                        return;
                    }
                }
            }
            });
        }
    });

    let DiscState { mut resolved, mut metas, err, .. } = state.into_inner().unwrap();
    if let Some(e) = err {
        if report_target_err && let Some(t) = targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(e);
    }

    // Kahn's wave-level topological sort: detects cycles and orders modules deterministically by DAG wave
    // (tie-broken by `(is_module, import_all_key, name)`).
    let mut all_names: Vec<String> = metas.keys().cloned().collect();
    all_names.sort_unstable();
    let n_all = all_names.len();
    let name_to_id: FxHashMap<&str, usize> =
        all_names.iter().enumerate().map(|(i, s)| (s.as_str(), i)).collect();
    let mut indeg: Vec<usize> = vec![0; n_all];
    let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n_all];
    let mut mod_ia_key: Vec<Vec<usize>> = vec![Vec::new(); n_all];
    for (u, name) in all_names.iter().enumerate() {
        let (_, imps, _) = &metas[name];
        let mut seen_imp: FxHashSet<usize> = FxHashSet::default();
        let mut ia = Vec::new();
        for imp in imps {
            if let Some(&v) = name_to_id.get(imp.module.as_str()) {
                if seen_imp.insert(v) {
                    rev_adj[v].push(u);
                    indeg[u] += 1;
                }
                if imp.import_all {
                    ia.push(v);
                }
            }
        }
        ia.sort_unstable();
        ia.dedup();
        mod_ia_key[u] = ia;
    }

    let mut cur_wave: Vec<usize> = (0..n_all).filter(|&u| indeg[u] == 0).collect();
    let mut ever_ia: Vec<bool> = vec![false; n_all];
    for ia in &mod_ia_key {
        for &v in ia {
            ever_ia[v] = true;
        }
    }
    let mut trans_ia_key: Vec<Vec<usize>> = vec![Vec::new(); n_all];
    let mut order_ids: Vec<usize> = Vec::with_capacity(n_all);
    while !cur_wave.is_empty() {
        for &u in &cur_wave {
            if !mod_ia_key[u].is_empty() {
                let mut t = mod_ia_key[u].clone();
                for &v in &mod_ia_key[u] {
                    t.extend_from_slice(&trans_ia_key[v]);
                }
                t.sort_unstable();
                t.dedup();
                trans_ia_key[u] = t;
            }
        }
        cur_wave.sort_unstable_by(|&a, &b| {
            let ma = metas[&all_names[a]].0;
            let mb = metas[&all_names[b]].0;
            ma.cmp(&mb)
                .then_with(|| trans_ia_key[a].cmp(&trans_ia_key[b]))
                .then_with(|| ever_ia[a].cmp(&ever_ia[b]))
                .then_with(|| a.cmp(&b))
        });
        let mut next_wave: Vec<usize> = Vec::new();
        for u in cur_wave {
            order_ids.push(u);
            for &dep in &rev_adj[u] {
                indeg[dep] -= 1;
                if indeg[dep] == 0 {
                    next_wave.push(dep);
                }
            }
        }
        cur_wave = next_wave;
    }
    if order_ids.len() != n_all {
        let cyc = (0..n_all).find(|&u| indeg[u] > 0).map(|u| all_names[u].as_str()).unwrap_or("unknown");
        if report_target_err && let Some(t) = targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(format!("cyclic module import involving {cyc}"));
    }

    Ok(order_ids
        .into_iter()
        .map(|u| {
            let name = all_names[u].clone();
            let source = resolved.remove(&name).expect("resolved source");
            let (is_module, imports, pre_scanned_index) = metas.remove(&name).expect("module meta");
            let is_target = target_set.contains(name.as_str());
            ChildTopoNode { name, source, is_module, is_target, imports, pre_scanned_index }
        })
        .collect())
}

// ---------------------------------------------------------------------------
// Wire encoding (child -> parent) with stream-global name & level deduplication
// ---------------------------------------------------------------------------

struct WireWriter<W: Write> {
    w: W,
    str_names: FxHashMap<(u32, Box<str>), u32>,
    num_names: FxHashMap<(u32, u64), u32>,
    next_name_gid: u32,
    levels: FxHashMap<ModLevel, u32>,
    next_level_gid: u32,
}

impl<W: Write> WireWriter<W> {
    fn new(w: W) -> Self {
        Self {
            w,
            str_names: FxHashMap::default(),
            num_names: FxHashMap::default(),
            next_name_gid: 1,
            levels: FxHashMap::default(),
            next_level_gid: 1,
        }
    }

    #[inline]
    fn u8(&mut self, v: u8) -> io::Result<()> {
        self.w.write_all(&[v])
    }
    #[inline]
    fn u32(&mut self, v: u32) -> io::Result<()> {
        self.w.write_all(&v.to_le_bytes())
    }
    #[inline]
    fn u64(&mut self, v: u64) -> io::Result<()> {
        self.w.write_all(&v.to_le_bytes())
    }
    #[inline]
    fn bytes(&mut self, b: &[u8]) -> io::Result<()> {
        self.u32(u32::try_from(b.len()).map_err(|_| io::Error::other("wire bytes > u32"))?)?;
        self.w.write_all(b)
    }
    #[inline]
    fn str(&mut self, s: &str) -> io::Result<()> {
        self.bytes(s.as_bytes())
    }

    fn write_header(&mut self, used_release_core: bool, topo: &[ChildTopoNode]) -> io::Result<()> {
        let idx_map: FxHashMap<&str, u32> = topo.iter().enumerate().map(|(i, n)| (n.name.as_str(), i as u32)).collect();
        self.u8(TAG_HEADER)?;
        self.u8(u8::from(used_release_core))?;
        self.u32(topo.len() as u32)?;
        for node in topo {
            self.str(&node.name)?;
            self.u8(u8::from(node.is_module))?;
            self.u8(u8::from(node.is_target))?;
            self.u32(node.imports.len() as u32)?;
            for imp in &node.imports {
                let j = idx_map[imp.module.as_str()];
                let flags = u8::from(imp.import_all) | (u8::from(imp.is_exported) << 1) | (u8::from(imp.is_meta) << 2);
                self.u32(j)?;
                self.u8(flags)?;
            }
        }
        Ok(())
    }

    fn intern_global_name(&mut self, local_names: &[ModName], map: &mut [u32], id: u32) -> io::Result<u32> {
        if id == 0 {
            return Ok(0);
        }
        let cached = map[id as usize];
        if cached != u32::MAX {
            return Ok(cached);
        }
        // Build ancestor chain without recursion.
        let mut chain: SmallVec<[u32; 8]> = SmallVec::new();
        let mut cur = id;
        while cur != 0 && map[cur as usize] == u32::MAX {
            chain.push(cur);
            cur = match &local_names[cur as usize] {
                ModName::Anon => 0,
                ModName::Str(pre, _) | ModName::Num(pre, _) => *pre,
            };
        }
        for cid in chain.into_iter().rev() {
            let gid = match &local_names[cid as usize] {
                ModName::Anon => 0,
                ModName::Str(pre, s) => {
                    let pre_gid = if *pre == 0 { 0 } else { map[*pre as usize] };
                    if let Some(&g) = self.str_names.get(&(pre_gid, s.clone())) {
                        g
                    } else {
                        let g = self.next_name_gid;
                        self.next_name_gid += 1;
                        self.str_names.insert((pre_gid, s.clone()), g);
                        self.u8(TAG_DEF_NAME_STR)?;
                        self.u32(pre_gid)?;
                        self.str(s)?;
                        g
                    }
                }
                ModName::Num(pre, k) => {
                    let pre_gid = if *pre == 0 { 0 } else { map[*pre as usize] };
                    if let Some(&g) = self.num_names.get(&(pre_gid, *k)) {
                        g
                    } else {
                        let g = self.next_name_gid;
                        self.next_name_gid += 1;
                        self.num_names.insert((pre_gid, *k), g);
                        self.u8(TAG_DEF_NAME_NUM)?;
                        self.u32(pre_gid)?;
                        self.u64(*k)?;
                        g
                    }
                }
            };
            map[cid as usize] = gid;
        }
        Ok(map[id as usize])
    }

    fn intern_global_level(
        &mut self,
        local_levels: &[ModLevel],
        name_map: &[u32],
        lv_map: &mut [u32],
        id: u32,
    ) -> io::Result<u32> {
        if id == 0 {
            return Ok(0);
        }
        let cached = lv_map[id as usize];
        if cached != u32::MAX {
            return Ok(cached);
        }
        let mut stack: SmallVec<[(u32, bool); 16]> = SmallVec::new();
        stack.push((id, false));
        while let Some((cur, ready)) = stack.pop() {
            if cur == 0 || lv_map[cur as usize] != u32::MAX {
                continue;
            }
            let lv = local_levels[cur as usize];
            if !ready {
                match lv {
                    ModLevel::Succ(u) => {
                        stack.push((cur, true));
                        if u != 0 && lv_map[u as usize] == u32::MAX {
                            stack.push((u, false));
                        }
                        continue;
                    }
                    ModLevel::Max(u, v) | ModLevel::IMax(u, v) => {
                        stack.push((cur, true));
                        if v != 0 && lv_map[v as usize] == u32::MAX {
                            stack.push((v, false));
                        }
                        if u != 0 && lv_map[u as usize] == u32::MAX {
                            stack.push((u, false));
                        }
                        continue;
                    }
                    ModLevel::Zero | ModLevel::Param(_) => {}
                }
            }
            let glv = match lv {
                ModLevel::Zero => {
                    lv_map[cur as usize] = 0;
                    continue;
                }
                ModLevel::Succ(u) => ModLevel::Succ(if u == 0 { 0 } else { lv_map[u as usize] }),
                ModLevel::Max(u, v) => {
                    ModLevel::Max(if u == 0 { 0 } else { lv_map[u as usize] }, if v == 0 { 0 } else { lv_map[v as usize] })
                }
                ModLevel::IMax(u, v) => {
                    ModLevel::IMax(if u == 0 { 0 } else { lv_map[u as usize] }, if v == 0 { 0 } else { lv_map[v as usize] })
                }
                ModLevel::Param(n) => ModLevel::Param(if n == 0 { 0 } else { name_map[n as usize] }),
            };
            let gid = if let Some(&g) = self.levels.get(&glv) {
                g
            } else {
                let g = self.next_level_gid;
                self.next_level_gid += 1;
                self.levels.insert(glv, g);
                self.u8(TAG_DEF_LEVEL)?;
                match glv {
                    ModLevel::Zero => unreachable!(),
                    ModLevel::Succ(u) => {
                        self.u8(1)?;
                        self.u32(u)?;
                    }
                    ModLevel::Max(u, v) => {
                        self.u8(2)?;
                        self.u32(u)?;
                        self.u32(v)?;
                    }
                    ModLevel::IMax(u, v) => {
                        self.u8(3)?;
                        self.u32(u)?;
                        self.u32(v)?;
                    }
                    ModLevel::Param(n) => {
                        self.u8(4)?;
                        self.u32(n)?;
                    }
                }
                g
            };
            lv_map[cur as usize] = gid;
        }
        Ok(lv_map[id as usize])
    }

    /// Premark every subexpression transitively reachable from an inductive or constructor type.
    /// Lean 4.39's kernel declaration admission reads `Lam`/`Pi` binder names, `BinderInfo`, and `Let`
    /// names only in `same_nested_key` (nested inductive template matching over inductive and constructor
    /// types), while `Let.nonDep` is always preserved everywhere. Premarking before wire serialization
    /// guarantees that an expression shared between an ordinary declaration and an inductive/constructor
    /// type keeps its full annotations even if the ordinary declaration is translated first, while
    /// preventing millions of proof-body local binder names from entering the wire stream, `k_names`, or
    /// the kernel's permanent `Input` name table.
    fn mark_inductive_binder_exprs(consts: &[ModConst], exprs: &[ModExpr]) -> Vec<bool> {
        let mut keep = vec![false; exprs.len()];
        let mut work: Vec<u32> = Vec::new();
        for c in consts {
            if matches!(c.kind, ModKind::Induct { .. } | ModKind::Ctor { .. }) {
                let idx = c.ty as usize;
                if idx < keep.len() && !keep[idx] {
                    keep[idx] = true;
                    work.push(c.ty);
                }
            }
        }
        while let Some(id) = work.pop() {
            let mut push = |child: u32| {
                let idx = child as usize;
                if idx < keep.len() && !keep[idx] {
                    keep[idx] = true;
                    work.push(child);
                }
            };
            match &exprs[id as usize] {
                ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                    push(*f);
                    push(*a);
                }
                ModExpr::Let(t, v, b, _, _) => {
                    push(*t);
                    push(*v);
                    push(*b);
                }
                ModExpr::Proj(_, _, inner) => push(*inner),
                _ => {}
            }
        }
        keep
    }

    fn write_module(&mut self, mod_idx: u32, dm: &DecodedMod) -> io::Result<()> {
        let keep_binders = Self::mark_inductive_binder_exprs(&dm.consts, &dm.arena.exprs);
        let mut name_map = vec![u32::MAX; dm.arena.names.len()];
        name_map[0] = 0;
        for lv in &dm.arena.levels {
            if let ModLevel::Param(n) = *lv {
                self.intern_global_name(&dm.arena.names, &mut name_map, n)?;
            }
        }
        for (idx, e) in dm.arena.exprs.iter().enumerate() {
            match e {
                ModExpr::Const(n, _, _) | ModExpr::Proj(n, _, _) => {
                    self.intern_global_name(&dm.arena.names, &mut name_map, *n)?;
                }
                ModExpr::Lam(_, _, n, _) | ModExpr::Pi(_, _, n, _) | ModExpr::Let(_, _, _, n, _)
                    if keep_binders[idx] =>
                {
                    self.intern_global_name(&dm.arena.names, &mut name_map, *n)?;
                }
                _ => {}
            }
        }
        for c in &dm.consts {
            self.intern_global_name(&dm.arena.names, &mut name_map, c.name)?;
            for &p in &c.lparams {
                self.intern_global_name(&dm.arena.names, &mut name_map, p)?;
            }
            match &c.kind {
                ModKind::Axiom | ModKind::Quot(_) => {}
                ModKind::Def { all, .. }
                | ModKind::Thm { all, .. }
                | ModKind::ThmOmitted { all }
                | ModKind::Opaque { all, .. } => {
                    for &a in all {
                        self.intern_global_name(&dm.arena.names, &mut name_map, a)?;
                    }
                }
                ModKind::Induct { all, ctors, .. } => {
                    for &a in all {
                        self.intern_global_name(&dm.arena.names, &mut name_map, a)?;
                    }
                    for &ct in ctors {
                        self.intern_global_name(&dm.arena.names, &mut name_map, ct)?;
                    }
                }
                ModKind::Ctor { induct, .. } => {
                    self.intern_global_name(&dm.arena.names, &mut name_map, *induct)?;
                }
                ModKind::Rec { all, rules, .. } => {
                    for &a in all {
                        self.intern_global_name(&dm.arena.names, &mut name_map, a)?;
                    }
                    for r in rules {
                        self.intern_global_name(&dm.arena.names, &mut name_map, r.ctor)?;
                    }
                }
            }
        }
        for &u in &dm.unexposed_defs {
            self.intern_global_name(&dm.arena.names, &mut name_map, u)?;
        }
        let mut lv_map = vec![u32::MAX; dm.arena.levels.len()];
        lv_map[0] = 0;
        for id in 1..dm.arena.levels.len() {
            self.intern_global_level(&dm.arena.levels, &name_map, &mut lv_map, id as u32)?;
        }

        self.u8(TAG_MODULE)?;
        self.u32(mod_idx)?;

        // Remapped level pool
        self.u32(dm.arena.u32_pool.len() as u32)?;
        for &lid in &dm.arena.u32_pool {
            self.u32(lv_map[lid as usize])?;
        }

        // Expressions with global name/level IDs
        self.u32(dm.arena.exprs.len() as u32)?;
        for (idx, e) in dm.arena.exprs.iter().enumerate() {
            match e {
                ModExpr::BVar(k) => {
                    self.u8(0)?;
                    self.u32(*k)?;
                }
                ModExpr::Sort(l) => {
                    self.u8(1)?;
                    self.u32(lv_map[*l as usize])?;
                }
                ModExpr::Const(n, s, len) => {
                    self.u8(2)?;
                    self.u32(name_map[*n as usize])?;
                    self.u32(*s)?;
                    self.u32(*len)?;
                }
                ModExpr::App(f, a) => {
                    self.u8(3)?;
                    self.u32(*f)?;
                    self.u32(*a)?;
                }
                ModExpr::Lam(t, b, n, bi) => {
                    let (gn, gbi) = if keep_binders[idx] { (name_map[*n as usize], *bi) } else { (0, 0) };
                    self.u8(4)?;
                    self.u32(*t)?;
                    self.u32(*b)?;
                    self.u32(gn)?;
                    self.u8(gbi)?;
                }
                ModExpr::Pi(t, b, n, bi) => {
                    let (gn, gbi) = if keep_binders[idx] { (name_map[*n as usize], *bi) } else { (0, 0) };
                    self.u8(5)?;
                    self.u32(*t)?;
                    self.u32(*b)?;
                    self.u32(gn)?;
                    self.u8(gbi)?;
                }
                ModExpr::Let(t, v, b, n, nd) => {
                    let gn = if keep_binders[idx] { name_map[*n as usize] } else { 0 };
                    self.u8(6)?;
                    self.u32(*t)?;
                    self.u32(*v)?;
                    self.u32(*b)?;
                    self.u32(gn)?;
                    self.u8(u8::from(*nd))?;
                }
                ModExpr::Nat(k) => {
                    self.u8(7)?;
                    self.u64(*k)?;
                }
                ModExpr::BigNat(b) => {
                    self.u8(8)?;
                    self.bytes(&b.to_bytes_le())?;
                }
                ModExpr::Str(s) => {
                    self.u8(9)?;
                    self.str(s)?;
                }
                ModExpr::ByteArray(bs) => {
                    self.u8(11)?;
                    self.bytes(bs)?;
                }
                ModExpr::Proj(s, idx, inner) => {
                    self.u8(10)?;
                    self.u32(name_map[*s as usize])?;
                    self.u32(*idx)?;
                    self.u32(*inner)?;
                }
            }
        }

        // Constants with global name IDs
        self.u32(dm.consts.len() as u32)?;
        for c in &dm.consts {
            self.u32(name_map[c.name as usize])?;
            self.u32(c.lparams.len() as u32)?;
            for &p in &c.lparams {
                self.u32(name_map[p as usize])?;
            }
            self.u32(c.ty)?;
            self.u8(u8::from(c.unsafe_))?;
            match &c.kind {
                ModKind::Axiom => self.u8(0)?,
                ModKind::Def { value, hints, all, partial } => {
                    self.u8(1)?;
                    self.u32(*value)?;
                    match hints {
                        Hints::Opaque => {
                            self.u8(0)?;
                            self.u32(0)?;
                        }
                        Hints::Abbrev => {
                            self.u8(1)?;
                            self.u32(0)?;
                        }
                        Hints::Regular(h) => {
                            self.u8(2)?;
                            self.u32(*h)?;
                        }
                    }
                    self.u8(u8::from(*partial))?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                }
                ModKind::Thm { value, all } => {
                    self.u8(2)?;
                    self.u32(*value)?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                }
                ModKind::ThmOmitted { all } => {
                    self.u8(3)?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                }
                ModKind::Opaque { value, all } => {
                    self.u8(4)?;
                    self.u32(*value)?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                }
                ModKind::Quot(q) => {
                    self.u8(5)?;
                    self.u8(*q)?;
                }
                ModKind::Induct { nparams, nindices, all, ctors, is_rec, flags, nnested } => {
                    self.u8(6)?;
                    self.u32(*nparams)?;
                    self.u32(*nindices)?;
                    self.u32(*nnested)?;
                    self.u8(u8::from(*is_rec))?;
                    self.u8(flags.to_bits())?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                    self.u32(ctors.len() as u32)?;
                    for &ct in ctors {
                        self.u32(name_map[ct as usize])?;
                    }
                }
                ModKind::Ctor { induct, cidx, nparams, nfields } => {
                    self.u8(7)?;
                    self.u32(name_map[*induct as usize])?;
                    self.u32(*cidx)?;
                    self.u32(*nparams)?;
                    self.u32(*nfields)?;
                }
                ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                    self.u8(8)?;
                    self.u32(*nparams)?;
                    self.u32(*nindices)?;
                    self.u32(*nmotives)?;
                    self.u32(*nminors)?;
                    self.u8(u8::from(*k))?;
                    self.u32(all.len() as u32)?;
                    for &a in all {
                        self.u32(name_map[a as usize])?;
                    }
                    self.u32(rules.len() as u32)?;
                    for r in rules {
                        self.u32(name_map[r.ctor as usize])?;
                        self.u32(r.nfields)?;
                        self.u32(r.rhs)?;
                    }
                }
            }
        }

        // Unexposed defs
        self.u32(dm.unexposed_defs.len() as u32)?;
        for &u in &dm.unexposed_defs {
            self.u32(name_map[u as usize])?;
        }
        Ok(())
    }

    fn write_error(&mut self, msg: &str) -> io::Result<()> {
        self.u8(TAG_ERROR)?;
        self.str(msg)?;
        self.w.flush()
    }

    fn write_eof(&mut self, n_mods: u32, discover_ms: u64, decode_ms: u64, rss_kib: u64) -> io::Result<()> {
        self.u8(TAG_EOF)?;
        self.u32(n_mods)?;
        self.u64(discover_ms)?;
        self.u64(decode_ms)?;
        self.u64(rss_kib)?;
        self.w.flush()
    }
}

/// Entry point of the isolated decoder child process (`--leanchecker-decode-child`).
pub(crate) fn decode_child_main() -> i32 {
    let mut req_bytes = Vec::new();
    let req: DecodeRequest = match io::stdin()
        .read_to_end(&mut req_bytes)
        .map_err(|e| format!("child stdin read: {e}"))
        .and_then(|_| {
            serde_json::from_slice(&req_bytes).map_err(|e| format!("child decode request: {e}"))
        }) {
        Ok(r) => r,
        Err(msg) => {
            let stdout = io::stdout();
            let mut writer = WireWriter::new(BufWriter::with_capacity(64 * 1024, stdout.lock()));
            let _ = writer.write_error(&msg);
            return 1;
        }
    };
    if let Some(ref ro_paths) = req.sandbox_ro_paths {
        let policy = leap_sys::sandbox::SandboxPolicy {
            ro_paths: ro_paths.clone(),
            rw_paths: Vec::new(),
            allow_network: false,
            allow_whole_proc: false,
        };
        if let Err(msg) = leap_sys::sandbox::confine_current_process(&policy) {
            let stdout = io::stdout();
            let mut writer = WireWriter::new(BufWriter::with_capacity(64 * 1024, stdout.lock()));
            let _ = writer.write_error(&msg);
            return 1;
        }
    }
    crate::stack::run(move || {
        let stdout = io::stdout();
        let mut writer = WireWriter::new(BufWriter::with_capacity(256 * 1024, stdout.lock()));
        match run_decode_child(req, &mut writer) {
            Ok(()) => 0,
            Err(msg) => {
                let _ = writer.write_error(&msg);
                1
            }
        }
    })
}

// ---------------------------------------------------------------------------
// Default-mode transitive-cone indexing & selective subset decoding (child-only)
// ---------------------------------------------------------------------------

/// 64-bit canonical name hash for zero-allocation cone indexing in the child.
/// A hash collision can only over-select an extra constant for the clean parent kernel to verify;
/// exact name checks always happen in the parent.
type NameKey = u64;

const NAME_HASH_SEED: u64 = 0xcbf29ce484222325;
const NAME_HASH_PRIME: u64 = 0x100000001b3;

#[inline(always)]
fn mix_name_str(pre: u64, s: &str) -> u64 {
    let mut h = (pre ^ 0x53) .wrapping_mul(NAME_HASH_PRIME);
    for &b in s.as_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(NAME_HASH_PRIME);
    }
    h ^= 0xff;
    h.wrapping_mul(NAME_HASH_PRIME)
}

#[inline(always)]
fn mix_name_num(pre: u64, k: u64) -> u64 {
    let mut h = (pre ^ 0x4e).wrapping_mul(NAME_HASH_PRIME);
    for b in k.to_le_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(NAME_HASH_PRIME);
    }
    h ^= 0xfe;
    h.wrapping_mul(NAME_HASH_PRIME)
}

fn name_key_from_str(dotted: &str) -> NameKey {
    let mut h = NAME_HASH_SEED;
    for seg in dotted.split('.') {
        h = mix_name_str(h, seg);
    }
    h
}

fn name_key_from_arena(arena: &ModArena, id: u32) -> NameKey {
    let mut chain: SmallVec<[u32; 8]> = SmallVec::new();
    let mut cur = id;
    while cur != 0 {
        chain.push(cur);
        match &arena.names[cur as usize] {
            ModName::Str(pre, _) | ModName::Num(pre, _) => cur = *pre,
            ModName::Anon => break,
        }
    }
    let mut h = NAME_HASH_SEED;
    for &nid in chain.iter().rev() {
        match &arena.names[nid as usize] {
            ModName::Str(_, s) => h = mix_name_str(h, s),
            ModName::Num(_, k) => h = mix_name_num(h, *k),
            ModName::Anon => {}
        }
    }
    h
}

fn name_key_from_oleap(
    sec: &ConstSection<'_>,
    id: u32,
    cache: &mut FxHashMap<u32, NameKey>,
) -> Result<NameKey, String> {
    if id == 0 {
        return Ok(NAME_HASH_SEED);
    }
    if let Some(&k) = cache.get(&id) {
        return Ok(k);
    }
    let mut chain: SmallVec<[u32; 8]> = SmallVec::new();
    let mut cur = id;
    let mut h = NAME_HASH_SEED;
    while cur != 0 {
        if let Some(&cached) = cache.get(&cur) {
            h = cached;
            break;
        }
        chain.push(cur);
        let (pre, _, _) = sec.raw_name(cur)?;
        if pre >= cur {
            return Err(format!("non-topological name parent {pre} >= {cur}"));
        }
        cur = pre;
    }
    for &nid in chain.iter().rev() {
        let (_, is_num, val) = sec.raw_name(nid)?;
        h = if is_num {
            mix_name_num(h, val)
        } else {
            mix_name_str(h, sec.raw_sym(val as u32)?)
        };
        cache.insert(nid, h);
    }
    Ok(h)
}

fn name_key_from_safe_olean(
    img: &SafeOlean<'_>,
    val: Val,
    cache: &mut FxHashMap<u64, NameKey>,
) -> Result<NameKey, String> {
    let o = match val {
        Val::Scalar(0) => return Ok(NAME_HASH_SEED),
        Val::Scalar(s) => return Err(format!("invalid Lean.Name scalar {s}")),
        Val::Heap(o) => o,
    };
    if let Some(&k) = cache.get(&o.addr) {
        return Ok(k);
    }
    let res = match o.tag {
        1 => {
            img.check_ctor(o, 1, 2, 32, "Lean.Name.str")?;
            let pre = name_key_from_safe_olean(img, img.field(o, 0)?, cache)?;
            let s = img.string_str(img.field(o, 1)?)?;
            mix_name_str(pre, s)
        }
        2 => {
            img.check_ctor(o, 2, 2, 32, "Lean.Name.num")?;
            let pre = name_key_from_safe_olean(img, img.field(o, 0)?, cache)?;
            let v = img.nat_u64(img.field(o, 1)?)?;
            mix_name_num(pre, v)
        }
        t => return Err(format!("unexpected Lean.Name tag {t} in .olean")),
    };
    cache.insert(o.addr, res);
    Ok(res)
}

struct ImportedConstEntry {
    name: NameKey,
    ci: u32,
    is_thm: bool,
    group_key: Option<NameKey>,
}

fn scan_oleap_index_from_art(module: &str, art: &Artifact) -> Result<Vec<ImportedConstEntry>, String> {
    let sec = ConstSection::of_artifact(art).map_err(|e| format!("{module}: {e}"))?;
    let mut ncache: FxHashMap<u32, NameKey> = FxHashMap::default();
    let n_consts = sec.const_count();
    let mut out = Vec::with_capacity(n_consts);
    let quot_key = name_key_from_str("Quot");
    for ci in 0..n_consts {
        let Some((name_id, is_thm, gk_raw)) = sec.raw_const_index_entry(ci)? else {
            continue;
        };
        let name = name_key_from_oleap(&sec, name_id, &mut ncache)?;
        let group_key = match gk_raw {
            None => None,
            Some(u32::MAX) => Some(quot_key.clone()),
            Some(head) => Some(name_key_from_oleap(&sec, head, &mut ncache)?),
        };
        out.push(ImportedConstEntry { name, ci: ci as u32, is_thm, group_key });
    }
    Ok(out)
}

fn scan_olean_index_from_safe(
    module: &str,
    img: &SafeOlean<'_>,
    last: usize,
) -> Result<Vec<ImportedConstEntry>, String> {
    let (_, cs) = img.module_constants(last).map_err(|e| format!("{module} part {last}: {e}"))?;
    let n_consts = img.array_len(cs)?;
    let mut ncache: FxHashMap<u64, NameKey> = FxHashMap::default();
    let mut out = Vec::with_capacity(n_consts);
    let quot_key = name_key_from_str("Quot");
    for ci in 0..n_consts {
        let Val::Heap(info) = img.array_get(cs, ci)? else {
            return Err(format!("{module}: scalar ConstantInfo at {ci}"));
        };
        if info.tag > 7 || info.objs != 1 || info.cs_sz < 16 {
            return Err(format!("{module}: invalid ConstantInfo at {ci}"));
        }
        let v = img.field_heap(info, 0, "ConstantInfo.val")?;
        let cv = img.expect_ctor(img.field(v, 0)?, 0, 3, 32, "Lean.ConstantVal")?;
        let (is_unsafe, is_partial, is_thm, group_key) = match info.tag {
            0 => {
                img.check_ctor(v, 0, 1, 17, "Lean.AxiomVal")?;
                (img.scalar_u8(v, 0) != 0, false, false, None)
            }
            1 => {
                img.check_ctor(v, 0, 4, 41, "Lean.DefinitionVal")?;
                let s = img.scalar_u8(v, 0);
                let (first, multi) = img.list_head_and_multi(img.field(v, 3)?)?;
                let gk = if multi {
                    Some(name_key_from_safe_olean(img, first.unwrap(), &mut ncache)?)
                } else {
                    None
                };
                (s == 0, s == 2, false, gk)
            }
            2 => {
                img.check_ctor(v, 0, 3, 32, "Lean.TheoremVal")?;
                (false, false, true, None)
            }
            3 => {
                img.check_ctor(v, 0, 3, 33, "Lean.OpaqueVal")?;
                let (first, multi) = img.list_head_and_multi(img.field(v, 2)?)?;
                let gk = if multi {
                    Some(name_key_from_safe_olean(img, first.unwrap(), &mut ncache)?)
                } else {
                    None
                };
                (img.scalar_u8(v, 0) != 0, false, false, gk)
            }
            4 => {
                img.check_ctor(v, 0, 1, 17, "Lean.QuotVal")?;
                (false, false, false, Some(quot_key))
            }
            5 => {
                img.check_ctor(v, 0, 6, 63, "Lean.InductiveVal")?;
                let (first, _) = img.list_head_and_multi(img.field(v, 3)?)?;
                let head = match first {
                    Some(h) => h,
                    None => img.field(cv, 0)?,
                };
                (img.scalar_u8(v, 1) != 0, false, false, Some(name_key_from_safe_olean(img, head, &mut ncache)?))
            }
            6 => {
                img.check_ctor(v, 0, 5, 49, "Lean.ConstructorVal")?;
                (
                    img.scalar_u8(v, 0) != 0,
                    false,
                    false,
                    Some(name_key_from_safe_olean(img, img.field(v, 1)?, &mut ncache)?),
                )
            }
            7 => {
                img.check_ctor(v, 0, 7, 66, "Lean.RecursorVal")?;
                let (first, _) = img.list_head_and_multi(img.field(v, 1)?)?;
                let head = match first {
                    Some(h) => h,
                    None => img.field(cv, 0)?,
                };
                (img.scalar_u8(v, 1) != 0, false, false, Some(name_key_from_safe_olean(img, head, &mut ncache)?))
            }
            _ => unreachable!(),
        };
        if is_unsafe || is_partial {
            continue;
        }
        let name = name_key_from_safe_olean(img, img.field(cv, 0)?, &mut ncache)?;
        out.push(ImportedConstEntry { name, ci: ci as u32, is_thm, group_key });
    }
    Ok(out)
}

/// Fast lightweight scan of an imported module's safe non-partial constant names and inductive/quot/mutual groups.
/// Touches ZERO expression nodes.
fn scan_import_index_child(
    module: &str,
    src: &ChildModSource,
    olean_pool: &mut OleanBufPool,
) -> Result<Vec<ImportedConstEntry>, String> {
    match src {
        ChildModSource::Oleap { path, hash } => {
            let art = open_regular_artifact(module, path, hash)?;
            scan_oleap_index_from_art(module, &art)
        }
        ChildModSource::Olean(olean) => {
            let img = SafeOlean::open_with_pool(olean, true, &STOCK_TOOLCHAIN, olean_pool)?;
            scan_olean_index_from_safe(module, &img, img.num_parts() - 1)
        }
    }
}

/// On-demand decoder for a subset of constants from an `.oleap` `ConstSection`, decoding ONLY reachable names,
/// levels, and expression nodes (in strict topological order `child < parent`).
struct OleapSubsetDecoder<'a> {
    module: &'a str,
    sec: &'a ConstSection<'a>,
    arena: ModArena,
    name_map: FxHashMap<u32, u32>,
    level_map: FxHashMap<u32, u32>,
    expr_map: FxHashMap<u32, u32>,
    node_limit: usize,
}

impl<'a> OleapSubsetDecoder<'a> {
    fn new(module: &'a str, sec: &'a ConstSection<'a>, skip_thm_proofs: bool) -> Self {
        let node_limit = if skip_thm_proofs { sec.non_proof_node_count() } else { sec.total_node_count() };
        Self {
            module,
            sec,
            arena: ModArena::new(),
            name_map: FxHashMap::default(),
            level_map: FxHashMap::default(),
            expr_map: FxHashMap::default(),
            node_limit,
        }
    }

    fn name(&mut self, raw_id: u32) -> Result<u32, String> {
        if raw_id == 0 {
            return Ok(0);
        }
        if let Some(&mapped) = self.name_map.get(&raw_id) {
            return Ok(mapped);
        }
        let num_names = self.sec.name_count();
        if (raw_id as usize) >= num_names {
            return Err(format!("{}: name {raw_id} out of range {num_names}", self.module));
        }
        let mut stack: SmallVec<[u32; 8]> = SmallVec::new();
        let mut cur = raw_id;
        while cur != 0 && !self.name_map.contains_key(&cur) {
            stack.push(cur);
            let (pre, _, _) = self.sec.raw_name(cur)?;
            if pre >= cur {
                return Err(format!("{}: non-topological name parent {pre} >= {cur}", self.module));
            }
            cur = pre;
        }
        while let Some(id) = stack.pop() {
            let (pre, is_num, val) = self.sec.raw_name(id)?;
            let mpre = if pre == 0 { 0 } else { self.name_map[&pre] };
            let mapped = if is_num {
                self.arena.intern_name(ModName::Num(mpre, val))
            } else {
                let s = self.sec.raw_sym(val as u32)?;
                self.arena.intern_name(ModName::Str(mpre, s.into()))
            };
            self.name_map.insert(id, mapped);
        }
        Ok(self.name_map[&raw_id])
    }

    fn names(&mut self, raw_ids: &[u32]) -> Result<Vec<u32>, String> {
        let mut out = Vec::with_capacity(raw_ids.len());
        for &id in raw_ids {
            out.push(self.name(id)?);
        }
        Ok(out)
    }

    fn level(&mut self, raw_id: u32) -> Result<u32, String> {
        if raw_id == 0 {
            return Ok(0);
        }
        if let Some(&mapped) = self.level_map.get(&raw_id) {
            return Ok(mapped);
        }
        let num_levels = self.sec.level_count();
        if (raw_id as usize) >= num_levels {
            return Err(format!("{}: level {raw_id} out of range {num_levels}", self.module));
        }
        let mut stack: SmallVec<[(u32, bool); 16]> = SmallVec::new();
        stack.push((raw_id, false));
        while let Some((id, ready)) = stack.pop() {
            if id == 0 || self.level_map.contains_key(&id) {
                continue;
            }
            let (tag, a, b) = self.sec.raw_level(id)?;
            if !ready {
                match tag {
                    1 => {
                        if a >= id {
                            return Err(format!("{}: non-topological level Succ({a}) >= {id}", self.module));
                        }
                        stack.push((id, true));
                        if a != 0 && !self.level_map.contains_key(&a) {
                            stack.push((a, false));
                        }
                        continue;
                    }
                    2 | 3 => {
                        if a >= id || b >= id {
                            return Err(format!("{}: non-topological level ({a},{b}) >= {id}", self.module));
                        }
                        stack.push((id, true));
                        if b != 0 && !self.level_map.contains_key(&b) {
                            stack.push((b, false));
                        }
                        if a != 0 && !self.level_map.contains_key(&a) {
                            stack.push((a, false));
                        }
                        continue;
                    }
                    4 => {}
                    t => return Err(format!("{}: unknown local level tag {t}", self.module)),
                }
            }
            let mlv = match tag {
                1 => ModLevel::Succ(if a == 0 { 0 } else { self.level_map[&a] }),
                2 => ModLevel::Max(
                    if a == 0 { 0 } else { self.level_map[&a] },
                    if b == 0 { 0 } else { self.level_map[&b] },
                ),
                3 => ModLevel::IMax(
                    if a == 0 { 0 } else { self.level_map[&a] },
                    if b == 0 { 0 } else { self.level_map[&b] },
                ),
                4 => ModLevel::Param(self.name(a)?),
                t => return Err(format!("{}: unknown local level tag {t}", self.module)),
            };
            let mapped = self.arena.push_level(mlv);
            self.level_map.insert(id, mapped);
        }
        Ok(self.level_map[&raw_id])
    }

    fn expr(&mut self, root: u32) -> Result<u32, String> {
        if let Some(&mapped) = self.expr_map.get(&root) {
            return Ok(mapped);
        }
        if (root as usize) >= self.node_limit {
            return Err(format!("{}: expr {root} out of range {}", self.module, self.node_limit));
        }
        let mut stack: Vec<(u32, bool)> = vec![(root, false)];
        let mut raw_lvs: SmallVec<[u32; 8]> = SmallVec::new();
        let mut mapped_lvs: SmallVec<[u32; 8]> = SmallVec::new();
        while let Some((id, ready)) = stack.pop() {
            if self.expr_map.contains_key(&id) {
                continue;
            }
            let e = self.sec.raw_expr_node(id)?;
            if !ready {
                match e {
                    E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                        if f.0 >= id || a.0 >= id {
                            return Err(format!("{}: non-topological expr children at {id}", self.module));
                        }
                        stack.push((id, true));
                        if !self.expr_map.contains_key(&a.0) {
                            stack.push((a.0, false));
                        }
                        if !self.expr_map.contains_key(&f.0) {
                            stack.push((f.0, false));
                        }
                        continue;
                    }
                    E::Let(_, t, v, b, _) => {
                        if t.0 >= id || v.0 >= id || b.0 >= id {
                            return Err(format!("{}: non-topological Let children at {id}", self.module));
                        }
                        stack.push((id, true));
                        if !self.expr_map.contains_key(&b.0) {
                            stack.push((b.0, false));
                        }
                        if !self.expr_map.contains_key(&v.0) {
                            stack.push((v.0, false));
                        }
                        if !self.expr_map.contains_key(&t.0) {
                            stack.push((t.0, false));
                        }
                        continue;
                    }
                    E::MData(_, inner) | E::Proj(_, _, inner) => {
                        if inner.0 >= id {
                            return Err(format!("{}: non-topological inner child at {id}", self.module));
                        }
                        if !self.expr_map.contains_key(&inner.0) {
                            stack.push((id, true));
                            stack.push((inner.0, false));
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            let mapped = match e {
                E::BVar(k) => self.arena.push_expr(ModExpr::BVar(k)),
                E::Sort(l) => {
                    let ml = self.level(l.0)?;
                    self.arena.push_expr(ModExpr::Sort(ml))
                }
                E::Const(n, us) => {
                    let mn = self.name(n.0)?;
                    self.sec.raw_level_list_ids(us.0, &mut raw_lvs)?;
                    let (s, len) = if raw_lvs.is_empty() {
                        (0, 0)
                    } else {
                        mapped_lvs.clear();
                        for &lid in &raw_lvs {
                            mapped_lvs.push(self.level(lid)?);
                        }
                        self.arena.push_u32_slice(&mapped_lvs)
                    };
                    self.arena.push_expr(ModExpr::Const(mn, s, len))
                }
                E::App(f, a) => self.arena.push_expr(ModExpr::App(self.expr_map[&f.0], self.expr_map[&a.0])),
                E::Lam(n, bi, t, b) => {
                    let mn = self.name(n.0)?;
                    self.arena.push_expr(ModExpr::Lam(self.expr_map[&t.0], self.expr_map[&b.0], mn, bi.code()))
                }
                E::Pi(n, bi, t, b) => {
                    let mn = self.name(n.0)?;
                    self.arena.push_expr(ModExpr::Pi(self.expr_map[&t.0], self.expr_map[&b.0], mn, bi.code()))
                }
                E::Let(n, t, v, b, nd) => {
                    let mn = self.name(n.0)?;
                    self.arena.push_expr(ModExpr::Let(
                        self.expr_map[&t.0],
                        self.expr_map[&v.0],
                        self.expr_map[&b.0],
                        mn,
                        nd,
                    ))
                }
                E::Nat(k) => self.arena.push_expr(ModExpr::Nat(k)),
                E::BigNat(bi) => self.arena.push_expr(ModExpr::BigNat(Box::new(self.sec.raw_bignat(bi)?))),
                E::Str(si) => self.arena.push_expr(ModExpr::Str(self.sec.raw_str_lit(si)?.into())),
                E::ByteArray(bi) => self.arena.push_expr(ModExpr::ByteArray(self.sec.raw_byte_array_lit(bi)?.into())),
                E::MData(_, inner) => self.expr_map[&inner.0],
                E::Proj(s, idx, inner) => {
                    let ms = self.name(s.0)?;
                    let field_idx = match idx {
                        ProjIndex::Small(k) => k,
                        ProjIndex::Big(bi) => {
                            let big = self.sec.raw_bignat(bi)?;
                            u32::try_from(&big).map_err(|_| format!("{}: proj index exceeds u32", self.module))?
                        }
                    };
                    self.arena.push_expr(ModExpr::Proj(ms, field_idx, self.expr_map[&inner.0]))
                }
                E::FVar(_) | E::MVar(_) => {
                    return Err(format!("{}: unexpected free/meta variable in constants section", self.module));
                }
            };
            self.expr_map.insert(id, mapped);
        }
        Ok(self.expr_map[&root])
    }
}

enum CachedMod {
    Oleap(Artifact),
    Olean(SafeOlean<'static>),
}

const MAX_OPEN_MOD_CACHE: usize = 1024;
/// Bound cached `.oleap` `Artifact` handles (each keeps an open `std::fs::File`) well below Linux's
/// default soft `RLIMIT_NOFILE = 1024` so large `.oleap` runs never hit `EMFILE`.
const MAX_CACHED_OLEAP_FDS: usize = 256;
const MAX_CACHED_OLEAN_BYTES: usize = 128 << 20;

#[derive(Default)]
struct OpenModCache {
    map: FxHashMap<u32, Arc<CachedMod>>,
    oleap_count: usize,
    olean_bytes: usize,
}

fn open_cached_mod(
    m: u32,
    module: &str,
    src: &ChildModSource,
    need_full_proof: bool,
    cache: &Mutex<OpenModCache>,
) -> Result<Arc<CachedMod>, String> {
    {
        let g = cache.lock().unwrap();
        if let Some(entry) = g.map.get(&m) {
            let needs_upgrade = matches!(entry.as_ref(), CachedMod::Oleap(art) if need_full_proof && art.is_partial());
            if !needs_upgrade {
                return Ok(Arc::clone(entry));
            }
        }
    }
    let (opened, is_oleap, add_bytes) = match src {
        ChildModSource::Oleap { path, hash } => {
            let mut art = open_regular_artifact(module, path, hash)?;
            if need_full_proof && art.is_partial() {
                art = super::partial::whole_artifact(art)
                    .map_err(|e| format!("{module}: complete partial artifact: {e}"))?;
            }
            (Arc::new(CachedMod::Oleap(art)), true, 0usize)
        }
        ChildModSource::Olean(olean) => {
            let img = SafeOlean::open_owned(olean, true, &STOCK_TOOLCHAIN)?;
            let sz = img.byte_len();
            (Arc::new(CachedMod::Olean(img)), false, sz)
        }
    };
    let mut g = cache.lock().unwrap();
    if g.map.contains_key(&m) {
        g.map.insert(m, Arc::clone(&opened));
    } else if g.map.len() < MAX_OPEN_MOD_CACHE {
        if is_oleap {
            if g.oleap_count < MAX_CACHED_OLEAP_FDS {
                g.oleap_count += 1;
                g.map.insert(m, Arc::clone(&opened));
            }
        } else if g.olean_bytes.saturating_add(add_bytes) <= MAX_CACHED_OLEAN_BYTES {
            g.olean_bytes = g.olean_bytes.saturating_add(add_bytes);
            g.map.insert(m, Arc::clone(&opened));
        }
    }
    Ok(opened)
}

fn collect_oleap_refs_direct(
    module: &str,
    art: &Artifact,
    wanted_cis: &[u32],
    skip_thm_proofs: bool,
    full_proof_cis: Option<&FxHashSet<u32>>,
    out: &mut Vec<NameKey>,
) -> Result<(), String> {
    let sec = ConstSection::of_artifact(art).map_err(|e| format!("{module}: {e}"))?;
    let need_any_full_proof =
        !skip_thm_proofs || full_proof_cis.is_some_and(|set| wanted_cis.iter().any(|ci| set.contains(ci)));
    let node_limit = if !need_any_full_proof { sec.non_proof_node_count() } else { sec.total_node_count() };
    let mut name_ids: FxHashSet<u32> = FxHashSet::default();
    let mut expr_seen: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<u32> = Vec::with_capacity(256);

    for &ci in wanted_cis {
        let rec = sec.raw_const_record(ci as usize)?;
        if rec.unsafe_ || matches!(rec.kind, RawConstKind::Def { partial: true, .. }) {
            continue;
        }
        stack.push(rec.ty);
        let skip_this_thm = skip_thm_proofs && !full_proof_cis.is_some_and(|s| s.contains(&ci));
        match rec.kind {
            RawConstKind::Def { value, .. } | RawConstKind::Opaque { value, .. } => stack.push(value),
            RawConstKind::Thm { value, .. } => {
                if !skip_this_thm {
                    stack.push(value);
                }
            }
            RawConstKind::Ctor { induct, .. } => {
                name_ids.insert(induct);
            }
            RawConstKind::Rec { all, rules, .. } => {
                for a in all {
                    name_ids.insert(a);
                }
                for (ctor, _, rhs) in rules {
                    name_ids.insert(ctor);
                    stack.push(rhs);
                }
            }
            RawConstKind::Axiom | RawConstKind::Quot(_) | RawConstKind::Induct { .. } => {}
        }
    }

    while let Some(id) = stack.pop() {
        if !expr_seen.insert(id) {
            continue;
        }
        if (id as usize) >= node_limit {
            return Err(format!("{module}: expr {id} out of range {node_limit}"));
        }
        match sec.raw_expr_node(id)? {
            E::Const(n, _) => {
                name_ids.insert(n.0);
            }
            E::App(f, a) | E::Lam(_, _, f, a) | E::Pi(_, _, f, a) => {
                stack.push(f.0);
                stack.push(a.0);
            }
            E::Let(_, t, v, b, _) => {
                stack.push(t.0);
                stack.push(v.0);
                stack.push(b.0);
            }
            E::MData(_, inner) => stack.push(inner.0),
            E::Proj(s, _, inner) => {
                name_ids.insert(s.0);
                stack.push(inner.0);
            }
            _ => {}
        }
    }

    let mut ncache: FxHashMap<u32, NameKey> = FxHashMap::default();
    for nid in name_ids {
        if nid != 0 {
            out.push(name_key_from_oleap(&sec, nid, &mut ncache)?);
        }
    }
    Ok(())
}

fn collect_olean_refs_direct(
    module: &str,
    img: &SafeOlean<'_>,
    wanted_cis: &[u32],
    skip_thm_proofs: bool,
    full_proof_cis: Option<&FxHashSet<u32>>,
    out: &mut Vec<NameKey>,
) -> Result<(), String> {
    let last = img.num_parts() - 1;
    let (_, last_cs) = img.module_constants(last).map_err(|e| format!("{module} part {last}: {e}"))?;
    let last_len = img.array_len(last_cs)?;
    let mut ncache: FxHashMap<u64, NameKey> = FxHashMap::default();
    let mut seen_expr: FxHashSet<u64> = FxHashSet::default();
    let mut expr_stack: Vec<Val> = Vec::with_capacity(256);
    let mut push_name = |v: Val, ncache: &mut FxHashMap<u64, NameKey>, out: &mut Vec<NameKey>| -> Result<(), String> {
        if !matches!(v, Val::Scalar(0)) {
            out.push(name_key_from_safe_olean(img, v, ncache)?);
        }
        Ok(())
    };

    for &ci in wanted_cis {
        if (ci as usize) >= last_len {
            return Err(format!("{module}: const index {ci} out of range"));
        }
        let Val::Heap(info) = img.array_get(last_cs, ci as usize)? else {
            return Err(format!("{module}: scalar ConstantInfo at {ci}"));
        };
        if info.tag > 7 || info.objs != 1 || info.cs_sz < 16 {
            return Err(format!("{module}: invalid ConstantInfo at {ci}"));
        }
        let v = img.field_heap(info, 0, "ConstantInfo.val")?;
        let cv = img.expect_ctor(img.field(v, 0)?, 0, 3, 32, "Lean.ConstantVal")?;
        let ty = img.field(cv, 2)?;
        let skip_this_thm = skip_thm_proofs && !full_proof_cis.is_some_and(|s| s.contains(&ci));
        match info.tag {
            0 => {
                img.check_ctor(v, 0, 1, 17, "Lean.AxiomVal")?;
                if img.scalar_u8(v, 0) == 0 {
                    expr_stack.push(ty);
                }
            }
            1 => {
                img.check_ctor(v, 0, 4, 41, "Lean.DefinitionVal")?;
                let s = img.scalar_u8(v, 0);
                if s != 0 && s != 2 {
                    expr_stack.push(ty);
                    expr_stack.push(img.field(v, 1)?);
                }
            }
            2 => {
                img.check_ctor(v, 0, 3, 32, "Lean.TheoremVal")?;
                expr_stack.push(ty);
                if !skip_this_thm {
                    expr_stack.push(img.field(v, 1)?);
                }
            }
            3 => {
                img.check_ctor(v, 0, 3, 33, "Lean.OpaqueVal")?;
                if img.scalar_u8(v, 0) == 0 {
                    expr_stack.push(ty);
                    expr_stack.push(img.field(v, 1)?);
                }
            }
            4 => {
                img.check_ctor(v, 0, 1, 17, "Lean.QuotVal")?;
                expr_stack.push(ty);
            }
            5 => {
                img.check_ctor(v, 0, 6, 63, "Lean.InductiveVal")?;
                if img.scalar_u8(v, 1) == 0 {
                    expr_stack.push(ty);
                }
            }
            6 => {
                img.check_ctor(v, 0, 5, 49, "Lean.ConstructorVal")?;
                if img.scalar_u8(v, 0) == 0 {
                    expr_stack.push(ty);
                    push_name(img.field(v, 1)?, &mut ncache, out)?;
                }
            }
            7 => {
                img.check_ctor(v, 0, 7, 66, "Lean.RecursorVal")?;
                if img.scalar_u8(v, 1) == 0 {
                    expr_stack.push(ty);
                    img.for_each_list(img.field(v, 1)?, |a| push_name(a, &mut ncache, out))?;
                    img.for_each_list(img.field(v, 6)?, |rval| {
                        let r = img.expect_ctor(rval, 0, 3, 32, "Lean.RecursorRule")?;
                        push_name(img.field(r, 0)?, &mut ncache, out)?;
                        expr_stack.push(img.field(r, 2)?);
                        Ok(())
                    })?;
                }
            }
            _ => unreachable!(),
        }
    }

    while let Some(ev) = expr_stack.pop() {
        let Val::Heap(o) = ev else {
            return Err(format!("{module}: scalar Expr in .olean"));
        };
        if !seen_expr.insert(o.addr) {
            continue;
        }
        match o.tag {
            4 => {
                img.check_ctor(o, 4, 2, 32, "Lean.Expr.const")?;
                push_name(img.field(o, 0)?, &mut ncache, out)?;
            }
            5 => {
                img.check_ctor(o, 5, 2, 32, "Lean.Expr.app")?;
                expr_stack.push(img.field(o, 0)?);
                expr_stack.push(img.field(o, 1)?);
            }
            6 => {
                img.check_ctor(o, 6, 3, 41, "Lean.Expr.lam")?;
                expr_stack.push(img.field(o, 1)?);
                expr_stack.push(img.field(o, 2)?);
            }
            7 => {
                img.check_ctor(o, 7, 3, 41, "Lean.Expr.forallE")?;
                expr_stack.push(img.field(o, 1)?);
                expr_stack.push(img.field(o, 2)?);
            }
            8 => {
                img.check_ctor(o, 8, 4, 49, "Lean.Expr.letE")?;
                expr_stack.push(img.field(o, 1)?);
                expr_stack.push(img.field(o, 2)?);
                expr_stack.push(img.field(o, 3)?);
            }
            10 => {
                img.check_ctor(o, 10, 2, 32, "Lean.Expr.mdata")?;
                expr_stack.push(img.field(o, 1)?);
            }
            11 => {
                img.check_ctor(o, 11, 3, 40, "Lean.Expr.proj")?;
                push_name(img.field(o, 0)?, &mut ncache, out)?;
                expr_stack.push(img.field(o, 2)?);
            }
            0 | 1 | 2 | 3 | 9 => {}
            t => return Err(format!("{module}: unexpected Expr tag {t} in .olean")),
        }
    }
    Ok(())
}

fn collect_refs_subset_child(
    m: u32,
    module: &str,
    src: &ChildModSource,
    wanted_cis: &[u32],
    skip_thm_proofs: bool,
    full_proof_cis: Option<&FxHashSet<u32>>,
    cache: &Mutex<OpenModCache>,
    out: &mut Vec<NameKey>,
) -> Result<(), String> {
    if wanted_cis.is_empty() {
        return Ok(());
    }
    let need_any_full_proof =
        !skip_thm_proofs || full_proof_cis.is_some_and(|set| wanted_cis.iter().any(|ci| set.contains(ci)));
    let opened = open_cached_mod(m, module, src, need_any_full_proof, cache)?;
    match opened.as_ref() {
        CachedMod::Oleap(art) => collect_oleap_refs_direct(module, art, wanted_cis, skip_thm_proofs, full_proof_cis, out),
        CachedMod::Olean(img) => collect_olean_refs_direct(module, img, wanted_cis, skip_thm_proofs, full_proof_cis, out),
    }
}

fn decode_subset_child_from_opened(
    module: &str,
    opened: &CachedMod,
    wanted_cis: &[u32],
    skip_thm_proofs: bool,
    full_proof_cis: Option<&FxHashSet<u32>>,
) -> Result<DecodedMod, String> {
    if wanted_cis.is_empty() {
        return Ok(DecodedMod { consts: Vec::new(), arena: ModArena::new(), unexposed_defs: Vec::new() });
    }
    let need_any_full_proof =
        !skip_thm_proofs || full_proof_cis.is_some_and(|set| wanted_cis.iter().any(|ci| set.contains(ci)));
    match opened {
        CachedMod::Oleap(art) => {
            let sec = ConstSection::of_artifact(art).map_err(|e| format!("{module}: {e}"))?;
            let mut dec = OleapSubsetDecoder::new(module, &sec, !need_any_full_proof);
            let mut consts = Vec::with_capacity(wanted_cis.len());
            for &ci in wanted_cis {
                let rec = sec.raw_const_record(ci as usize)?;
                let name = dec.name(rec.name)?;
                let lparams = dec.names(&rec.lparams)?;
                let ty = dec.expr(rec.ty)?;
                let skip_this_thm = skip_thm_proofs && !full_proof_cis.is_some_and(|s| s.contains(&ci));
                let kind = match rec.kind {
                    RawConstKind::Axiom => ModKind::Axiom,
                    RawConstKind::Def { value, hints, mut all, partial } => {
                        if all.is_empty() {
                            all.push(rec.name);
                        }
                        ModKind::Def {
                            value: dec.expr(value)?,
                            hints,
                            all: dec.names(&all)?,
                            partial,
                        }
                    }
                    RawConstKind::Thm { value, mut all } => {
                        if all.is_empty() {
                            all.push(rec.name);
                        }
                        let all = dec.names(&all)?;
                        if skip_this_thm {
                            ModKind::ThmOmitted { all }
                        } else {
                            ModKind::Thm { value: dec.expr(value)?, all }
                        }
                    }
                    RawConstKind::Opaque { value, mut all } => {
                        if all.is_empty() {
                            all.push(rec.name);
                        }
                        ModKind::Opaque { value: dec.expr(value)?, all: dec.names(&all)? }
                    }
                    RawConstKind::Quot(q) => {
                        if q > 3 {
                            return Err(format!("{module}: invalid quotient kind {q}"));
                        }
                        ModKind::Quot(q)
                    }
                    RawConstKind::Induct { nparams, nindices, nnested, all, ctors, is_rec, flags } => {
                        ModKind::Induct {
                            nparams,
                            nindices,
                            all: dec.names(&all)?,
                            ctors: dec.names(&ctors)?,
                            is_rec,
                            flags,
                            nnested,
                        }
                    }
                    RawConstKind::Ctor { induct, cidx, nparams, nfields } => ModKind::Ctor {
                        induct: dec.name(induct)?,
                        cidx,
                        nparams,
                        nfields,
                    },
                    RawConstKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                        let mut mrules = Vec::with_capacity(rules.len());
                        for (ctor, nfields, rhs) in rules {
                            mrules.push(ModRecRule {
                                ctor: dec.name(ctor)?,
                                nfields,
                                rhs: dec.expr(rhs)?,
                            });
                        }
                        ModKind::Rec {
                            all: dec.names(&all)?,
                            nparams,
                            nindices,
                            nmotives,
                            nminors,
                            rules: mrules,
                            k,
                        }
                    }
                };
                if rec.unsafe_ && matches!(kind, ModKind::Thm { .. } | ModKind::ThmOmitted { .. } | ModKind::Quot(_)) {
                    return Err(format!("{module}: unsafe flag set on theorem or quotient record"));
                }
                consts.push(ModConst { name, lparams, ty, kind, unsafe_: rec.unsafe_, used_consts: Vec::new() });
            }
            let arena = dec.arena;
            let unexposed_defs = collect_oleap_unexposed_defs(module, art, &consts, &arena)?;
            Ok(DecodedMod { consts, arena, unexposed_defs })
        }
        CachedMod::Olean(img) => {
            let n = img.num_parts();
            let mut part_consts = Vec::with_capacity(n);
            let mut is_module = false;
            for i in 0..n {
                let (im, cs) = img.module_constants(i).map_err(|e| format!("{module} part {i}: {e}"))?;
                if i == n - 1 {
                    is_module = im;
                }
                part_consts.push(cs);
            }
            let mut arena = ModArena::new();
            let mut dec = ModOleanDecoder::new(&img, &mut arena, skip_thm_proofs);
            let last_cs = part_consts[n - 1];
            let last_len = img.array_len(last_cs)?;
            let mut private_consts = Vec::with_capacity(wanted_cis.len());
            for &ci in wanted_cis {
                if (ci as usize) >= last_len {
                    return Err(format!("{module}: const index {ci} out of range"));
                }
                let c = img.array_get(last_cs, ci as usize)?;
                dec.skip_thm_proofs = skip_thm_proofs && !full_proof_cis.is_some_and(|s| s.contains(&ci));
                private_consts.push(dec.constant(c)?);
            }
            dec.skip_thm_proofs = skip_thm_proofs;
            let mut unexposed_defs = Vec::new();
            if n > 1 {
                let priv_names: FxHashSet<u32> = private_consts.iter().map(|c| c.name).collect();
                // Match each constant's proof-inclusion mode in `private_consts` so duplicate
                // theorems promoted via `full_proof_cis` decode with full proofs in shallow parts too.
                let full_proof_names: FxHashSet<u32> = private_consts
                    .iter()
                    .filter(|c| matches!(c.kind, ModKind::Thm { .. }))
                    .map(|c| c.name)
                    .collect();
                let len0 = img.array_len(part_consts[0])?;
                let mut exported_consts = Vec::new();
                for i in 0..len0 {
                    let c = img.array_get(part_consts[0], i)?;
                    let cn = dec.constant_name_only(c)?;
                    if priv_names.contains(&cn) {
                        dec.skip_thm_proofs = skip_thm_proofs && !full_proof_names.contains(&cn);
                        exported_consts.push(dec.constant(c)?);
                    }
                }
                let mut server_consts = Vec::new();
                if n > 2 {
                    let len1 = img.array_len(part_consts[1])?;
                    for i in 0..len1 {
                        let c = img.array_get(part_consts[1], i)?;
                        let cn = dec.constant_name_only(c)?;
                        if priv_names.contains(&cn) {
                            dec.skip_thm_proofs = skip_thm_proofs && !full_proof_names.contains(&cn);
                            server_consts.push(dec.constant(c)?);
                        }
                    }
                }
                dec.skip_thm_proofs = skip_thm_proofs;
                drop(dec);
                let priv_map: FxHashMap<u32, &ModConst> = private_consts.iter().map(|c| (c.name, c)).collect();
                let mut exported_is_axiom: FxHashMap<u32, bool> = FxHashMap::default();
                for ec in &exported_consts {
                    verify_mod_part_constant(&arena, module, "exported", ec, &priv_map)?;
                    exported_is_axiom.insert(ec.name, matches!(ec.kind, ModKind::Axiom));
                }
                for sc in &server_consts {
                    verify_mod_part_constant(&arena, module, "server", sc, &priv_map)?;
                }
                if is_module {
                    for pc in &private_consts {
                        if let ModKind::Def { partial: false, .. } = &pc.kind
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
            Ok(DecodedMod { consts: private_consts, arena, unexposed_defs })
        }
    }
}

fn decode_subset_child(
    module: &str,
    src: &ChildModSource,
    wanted_cis: &[u32],
    skip_thm_proofs: bool,
    full_proof_cis: Option<&FxHashSet<u32>>,
) -> Result<DecodedMod, String> {
    let need_any_full_proof =
        !skip_thm_proofs || full_proof_cis.is_some_and(|set| wanted_cis.iter().any(|ci| set.contains(ci)));
    let opened = match src {
        ChildModSource::Oleap { path, hash } => {
            let mut art = open_regular_artifact(module, path, hash)?;
            if need_any_full_proof && art.is_partial() {
                art = super::partial::whole_artifact(art)
                    .map_err(|e| format!("{module}: complete partial artifact: {e}"))?;
            }
            CachedMod::Oleap(art)
        }
        ChildModSource::Olean(olean) => CachedMod::Olean(SafeOlean::open_owned(olean, true, &STOCK_TOOLCHAIN)?),
    };
    decode_subset_child_from_opened(module, &opened, wanted_cis, skip_thm_proofs, full_proof_cis)
}

fn collect_mod_refs(dm: &DecodedMod, include_own_names: bool, out: &mut Vec<NameKey>) {
    let mut name_ids: FxHashSet<u32> = FxHashSet::default();
    let mut expr_seen = vec![false; dm.arena.exprs.len()];
    let mut stack: Vec<u32> = Vec::with_capacity(256);

    for c in &dm.consts {
        if c.unsafe_ || matches!(c.kind, ModKind::Def { partial: true, .. }) {
            continue;
        }
        if include_own_names {
            name_ids.insert(c.name);
        }
        stack.push(c.ty);
        match &c.kind {
            ModKind::Def { value, .. } | ModKind::Thm { value, .. } | ModKind::Opaque { value, .. } => {
                stack.push(*value);
            }
            ModKind::Ctor { induct, .. } => {
                name_ids.insert(*induct);
            }
            ModKind::Rec { all, rules, .. } => {
                for &a in all {
                    name_ids.insert(a);
                }
                for r in rules {
                    name_ids.insert(r.ctor);
                    stack.push(r.rhs);
                }
            }
            ModKind::Axiom | ModKind::ThmOmitted { .. } | ModKind::Quot(_) | ModKind::Induct { .. } => {}
        }
    }
    while let Some(e) = stack.pop() {
        if expr_seen[e as usize] {
            continue;
        }
        expr_seen[e as usize] = true;
        match &dm.arena.exprs[e as usize] {
            ModExpr::Const(n, _, _) => {
                name_ids.insert(*n);
            }
            ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                stack.push(*f);
                stack.push(*a);
            }
            ModExpr::Let(t, v, b, _, _) => {
                stack.push(*t);
                stack.push(*v);
                stack.push(*b);
            }
            ModExpr::Proj(s, _, inner) => {
                name_ids.insert(*s);
                stack.push(*inner);
            }
            _ => {}
        }
    }
    for nid in name_ids {
        if nid != 0 {
            out.push(name_key_from_arena(&dm.arena, nid));
        }
    }
}

/// Default-mode transitive-cone streaming: scans all imported modules' constant-name indices in parallel
/// (checking file integrity & duplicate non-theorem clashes), decodes targets in full, expands only the
/// transitive cone of imported constants needed by the targets, and streams the cone in topological order.
fn run_decode_child_cone<W: Write>(
    writer: &mut WireWriter<W>,
    topo: &mut [ChildTopoNode],
    skip_import_proofs: bool,
    n_threads: usize,
) -> Result<(), String> {
    let n = topo.len();
    let workers = n_threads.max(1).min(n.max(1));

    // Step 1: take any pre-scanned import indices from discovery, and decode targets + remaining imports in parallel.
    let mut pre_entries: Vec<(usize, Vec<ImportedConstEntry>)> = Vec::new();
    let mut import_indices: Vec<usize> = Vec::new();
    let mut target_indices: Vec<usize> = Vec::new();
    for (i, node) in topo.iter_mut().enumerate() {
        if node.is_target {
            target_indices.push(i);
        } else if let Some(entries) = node.pre_scanned_index.take() {
            pre_entries.push((i, entries));
        } else {
            import_indices.push(i);
        }
    }
    let topo: &[ChildTopoNode] = &*topo;

    let decoded_targets: Mutex<FxHashMap<usize, DecodedMod>> = Mutex::new(FxHashMap::default());
    let import_entries: Mutex<Vec<(usize, Vec<ImportedConstEntry>)>> = Mutex::new(pre_entries);
    let first_err: Mutex<Option<String>> = Mutex::new(None);
    let next_task = AtomicUsize::new(0);
    let total_tasks = target_indices.len() + import_indices.len();

    if total_tasks > 0 {
        std::thread::scope(|s| {
            for _ in 0..workers.min(total_tasks) {
                let next_task = &next_task;
                let target_indices = &target_indices;
                let import_indices = &import_indices;
                let decoded_targets = &decoded_targets;
                let import_entries = &import_entries;
                let first_err = &first_err;
                s.spawn(move || {
                    let mut olean_pool = OleanBufPool::default();
                    loop {
                    if first_err.lock().unwrap().is_some() {
                        break;
                    }
                    let t = next_task.fetch_add(1, Ordering::Relaxed);
                    if t >= total_tasks {
                        break;
                    }
                    if t < target_indices.len() {
                        let i = target_indices[t];
                        let node = &topo[i];
                        match decode_module_child(&node.name, &node.source, false, &mut olean_pool) {
                            Ok(dm) => {
                                decoded_targets.lock().unwrap().insert(i, dm);
                            }
                            Err(e) => {
                                let mut g = first_err.lock().unwrap();
                                if g.is_none() {
                                    *g = Some(e);
                                }
                                break;
                            }
                        }
                    } else {
                        let i = import_indices[t - target_indices.len()];
                        let node = &topo[i];
                        match scan_import_index_child(&node.name, &node.source, &mut olean_pool) {
                            Ok(entries) => {
                                import_entries.lock().unwrap().push((i, entries));
                            }
                            Err(e) => {
                                let mut g = first_err.lock().unwrap();
                                if g.is_none() {
                                    *g = Some(e);
                                }
                                break;
                            }
                        }
                    }
                }
                });
            }
        });
    }
    if let Some(e) = first_err.into_inner().unwrap() {
        return Err(e);
    }

    let mut decoded_targets = decoded_targets.into_inner().unwrap();
    let import_entries = import_entries.into_inner().unwrap();

    // Step 2: build global `name -> [(mod_idx, ci, is_thm)]` and per-module inductive/quot/mutual groups.
    let mut name_to_imports: FxHashMap<NameKey, SmallVec<[(u32, u32, bool); 1]>> = FxHashMap::default();
    let mut mod_groups: FxHashMap<(u32, NameKey), SmallVec<[u32; 4]>> = FxHashMap::default();
    let mut ci_group: FxHashMap<(u32, u32), NameKey> = FxHashMap::default();

    for (mod_idx, entries) in import_entries {
        let m = mod_idx as u32;
        for entry in entries {
            if let Some(gk) = entry.group_key {
                mod_groups.entry((m, gk.clone())).or_default().push(entry.ci);
                ci_group.insert((m, entry.ci), gk);
            }
            name_to_imports.entry(entry.name).or_default().push((m, entry.ci, entry.is_thm));
        }
    }

    // Step 3: seed BFS worklist with target refs, target own names (clash detection), implicit kernel builtins,
    // and any duplicate non-theorem names across imports.
    let mut worklist: VecDeque<NameKey> = VecDeque::new();
    let mut seen_keys: FxHashSet<NameKey> = FxHashSet::default();
    fn push_key(k: NameKey, seen_keys: &mut FxHashSet<NameKey>, worklist: &mut VecDeque<NameKey>) {
        if seen_keys.insert(k.clone()) {
            worklist.push_back(k);
        }
    }

    let mut tmp_refs = Vec::new();
    for dm in decoded_targets.values() {
        tmp_refs.clear();
        collect_mod_refs(dm, true, &mut tmp_refs);
        for k in tmp_refs.drain(..) {
            push_key(k, &mut seen_keys, &mut worklist);
        }
    }
    for builtin in [
        "Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.pow",
        "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
        "Bool", "Bool.true", "Bool.false", "Char", "Char.ofNat", "String", "String.ofList",
        "ByteArray", "ByteArray.mk", "UInt8", "UInt8.ofNat", "UInt8.ofBitVec",
        "BitVec", "BitVec.ofFin", "Fin", "Fin.mk", "Array", "Array.mk",
        "List", "List.nil", "List.cons", "Eq", "Eq.refl", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
        "PUnit", "Unit", "True", "False", "Empty",
    ] {
        push_key(name_key_from_str(builtin), &mut seen_keys, &mut worklist);
    }
    let mut dup_thm_cis_by_mod: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
    for (k, list) in &name_to_imports {
        if list.len() > 1 {
            if list.iter().any(|&(_, _, is_thm)| !is_thm) {
                push_key(k.clone(), &mut seen_keys, &mut worklist);
            } else {
                // Duplicate theorems across modules must keep full proofs so module views can merge them by fingerprint.
                for &(m, ci, _) in list {
                    dup_thm_cis_by_mod.entry(m).or_default().insert(ci);
                }
            }
        }
    }

    // Step 4: iterative BFS cone expansion (batched per round, parallel across touched modules),
    // caching opened handles across rounds and into Step 5 so active modules are opened once.
    let open_cache: Mutex<OpenModCache> = Mutex::new(OpenModCache::default());
    let mut all_wanted: FxHashMap<u32, FxHashSet<u32>> = FxHashMap::default();
    while !worklist.is_empty() {
        let mut round_new: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        while let Some(k) = worklist.pop_front() {
            let Some(list) = name_to_imports.get(&k) else { continue };
            for &(m, ci, _) in list {
                let set = all_wanted.entry(m).or_default();
                if set.insert(ci) {
                    round_new.entry(m).or_default().push(ci);
                    if let Some(gk) = ci_group.get(&(m, ci))
                        && let Some(members) = mod_groups.get(&(m, gk.clone()))
                    {
                        for &mci in members {
                            if set.insert(mci) {
                                round_new.entry(m).or_default().push(mci);
                            }
                        }
                    }
                }
            }
        }
        if round_new.is_empty() {
            break;
        }
        let batch: Vec<(u32, Vec<u32>)> = round_new.into_iter().collect();
        let new_refs: Mutex<Vec<NameKey>> = Mutex::new(Vec::new());
        let batch_err: Mutex<Option<String>> = Mutex::new(None);
        if batch.len() < 4 || workers <= 1 {
            for (m, cis) in batch {
                let node = &topo[m as usize];
                tmp_refs.clear();
                collect_refs_subset_child(
                    m,
                    &node.name,
                    &node.source,
                    &cis,
                    skip_import_proofs,
                    dup_thm_cis_by_mod.get(&m),
                    &open_cache,
                    &mut tmp_refs,
                )?;
                for k in tmp_refs.drain(..) {
                    push_key(k, &mut seen_keys, &mut worklist);
                }
            }
        } else {
            let bnext = AtomicUsize::new(0);
            let b_workers = workers.min(batch.len());
            let dup_ref = &dup_thm_cis_by_mod;
            let open_cache_ref = &open_cache;
            std::thread::scope(|s| {
                for _ in 0..b_workers {
                    let bnext = &bnext;
                    let batch = &batch;
                    let new_refs = &new_refs;
                    let batch_err = &batch_err;
                    s.spawn(move || {
                        let mut local_refs = Vec::new();
                        loop {
                            if batch_err.lock().unwrap().is_some() {
                                break;
                            }
                            let idx = bnext.fetch_add(1, Ordering::Relaxed);
                            if idx >= batch.len() {
                                break;
                            }
                            let (m, ref cis) = batch[idx];
                            let node = &topo[m as usize];
                            if let Err(e) = collect_refs_subset_child(
                                m,
                                &node.name,
                                &node.source,
                                cis,
                                skip_import_proofs,
                                dup_ref.get(&m),
                                open_cache_ref,
                                &mut local_refs,
                            ) {
                                let mut g = batch_err.lock().unwrap();
                                if g.is_none() {
                                    *g = Some(e);
                                }
                                break;
                            }
                        }
                        if !local_refs.is_empty() {
                            new_refs.lock().unwrap().extend(local_refs);
                        }
                    });
                }
            });
            if let Some(e) = batch_err.into_inner().unwrap() {
                return Err(e);
            }
            for k in new_refs.into_inner().unwrap() {
                push_key(k, &mut seen_keys, &mut worklist);
            }
        }
    }

    // Step 5: decode final subsets for touched import modules in parallel (reusing cached handles),
    // then drop the handle cache and stream 0..n in topological order.
    let mut touched_imports: Vec<(u32, Vec<u32>)> = all_wanted
        .into_iter()
        .map(|(m, set)| {
            let mut v: Vec<u32> = set.into_iter().collect();
            v.sort_unstable();
            (m, v)
        })
        .collect();
    touched_imports.sort_unstable_by_key(|&(m, _)| m);

    let decoded_imports: Mutex<FxHashMap<u32, DecodedMod>> = Mutex::new(FxHashMap::default());
    let dec_err: Mutex<Option<String>> = Mutex::new(None);
    if touched_imports.len() < 4 || workers <= 1 {
        let mut map = decoded_imports.lock().unwrap();
        for (m, cis) in &touched_imports {
            let node = &topo[*m as usize];
            let dup = dup_thm_cis_by_mod.get(m);
            let need_full = !skip_import_proofs || dup.is_some_and(|set| cis.iter().any(|ci| set.contains(ci)));
            let opened = open_cached_mod(*m, &node.name, &node.source, need_full, &open_cache)?;
            let dm = decode_subset_child_from_opened(&node.name, &opened, cis, skip_import_proofs, dup)?;
            map.insert(*m, dm);
        }
    } else {
        let inext = AtomicUsize::new(0);
        let i_workers = workers.min(touched_imports.len());
        let dup_ref = &dup_thm_cis_by_mod;
        let open_cache_ref = &open_cache;
        std::thread::scope(|s| {
            for _ in 0..i_workers {
                let inext = &inext;
                let touched = &touched_imports;
                let decoded_imports = &decoded_imports;
                let dec_err = &dec_err;
                s.spawn(move || {
                    loop {
                    if dec_err.lock().unwrap().is_some() {
                        break;
                    }
                    let idx = inext.fetch_add(1, Ordering::Relaxed);
                    if idx >= touched.len() {
                        break;
                    }
                    let (m, ref cis) = touched[idx];
                    let node = &topo[m as usize];
                    let dup = dup_ref.get(&m);
                    let need_full =
                        !skip_import_proofs || dup.is_some_and(|set| cis.iter().any(|ci| set.contains(ci)));
                    let res = open_cached_mod(m, &node.name, &node.source, need_full, open_cache_ref)
                        .and_then(|opened| decode_subset_child_from_opened(&node.name, &opened, cis, skip_import_proofs, dup));
                    match res {
                        Ok(dm) => {
                            decoded_imports.lock().unwrap().insert(m, dm);
                        }
                        Err(e) => {
                            let mut g = dec_err.lock().unwrap();
                            if g.is_none() {
                                *g = Some(e);
                            }
                            break;
                        }
                    }
                }
                });
            }
        });
        if let Some(e) = dec_err.into_inner().unwrap() {
            return Err(e);
        }
    }
    drop(open_cache);
    let mut decoded_imports = decoded_imports.into_inner().unwrap();

    let empty_dm = DecodedMod { consts: Vec::new(), arena: ModArena::new(), unexposed_defs: Vec::new() };
    for i in 0..n {
        if topo[i].is_target {
            let dm = decoded_targets.remove(&i).ok_or_else(|| format!("missing decoded target {i}"))?;
            writer.write_module(i as u32, &dm).map_err(|e| format!("child pipe write: {e}"))?;
        } else if let Some(dm) = decoded_imports.remove(&(i as u32)) {
            writer.write_module(i as u32, &dm).map_err(|e| format!("child pipe write: {e}"))?;
        } else {
            writer.write_module(i as u32, &empty_dm).map_err(|e| format!("child pipe write: {e}"))?;
        }
    }
    Ok(())
}

fn run_decode_child<W: Write>(req: DecodeRequest, writer: &mut WireWriter<W>) -> Result<(), String> {
    let t_disc = Instant::now();
    let mut resolver = ChildResolver::new(&req)?;
    let skip_import_proofs = req.skip_import_thm_proofs && !req.fresh;
    let n_threads = req.decode_threads.unwrap_or_else(|| kernel_threads().get()).max(1);
    let partials = req.sandbox_ro_paths.as_ref().map(|_| Mutex::new(Vec::new()));
    let mut topo = child_discover_topo(
        &mut resolver,
        partials.as_ref(),
        &req.targets,
        req.fresh,
        skip_import_proofs,
        req.report_target_err,
        n_threads,
    )?;
    let discover_ms = t_disc.elapsed().as_millis() as u64;

    if let Some(partials) = partials {
        let mut hashes = partials.into_inner().unwrap();
        hashes.sort_unstable();
        hashes.dedup();
        if !hashes.is_empty() {
            return writer.u8(TAG_PARTIAL)
                .and_then(|()| writer.bytes(bytemuck::cast_slice(&hashes)))
                .and_then(|()| writer.w.flush())
                .map_err(|e| format!("child pipe write: {e}"));
        }
    }
    writer.write_header(resolver.used_release_core, &topo).map_err(|e| format!("child pipe write: {e}"))?;

    let t_dec = Instant::now();
    let n = topo.len();
    let n_imports = topo.iter().filter(|m| !m.is_target).count();

    if skip_import_proofs && n_imports > 0 {
        run_decode_child_cone(writer, &mut topo, true, n_threads)?;
    } else if n <= 2 {
        let mut olean_pool = OleanBufPool::default();
        for (i, node) in topo.iter().enumerate() {
            let skip_proofs = skip_import_proofs && !node.is_target;
            let dm = decode_module_child(&node.name, &node.source, skip_proofs, &mut olean_pool)?;
            writer.write_module(i as u32, &dm).map_err(|e| format!("child pipe write: {e}"))?;
        }
    } else {
        let workers = n_threads.min(n);
        let window = workers.max(4);
        let (tx, rx) = mpsc::sync_channel::<(usize, Result<DecodedMod, String>)>(window);
        let next_idx = AtomicUsize::new(0);
        let want_idx = AtomicUsize::new(0);
        let cancelled = AtomicBool::new(false);

        let stream_res: Result<(), String> = std::thread::scope(|s| {
            for _ in 0..workers {
                let tx = tx.clone();
                let next_idx = &next_idx;
                let want_idx = &want_idx;
                let cancelled = &cancelled;
                let topo_ref = &topo;
                s.spawn(move || {
                    let mut olean_pool = OleanBufPool::default();
                    loop {
                    if cancelled.load(Ordering::Relaxed) {
                        break;
                    }
                    let cur = next_idx.load(Ordering::Relaxed);
                    if cur >= n {
                        break;
                    }
                    if cur >= want_idx.load(Ordering::Acquire) + window {
                        std::thread::sleep(Duration::from_millis(1));
                        continue;
                    }
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    if i >= n {
                        break;
                    }
                    let node = &topo_ref[i];
                    let skip_proofs = skip_import_proofs && !node.is_target;
                    let res = decode_module_child(&node.name, &node.source, skip_proofs, &mut olean_pool);
                    if tx.send((i, res)).is_err() {
                        break;
                    }
                }
                });
            }
            drop(tx);

            let mut pending: BTreeMap<usize, Result<DecodedMod, String>> = BTreeMap::new();
            let mut want = 0usize;
            let mut out_res: Result<(), String> = Ok(());
            for (idx, res) in rx.iter() {
                pending.insert(idx, res);
                while let Some(item) = pending.remove(&want) {
                    match item {
                        Ok(dm) => {
                            if let Err(e) = writer.write_module(want as u32, &dm) {
                                cancelled.store(true, Ordering::Relaxed);
                                out_res = Err(format!("child pipe write: {e}"));
                                break;
                            }
                        }
                        Err(e) => {
                            cancelled.store(true, Ordering::Relaxed);
                            out_res = Err(e);
                            break;
                        }
                    }
                    want += 1;
                    want_idx.store(want, Ordering::Release);
                }
                if out_res.is_err() {
                    break;
                }
            }
            drop(rx);
            out_res
        });
        stream_res?;
    }

    let decode_ms = t_dec.elapsed().as_millis() as u64;
    writer
        .write_eof(n as u32, discover_ms, decode_ms, current_vm_hwm_kib())
        .map_err(|e| format!("child pipe eof: {e}"))?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Parent pipe reader and validation of decoded declarations
// ---------------------------------------------------------------------------

/// Stream indices only. The reader has no kernel handles and never accesses the input.
enum WireDef {
    Str(u32, String),
    Num(u32, u64),
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

impl WireDef {
    fn install(self, input: &mut Input, names: &mut Vec<kt::Name>, levels: &mut Vec<kt::Level>) {
        match self {
            Self::Str(p, s) => names.push(input.str_name(names[p as usize], &s)),
            Self::Num(p, k) => names.push(input.num_name(names[p as usize], BigUint::from(k))),
            Self::Succ(u) => levels.push(input.level(KUniv::Succ(levels[u as usize]))),
            Self::Max(u, v) => levels.push(input.level(KUniv::Max(levels[u as usize], levels[v as usize]))),
            Self::IMax(u, v) => levels.push(input.level(KUniv::IMax(levels[u as usize], levels[v as usize]))),
            Self::Param(n) => levels.push(input.level(KUniv::Param(names[n as usize]))),
        }
    }
}

struct WireReader<R: Read> {
    r: R,
    names: usize,
    levels: usize,
}

impl<R: Read> WireReader<R> {
    fn new(r: R) -> Self {
        // Both replay paths start their handle vectors with the anonymous name and level zero.
        Self { r, names: 1, levels: 1 }
    }
    #[inline]
    fn u8(&mut self) -> Result<u8, String> {
        let mut b = [0u8; 1];
        self.r.read_exact(&mut b).map_err(|e| format!("decoder stream truncated: {e}"))?;
        Ok(b[0])
    }
    #[inline]
    fn u32(&mut self) -> Result<u32, String> {
        let mut b = [0u8; 4];
        self.r.read_exact(&mut b).map_err(|e| format!("decoder stream truncated: {e}"))?;
        Ok(u32::from_le_bytes(b))
    }
    #[inline]
    fn u64(&mut self) -> Result<u64, String> {
        let mut b = [0u8; 8];
        self.r.read_exact(&mut b).map_err(|e| format!("decoder stream truncated: {e}"))?;
        Ok(u64::from_le_bytes(b))
    }
    fn bytes(&mut self) -> Result<Vec<u8>, String> {
        let len = self.u32()? as usize;
        if len > MAX_WIRE_BYTES {
            return Err(format!("decoder stream byte slice too large: {len}"));
        }
        let mut buf = vec![0u8; len];
        self.r.read_exact(&mut buf).map_err(|e| format!("decoder stream truncated: {e}"))?;
        Ok(buf)
    }
    fn str(&mut self) -> Result<String, String> {
        let b = self.bytes()?;
        String::from_utf8(b).map_err(|e| format!("decoder stream invalid UTF-8: {e}"))
    }
    fn checked_name_vec(&mut self, max_names: usize) -> Result<Vec<u32>, String> {
        let n = self.u32()? as usize;
        if n > MAX_WIRE_COUNT {
            return Err(format!("decoder stream name list too large: {n}"));
        }
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let gid = self.u32()?;
            if (gid as usize) >= max_names {
                return Err(format!("decoder stream name gid {gid} out of range {max_names}"));
            }
            out.push(gid);
        }
        Ok(out)
    }

    fn read_header(&mut self, expected_targets: &[String]) -> Result<PipeHeader, String> {
        let tag = self.u8()?;
        if tag == TAG_ERROR {
            return Err(self.str()?);
        }
        if tag != TAG_HEADER {
            return Err(format!("decoder stream expected header tag, got {tag:#x}"));
        }
        let used_release_core = self.u8()? != 0;
        let n_mods = self.u32()? as usize;
        if n_mods > MAX_WIRE_COUNT {
            return Err(format!("decoder stream module count too large: {n_mods}"));
        }
        let expected: FxHashSet<&str> = expected_targets.iter().map(String::as_str).collect();
        let mut seen_names: FxHashSet<String> = FxHashSet::with_capacity_and_hasher(n_mods, Default::default());
        let mut seen_targets: usize = 0;
        let mut mods = Vec::with_capacity(n_mods);
        for i in 0..n_mods {
            let name = self.str()?;
            let is_module = self.u8()? != 0;
            let child_is_target = self.u8()? != 0;
            let is_target = expected.contains(name.as_str());
            if child_is_target != is_target {
                return Err(format!(
                    "decoder stream target mismatch for `{name}`: child reported is_target={child_is_target}, expected {is_target}"
                ));
            }
            if !seen_names.insert(name.clone()) {
                return Err(format!("decoder stream duplicate module `{name}` in header"));
            }
            if is_target {
                seen_targets += 1;
            }
            let n_imps = self.u32()? as usize;
            if n_imps > MAX_WIRE_COUNT {
                return Err(format!("decoder stream import count too large: {n_imps}"));
            }
            let mut imports = Vec::with_capacity(n_imps);
            for _ in 0..n_imps {
                let imp_idx = self.u32()?;
                let flags = self.u8()?;
                if (imp_idx as usize) >= i {
                    return Err(format!("decoder stream non-topological import {imp_idx} >= {i} in {name}"));
                }
                imports.push((imp_idx, flags));
            }
            mods.push(PipeHeaderMod { name, is_module, is_target, imports });
        }
        if seen_targets != expected.len() {
            let missing = expected
                .iter()
                .find(|&&t| !seen_names.contains(t))
                .copied()
                .unwrap_or("unknown");
            return Err(format!("decoder stream omitted requested target `{missing}` from header"));
        }
        Ok(PipeHeader { used_release_core, mods })
    }

    /// Consume stream-global name/level definitions until the next `TAG_MODULE` or `TAG_EOF`.
    fn next_module(
        &mut self,
        input: &mut Input,
        k_names: &mut Vec<kt::Name>,
        k_levels: &mut Vec<kt::Level>,
        expected_mod_idx: u32,
        allow_thm_omitted: bool,
    ) -> Result<StreamEvent, String> {
        self.read_event(expected_mod_idx, allow_thm_omitted, |def| def.install(input, k_names, k_levels))
    }

    fn read_event(
        &mut self,
        expected_mod_idx: u32,
        allow_thm_omitted: bool,
        mut define: impl FnMut(WireDef),
    ) -> Result<StreamEvent, String> {
        loop {
            let tag = self.u8()?;
            match tag {
                TAG_DEF_NAME_STR | TAG_DEF_NAME_NUM => {
                    let pre = self.u32()?;
                    let def = if tag == TAG_DEF_NAME_STR {
                        WireDef::Str(pre, self.str()?)
                    } else {
                        WireDef::Num(pre, self.u64()?)
                    };
                    if pre as usize >= self.names {
                        return Err(format!("decoder stream name parent {pre} out of range"));
                    }
                    define(def);
                    self.names += 1;
                }
                TAG_DEF_LEVEL => {
                    let levels = self.levels;
                    let check = |u: u32| {
                        if (u as usize) < levels { Ok(u) } else { Err(format!("decoder stream level {u} out of range")) }
                    };
                    let def = match self.u8()? {
                        1 => WireDef::Succ(check(self.u32()?)?),
                        tag @ (2 | 3) => {
                            let u = self.u32()?;
                            let v = self.u32()?;
                            let (u, v) = (check(u)?, check(v)?);
                            if tag == 2 { WireDef::Max(u, v) } else { WireDef::IMax(u, v) }
                        }
                        4 => {
                            let n = self.u32()?;
                            if n as usize >= self.names {
                                return Err(format!("decoder stream level param name {n} out of range"));
                            }
                            WireDef::Param(n)
                        }
                        t => return Err(format!("decoder stream invalid level tag {t}")),
                    };
                    define(def);
                    self.levels += 1;
                }
                TAG_MODULE => {
                    let mod_idx = self.u32()?;
                    if mod_idx != expected_mod_idx {
                        return Err(format!("decoder stream expected module {expected_mod_idx}, got {mod_idx}"));
                    }
                    let max_n = self.names;
                    let max_l = self.levels;

                    let pool_len = self.u32()? as usize;
                    if pool_len > MAX_WIRE_COUNT {
                        return Err(format!("decoder stream pool too large: {pool_len}"));
                    }
                    let mut u32_pool = Vec::with_capacity(pool_len);
                    for _ in 0..pool_len {
                        let lid = self.u32()?;
                        if (lid as usize) >= max_l {
                            return Err(format!("decoder stream pool level {lid} out of range {max_l}"));
                        }
                        u32_pool.push(lid);
                    }

                    let exprs_len = self.u32()? as usize;
                    if exprs_len > MAX_WIRE_COUNT {
                        return Err(format!("decoder stream expr count too large: {exprs_len}"));
                    }
                    let mut exprs = Vec::with_capacity(exprs_len);
                    for cur_idx in 0..exprs_len {
                        let etag = self.u8()?;
                        let ex = match etag {
                            0 => ModExpr::BVar(self.u32()?),
                            1 => {
                                let l = self.u32()?;
                                if (l as usize) >= max_l {
                                    return Err(format!("decoder stream Sort level {l} out of range"));
                                }
                                ModExpr::Sort(l)
                            }
                            2 => {
                                let n = self.u32()?;
                                let s = self.u32()?;
                                let len = self.u32()?;
                                if (n as usize) >= max_n {
                                    return Err(format!("decoder stream Const name {n} out of range"));
                                }
                                if (s as usize).checked_add(len as usize).is_none_or(|e| e > pool_len) {
                                    return Err("decoder stream Const level slice out of bounds".into());
                                }
                                ModExpr::Const(n, s, len)
                            }
                            3 => {
                                let f = self.u32()?;
                                let a = self.u32()?;
                                if (f as usize) >= cur_idx || (a as usize) >= cur_idx {
                                    return Err("decoder stream App child out of topological range".into());
                                }
                                ModExpr::App(f, a)
                            }
                            4 => {
                                let t = self.u32()?;
                                let b = self.u32()?;
                                let n = self.u32()?;
                                let bi = self.u8()?;
                                if (t as usize) >= cur_idx || (b as usize) >= cur_idx {
                                    return Err("decoder stream Lam child out of topological range".into());
                                }
                                if (n as usize) >= max_n || bi > 3 {
                                    return Err("decoder stream Lam binder metadata out of range".into());
                                }
                                ModExpr::Lam(t, b, n, bi)
                            }
                            5 => {
                                let t = self.u32()?;
                                let b = self.u32()?;
                                let n = self.u32()?;
                                let bi = self.u8()?;
                                if (t as usize) >= cur_idx || (b as usize) >= cur_idx {
                                    return Err("decoder stream Pi child out of topological range".into());
                                }
                                if (n as usize) >= max_n || bi > 3 {
                                    return Err("decoder stream Pi binder metadata out of range".into());
                                }
                                ModExpr::Pi(t, b, n, bi)
                            }
                            6 => {
                                let t = self.u32()?;
                                let v = self.u32()?;
                                let b = self.u32()?;
                                let n = self.u32()?;
                                let nd = self.u8()? != 0;
                                if (t as usize) >= cur_idx || (v as usize) >= cur_idx || (b as usize) >= cur_idx {
                                    return Err("decoder stream Let child out of topological range".into());
                                }
                                if (n as usize) >= max_n {
                                    return Err("decoder stream Let binder name out of range".into());
                                }
                                ModExpr::Let(t, v, b, n, nd)
                            }
                            7 => ModExpr::Nat(self.u64()?),
                            8 => ModExpr::BigNat(Box::new(BigUint::from_bytes_le(&self.bytes()?))),
                            9 => ModExpr::Str(self.str()?.into()),
                            11 => ModExpr::ByteArray(self.bytes()?.into_boxed_slice()),
                            10 => {
                                let s = self.u32()?;
                                let idx = self.u32()?;
                                let inner = self.u32()?;
                                if (s as usize) >= max_n || (inner as usize) >= cur_idx {
                                    return Err("decoder stream Proj out of topological range".into());
                                }
                                ModExpr::Proj(s, idx, inner)
                            }
                            t => return Err(format!("decoder stream unknown expr tag {t}")),
                        };
                        exprs.push(ex);
                    }

                    let check_expr = |eid: u32| -> Result<u32, String> {
                        if (eid as usize) >= exprs_len {
                            return Err(format!("decoder stream expr {eid} out of range {exprs_len}"));
                        }
                        Ok(eid)
                    };

                    let consts_len = self.u32()? as usize;
                    if consts_len > MAX_WIRE_COUNT {
                        return Err(format!("decoder stream const count too large: {consts_len}"));
                    }
                    let mut consts = Vec::with_capacity(consts_len);
                    for _ in 0..consts_len {
                        let name = self.u32()?;
                        if (name as usize) >= max_n {
                            return Err(format!("decoder stream const name {name} out of range"));
                        }
                        let lparams = self.checked_name_vec(max_n)?;
                        let ty = check_expr(self.u32()?)?;
                        let unsafe_ = self.u8()? != 0;
                        let ktag = self.u8()?;
                        if unsafe_ && matches!(ktag, 2 | 3 | 5) {
                            return Err("decoder stream: unsafe flag set on theorem or quotient".into());
                        }
                        let kind = match ktag {
                            0 => ModKind::Axiom,
                            1 => {
                                let value = check_expr(self.u32()?)?;
                                let htag = self.u8()?;
                                let hn = self.u32()?;
                                let hints = match htag {
                                    0 => Hints::Opaque,
                                    1 => Hints::Abbrev,
                                    2 => Hints::Regular(hn),
                                    t => return Err(format!("decoder stream invalid hints tag {t}")),
                                };
                                let partial = self.u8()? != 0;
                                let all = self.checked_name_vec(max_n)?;
                                ModKind::Def { value, hints, all, partial }
                            }
                            2 => {
                                let value = check_expr(self.u32()?)?;
                                let all = self.checked_name_vec(max_n)?;
                                ModKind::Thm { value, all }
                            }
                            3 => {
                                if !allow_thm_omitted {
                                    return Err("decoder stream attempted to omit a required theorem proof".into());
                                }
                                let all = self.checked_name_vec(max_n)?;
                                ModKind::ThmOmitted { all }
                            }
                            4 => {
                                let value = check_expr(self.u32()?)?;
                                let all = self.checked_name_vec(max_n)?;
                                ModKind::Opaque { value, all }
                            }
                            5 => {
                                let q = self.u8()?;
                                if q > 3 {
                                    return Err(format!("decoder stream invalid quotient kind {q}"));
                                }
                                ModKind::Quot(q)
                            }
                            6 => {
                                let nparams = self.u32()?;
                                let nindices = self.u32()?;
                                let nnested = self.u32()?;
                                let is_rec = self.u8()? != 0;
                                let flag_bits = self.u8()?;
                                if (flag_bits & !0x1f) != 0 {
                                    return Err(format!("decoder stream invalid inductive flags {flag_bits:#x}"));
                                }
                                let flags = InductFlags::from_bits(flag_bits);
                                let all = self.checked_name_vec(max_n)?;
                                let ctors = self.checked_name_vec(max_n)?;
                                ModKind::Induct { nparams, nindices, all, ctors, is_rec, flags, nnested }
                            }
                            7 => {
                                let induct = self.u32()?;
                                if (induct as usize) >= max_n {
                                    return Err("decoder stream ctor induct out of range".into());
                                }
                                let cidx = self.u32()?;
                                let nparams = self.u32()?;
                                let nfields = self.u32()?;
                                ModKind::Ctor { induct, cidx, nparams, nfields }
                            }
                            8 => {
                                let nparams = self.u32()?;
                                let nindices = self.u32()?;
                                let nmotives = self.u32()?;
                                let nminors = self.u32()?;
                                let k = self.u8()? != 0;
                                let all = self.checked_name_vec(max_n)?;
                                let nrules = self.u32()? as usize;
                                if nrules > MAX_WIRE_COUNT {
                                    return Err("decoder stream too many rec rules".into());
                                }
                                let mut rules = Vec::with_capacity(nrules);
                                for _ in 0..nrules {
                                    let ctor = self.u32()?;
                                    if (ctor as usize) >= max_n {
                                        return Err("decoder stream rec rule ctor out of range".into());
                                    }
                                    let nfields = self.u32()?;
                                    let rhs = check_expr(self.u32()?)?;
                                    rules.push(ModRecRule { ctor, nfields, rhs });
                                }
                                ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
                            }
                            t => return Err(format!("decoder stream unknown const kind {t}")),
                        };
                        consts.push(ModConst { name, lparams, ty, kind, unsafe_, used_consts: Vec::new() });
                    }
                    let unexposed_defs = self.checked_name_vec(max_n)?;
                    return Ok(StreamEvent::Module(PipeMod { exprs, u32_pool, consts, unexposed_defs }));
                }
                TAG_ERROR => return Err(self.str()?),
                TAG_EOF => {
                    let n_mods = self.u32()?;
                    let discover_ms = self.u64()?;
                    let decode_ms = self.u64()?;
                    let child_rss_kib = self.u64()?;
                    return Ok(StreamEvent::Eof { n_mods, discover_ms, decode_ms, child_rss_kib });
                }
                other => return Err(format!("decoder stream unexpected tag {other:#x}")),
            }
        }
    }
}

enum StreamEvent {
    Module(PipeMod),
    Eof { n_mods: u32, discover_ms: u64, decode_ms: u64, child_rss_kib: u64 },
}

struct LiteralSupportKNames {
    nat: [kt::Name; 3],
    byte_array: [kt::Name; 12],
    string: [kt::Name; 16],
}

impl LiteralSupportKNames {
    fn new(input: &mut Input) -> Self {
        let nat = super::leanchecker::NAT_LITERAL_SUPPORT_NAMES.map(|s| intern_dotted_kname(input, s));
        let byte_array = super::leanchecker::BYTE_ARRAY_LITERAL_SUPPORT_NAMES.map(|s| intern_dotted_kname(input, s));
        let string = super::leanchecker::STRING_LITERAL_SUPPORT_NAMES.map(|s| intern_dotted_kname(input, s));
        Self { nat, byte_array, string }
    }
}

/// Compute `used_consts` in the clean parent from the received expressions (zero trust in child).
/// Records only intra-module dependencies plus any external constant that fails the closed-world
/// import visibility check, pruning subtrees with neither in O(1) using topological expr order.
fn compute_pipe_used_consts(
    pm: &mut PipeMod,
    k_names: &[kt::Name],
    owners: &FlatOwners,
    trans_imports: &ModBitSet,
    lit_support: &LiteralSupportKNames,
) {
    let mut local_safe: FxHashSet<u32> =
        FxHashSet::with_capacity_and_hasher(pm.consts.len(), Default::default());
    let mut local_nat: SmallVec<[u32; 3]> = SmallVec::new();
    let mut local_ba: SmallVec<[u32; 12]> = SmallVec::new();
    let mut local_str: SmallVec<[u32; 16]> = SmallVec::new();
    for c in &pm.consts {
        if !c.unsafe_ && !matches!(c.kind, ModKind::Def { partial: true, .. }) {
            local_safe.insert(c.name);
            let kn = k_names[c.name as usize];
            if lit_support.nat.contains(&kn) {
                local_nat.push(c.name);
            }
            if lit_support.byte_array.contains(&kn) {
                local_ba.push(c.name);
            }
            if lit_support.string.contains(&kn) {
                local_str.push(c.name);
            }
        }
    }

    let mut ext_ok: FxHashSet<u32> = FxHashSet::default();
    let mut is_interesting_name = |gid: u32| -> bool {
        if local_safe.contains(&gid) {
            return true;
        }
        if ext_ok.contains(&gid) {
            return false;
        }
        if owners.visible_in(k_names[gid as usize], trans_imports) {
            ext_ok.insert(gid);
            false
        } else {
            true
        }
    };

    // Single forward pass (wire order guarantees child < parent).
    let mut interesting = vec![false; pm.exprs.len()];
    for (i, ex) in pm.exprs.iter().enumerate() {
        interesting[i] = match ex {
            ModExpr::Const(n, _, _) => is_interesting_name(*n),
            ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                interesting[*f as usize] || interesting[*a as usize]
            }
            ModExpr::Let(t, v, b, _, _) => {
                interesting[*t as usize] || interesting[*v as usize] || interesting[*b as usize]
            }
            ModExpr::Proj(s, _, inner) => interesting[*inner as usize] || is_interesting_name(*s),
            ModExpr::Nat(_) | ModExpr::BigNat(_) => !local_nat.is_empty(),
            ModExpr::ByteArray(_) => !local_ba.is_empty(),
            ModExpr::Str(_) => !local_str.is_empty(),
            _ => false,
        };
    }

    let mut expr_epoch = vec![0u32; pm.exprs.len()];
    let mut seen_names: FxHashSet<u32> = FxHashSet::default();
    let mut stack: Vec<u32> = Vec::with_capacity(128);
    let mut epoch = 0u32;

    for c in pm.consts.iter_mut() {
        if c.unsafe_ || matches!(c.kind, ModKind::Def { partial: true, .. }) {
            continue;
        }
        epoch += 1;
        stack.clear();
        seen_names.clear();
        let mut out = Vec::new();
        let mut push_n = |n: u32| {
            if is_interesting_name(n) && seen_names.insert(n) {
                out.push(n);
            }
        };
        if interesting[c.ty as usize] {
            stack.push(c.ty);
        }
        match &c.kind {
            ModKind::Def { value, .. } | ModKind::Thm { value, .. } | ModKind::Opaque { value, .. } => {
                if interesting[*value as usize] {
                    stack.push(*value);
                }
            }
            ModKind::Ctor { induct, .. } => push_n(*induct),
            ModKind::Rec { all, rules, .. } => {
                for &a in all {
                    push_n(a);
                }
                for r in rules {
                    push_n(r.ctor);
                    if interesting[r.rhs as usize] {
                        stack.push(r.rhs);
                    }
                }
            }
            ModKind::Axiom | ModKind::ThmOmitted { .. } | ModKind::Quot(_) | ModKind::Induct { .. } => {}
        }
        while let Some(e) = stack.pop() {
            if !interesting[e as usize] || expr_epoch[e as usize] == epoch {
                continue;
            }
            expr_epoch[e as usize] = epoch;
            match &pm.exprs[e as usize] {
                ModExpr::Const(n, _, _) => push_n(*n),
                ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                    if interesting[*f as usize] {
                        stack.push(*f);
                    }
                    if interesting[*a as usize] {
                        stack.push(*a);
                    }
                }
                ModExpr::Let(t, v, b, _, _) => {
                    if interesting[*t as usize] {
                        stack.push(*t);
                    }
                    if interesting[*v as usize] {
                        stack.push(*v);
                    }
                    if interesting[*b as usize] {
                        stack.push(*b);
                    }
                }
                ModExpr::Proj(s, _, inner) => {
                    push_n(*s);
                    if interesting[*inner as usize] {
                        stack.push(*inner);
                    }
                }
                ModExpr::Nat(_) | ModExpr::BigNat(_) => {
                    for &n in &local_nat {
                        if n != c.name {
                            push_n(n);
                        }
                    }
                }
                ModExpr::ByteArray(_) => {
                    for &n in &local_ba {
                        if n != c.name {
                            push_n(n);
                        }
                    }
                }
                ModExpr::Str(_) => {
                    for &n in &local_str {
                        if n != c.name {
                            push_n(n);
                        }
                    }
                }
                _ => {}
            }
        }
        c.used_consts = out;
    }
}

// ---------------------------------------------------------------------------
// Parent-side translation (`PipeMod` -> `leap_kernel::parse::Input`) & post-checks
// ---------------------------------------------------------------------------

fn make_small_nats() -> Vec<Arc<BigUint>> {
    (0u64..256).map(|n| Arc::new(BigUint::from(n))).collect()
}

/// Common nodes shared by multiple module frames. Keys
/// contain kernel handles, never frame-local wire indices. Only flat fresh
/// replay retains them across modules. Duplicate-proof checkpoints start
/// after translation and never populate this table.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum NodeKey {
    Bound(u32),
    Sort(kt::Level),
    Constant(kt::Name),
    Instance(kt::Name, kt::Level),
    App(kt::Expr, kt::Expr),
    Lam(kt::Expr, kt::Expr, kt::Name, u8),
    Pi(kt::Expr, kt::Expr, kt::Name, u8),
}

#[derive(Default)]
enum NodeBuilder {
    #[default]
    Intern,
    Append(Box<[Option<(NodeKey, kt::Expr)>]>),
}

impl NodeBuilder {
    fn build(&mut self, input: &mut Input, node: KNode) -> kt::Expr {
        use std::hash::BuildHasher;
        let Self::Append(slots) = self else { return input.node(node) };
        let key = match &node {
            KNode::Bound(i) => NodeKey::Bound(*i),
            KNode::Sort(l) => NodeKey::Sort(*l),
            KNode::Const(n, us) if us.is_empty() => NodeKey::Constant(*n),
            KNode::Const(n, us) if us.len() == 1 => NodeKey::Instance(*n, us[0]),
            KNode::App(f, a) => NodeKey::App(*f, *a),
            KNode::Lam(t, b, name, bi) => NodeKey::Lam(*t, *b, *name, *bi),
            KNode::Pi(t, b, name, bi) => NodeKey::Pi(*t, *b, *name, *bi),
            _ => return input.node(node),
        };
        let index = rustc_hash::FxBuildHasher.hash_one(key) as usize % slots.len();
        let slot = &mut slots[index];
        if let Some((old, expr)) = *slot
            && old == key
        {
            return expr;
        }
        let expr = input.node(node);
        *slot = Some((key, expr));
        expr
    }
}

/// Translation caches scoped to one live `Input`. Nonempty universe arguments are
/// stored inside `KNode::Const(0, args)` because `UniverseArgs` is crate-private in `leap_kernel`.
#[derive(Default)]
struct TranslationCache {
    nodes: NodeBuilder,
    single: FxHashMap<kt::Level, KNode>,
    multi: FxHashMap<SmallVec<[kt::Level; 4]>, KNode>,
}

impl TranslationCache {
    #[inline]
    fn get_one(&mut self, kn: kt::Name, kl: kt::Level) -> KNode {
        let entry = self.single.entry(kl).or_insert_with(|| KNode::Const(0, kt::universe_args(&[kl])));
        match entry {
            KNode::Const(_, u) => KNode::Const(kn, u.clone()),
            _ => unreachable!(),
        }
    }

    #[inline]
    fn get_slice(&mut self, kn: kt::Name, ls: &[kt::Level]) -> KNode {
        if let Some(KNode::Const(_, u)) = self.multi.get(ls) {
            return KNode::Const(kn, u.clone());
        }
        let u = kt::universe_args(ls);
        let res = KNode::Const(kn, u.clone());
        self.multi.insert(SmallVec::from_slice(ls), KNode::Const(0, u));
        res
    }
}

struct PipeTranslator<'a> {
    pm: &'a PipeMod,
    k_names: &'a [kt::Name],
    k_levels: &'a [kt::Level],
    small_nats: &'a [Arc<BigUint>],
    cache: &'a mut TranslationCache,
    in_view: bool,
    k_exprs: Vec<kt::Expr>,
    stack: Vec<(u32, bool)>,
    lv_buf: SmallVec<[kt::Level; 8]>,
}

impl<'a> PipeTranslator<'a> {
    fn new(
        pm: &'a PipeMod,
        k_names: &'a [kt::Name],
        k_levels: &'a [kt::Level],
        small_nats: &'a [Arc<BigUint>],
        cache: &'a mut TranslationCache,
        in_view: bool,
    ) -> Self {
        Self {
            pm,
            k_names,
            k_levels,
            small_nats,
            cache,
            in_view,
            k_exprs: vec![u32::MAX; pm.exprs.len()],
            stack: Vec::with_capacity(256),
            lv_buf: SmallVec::new(),
        }
    }

    #[inline(always)]
    fn name(&self, gid: u32) -> kt::Name {
        self.k_names[gid as usize]
    }

    fn expr(&mut self, input: &mut Input, root: u32) -> kt::Expr {
        let cached = self.k_exprs[root as usize];
        if cached != u32::MAX {
            return cached;
        }
        self.stack.clear();
        self.stack.push((root, false));
        while let Some((id, exp)) = self.stack.pop() {
            if self.k_exprs[id as usize] != u32::MAX {
                continue;
            }
            if !exp {
                match &self.pm.exprs[id as usize] {
                    ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                        self.stack.push((id, true));
                        if self.k_exprs[*a as usize] == u32::MAX {
                            self.stack.push((*a, false));
                        }
                        if self.k_exprs[*f as usize] == u32::MAX {
                            self.stack.push((*f, false));
                        }
                        continue;
                    }
                    ModExpr::Let(t, v, b, _, _) => {
                        self.stack.push((id, true));
                        if self.k_exprs[*b as usize] == u32::MAX {
                            self.stack.push((*b, false));
                        }
                        if self.k_exprs[*v as usize] == u32::MAX {
                            self.stack.push((*v, false));
                        }
                        if self.k_exprs[*t as usize] == u32::MAX {
                            self.stack.push((*t, false));
                        }
                        continue;
                    }
                    ModExpr::Proj(_, _, inner) => {
                        if self.k_exprs[*inner as usize] == u32::MAX {
                            self.stack.push((id, true));
                            self.stack.push((*inner, false));
                            continue;
                        }
                    }
                    _ => {}
                }
            }
            let node = match &self.pm.exprs[id as usize] {
                ModExpr::BVar(i) => KNode::Bound(*i),
                ModExpr::Sort(l) => KNode::Sort(self.k_levels[*l as usize]),
                ModExpr::Const(n, start, len) => {
                    let raw_kn = self.k_names[*n as usize];
                    let kn = if self.in_view { input.visible_constant(raw_kn) } else { raw_kn };
                    if *len == 0 {
                        KNode::Const(kn, kt::universe_args(&[]))
                    } else if *len == 1 {
                        let kl = self.k_levels[self.pm.u32_pool[*start as usize] as usize];
                        self.cache.get_one(kn, kl)
                    } else {
                        self.lv_buf.clear();
                        for idx in *start..(*start + *len) {
                            self.lv_buf.push(self.k_levels[self.pm.u32_pool[idx as usize] as usize]);
                        }
                        self.cache.get_slice(kn, &self.lv_buf)
                    }
                }
                ModExpr::App(f, a) => KNode::App(self.k_exprs[*f as usize], self.k_exprs[*a as usize]),
                ModExpr::Lam(t, b, n, bi) => {
                    KNode::Lam(self.k_exprs[*t as usize], self.k_exprs[*b as usize], self.k_names[*n as usize], *bi)
                }
                ModExpr::Pi(t, b, n, bi) => {
                    KNode::Pi(self.k_exprs[*t as usize], self.k_exprs[*b as usize], self.k_names[*n as usize], *bi)
                }
                ModExpr::Let(t, v, b, n, nd) => {
                    KNode::Let(
                        self.k_exprs[*t as usize],
                        self.k_exprs[*v as usize],
                        self.k_exprs[*b as usize],
                        self.k_names[*n as usize],
                        *nd,
                    )
                }
                ModExpr::Nat(n) => {
                    if let Some(cached_nat) = self.small_nats.get(*n as usize) {
                        KNode::Nat(Arc::clone(cached_nat))
                    } else {
                        KNode::Nat(Arc::new(BigUint::from(*n)))
                    }
                }
                ModExpr::BigNat(b) => KNode::Nat(Arc::new((**b).clone())),
                ModExpr::Str(s) => KNode::Str(Arc::new(s.to_string())),
                ModExpr::ByteArray(bs) => KNode::ByteArray(Arc::new(bs.to_vec())),
                ModExpr::Proj(s, i, inner) => {
                    let raw_kn = self.k_names[*s as usize];
                    let kn = if self.in_view { input.visible_constant(raw_kn) } else { raw_kn };
                    KNode::Proj(kn, *i, self.k_exprs[*inner as usize])
                }
            };
            self.k_exprs[id as usize] = self.cache.nodes.build(input, node);
        }
        self.k_exprs[root as usize]
    }

    fn make_sig(&mut self, input: &mut Input, c: &ModConst) -> Signature {
        let disp = self.name(c.name);
        let name = if self.in_view { input.declaration_name(disp) } else { disp };
        let params: Vec<kt::Name> = c.lparams.iter().map(|&p| self.name(p)).collect();
        let ty = self.expr(input, c.ty);
        Signature { name, params, ty }
    }
}

fn kernel_hints(h: &Hints) -> KHints {
    match h {
        Hints::Opaque => KHints::Opaque,
        Hints::Abbrev => KHints::Abbrev,
        Hints::Regular(n) => KHints::Regular(*n),
    }
}

fn klevel_eq_in(input: &Input, a: kt::Level, b: kt::Level) -> bool {
    if a == b {
        return true;
    }
    match (input.get_level(a), input.get_level(b)) {
        (KUniv::Zero, KUniv::Zero) => true,
        (KUniv::Succ(x), KUniv::Succ(y)) => klevel_eq_in(input, x, y),
        (KUniv::Max(x1, y1), KUniv::Max(x2, y2)) | (KUniv::IMax(x1, y1), KUniv::IMax(x2, y2)) => {
            klevel_eq_in(input, x1, x2) && klevel_eq_in(input, y1, y2)
        }
        (KUniv::Param(n1), KUniv::Param(n2)) => n1 == n2,
        _ => false,
    }
}

fn kexpr_eq_in(input: &mut Input, a: kt::Expr, b: kt::Expr) -> bool {
    if a == b {
        return true;
    }
    let mut stack = vec![(a, b)];
    let mut seen: FxHashSet<(kt::Expr, kt::Expr)> = FxHashSet::default();
    while let Some((x, y)) = stack.pop() {
        if x == y || !seen.insert((x, y)) {
            continue;
        }
        match (input.get_node(x).clone(), input.get_node(y).clone()) {
            (KNode::Bound(i), KNode::Bound(j)) if i == j => {}
            (KNode::Sort(l1), KNode::Sort(l2)) if klevel_eq_in(input, l1, l2) => {}
            (KNode::Const(n1, u1), KNode::Const(n2, u2))
                if kname_eq_in(input, n1, n2)
                    && u1.len() == u2.len()
                    && u1.iter().zip(u2.iter()).all(|(&l1, &l2)| klevel_eq_in(input, l1, l2)) => {}
            (KNode::App(f1, a1), KNode::App(f2, a2))
            | (KNode::Lam(f1, a1, _, _), KNode::Lam(f2, a2, _, _))
            | (KNode::Pi(f1, a1, _, _), KNode::Pi(f2, a2, _, _)) => {
                stack.push((f1, f2));
                stack.push((a1, a2));
            }
            (KNode::Let(t1, v1, b1, _, nd1), KNode::Let(t2, v2, b2, _, nd2)) if nd1 == nd2 => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            (KNode::Nat(n1), KNode::Nat(n2)) if n1 == n2 => {}
            (KNode::Str(s1), KNode::Str(s2)) if s1 == s2 => {}
            (KNode::ByteArray(b1), KNode::ByteArray(b2)) if b1 == b2 => {}
            (KNode::Proj(s1, i1, e1), KNode::Proj(s2, i2, e2))
                if kname_eq_in(input, s1, s2) && i1 == i2 =>
            {
                stack.push((e1, e2));
            }
            _ => return false,
        }
    }
    true
}

fn kname_eq_in(input: &mut Input, a: kt::Name, b: kt::Name) -> bool {
    if a == b {
        return true;
    }
    input.display_name(a) == input.display_name(b)
}

fn kparams_eq_in(_input: &mut Input, a: &[kt::Name], b: &[kt::Name]) -> bool {
    a == b
}

fn declare_canonical_quotient_k(input: &mut Input) -> Result<(), String> {
    let u = input.str_name(0, "u");
    let v = input.str_name(0, "v");
    let lu = input.level(KUniv::Param(u));
    let lv = input.level(KUniv::Param(v));
    let zero = input.level(KUniv::Zero);
    let one = input.level(KUniv::Succ(zero));
    let max_1_u = input.level(KUniv::Max(one, lu));
    let prop = input.node(KNode::Sort(zero));
    let sort_u = input.node(KNode::Sort(lu));
    let sort_max_1_u = input.node(KNode::Sort(max_1_u));
    let sort_v = input.node(KNode::Sort(lv));

    let b0 = input.node(KNode::Bound(0));
    let b1 = input.node(KNode::Bound(1));
    let b2 = input.node(KNode::Bound(2));
    let b3 = input.node(KNode::Bound(3));
    let b4 = input.node(KNode::Bound(4));

    let eq_raw = input.str_name(0, "Eq");
    let eq_n = input.visible_constant(eq_raw);
    let quot_raw = input.str_name(0, "Quot");
    let quot_mk_raw = input.str_name(quot_raw, "mk");
    let quot_lift_raw = input.str_name(quot_raw, "lift");
    let quot_ind_raw = input.str_name(quot_raw, "ind");

    let quot_n = input.declaration_name(quot_raw);
    let quot_mk_n = input.declaration_name(quot_mk_raw);
    let quot_lift_n = input.declaration_name(quot_lift_raw);
    let quot_ind_n = input.declaration_name(quot_ind_raw);

    let quot_u = input.node(KNode::Const(quot_n, kt::universe_args(&[lu])));
    let quot_mk_u = input.node(KNode::Const(quot_mk_n, kt::universe_args(&[lu])));
    let eq_v = input.node(KNode::Const(eq_n, kt::universe_args(&[lv])));

    let rel_ty_a0 = {
        let inner = input.node(KNode::pi(b1, prop));
        input.node(KNode::pi(b0, inner))
    };
    let quot_ty = {
        let p1 = input.node(KNode::pi(rel_ty_a0, sort_max_1_u));
        input.node(KNode::pi(sort_u, p1))
    };
    let quot_mk_ty = {
        let q_a_r = {
            let qa = input.node(KNode::App(quot_u, b2));
            input.node(KNode::App(qa, b1))
        };
        let p2 = input.node(KNode::pi(b1, q_a_r));
        let p1 = input.node(KNode::pi(rel_ty_a0, p2));
        input.node(KNode::pi(sort_u, p1))
    };
    let quot_lift_ty = {
        let f_ty = input.node(KNode::pi(b2, b1));
        let f_a = input.node(KNode::App(b3, b2));
        let f_b = input.node(KNode::App(b3, b1));
        let eq_fa_fb = {
            let e1 = input.node(KNode::App(eq_v, b4));
            let e2 = input.node(KNode::App(e1, f_a));
            input.node(KNode::App(e2, f_b))
        };
        let r_a_b = {
            let ra = input.node(KNode::App(b4, b1));
            input.node(KNode::App(ra, b0))
        };
        let h_body = input.node(KNode::pi(r_a_b, eq_fa_fb));
        let h_b = input.node(KNode::pi(b4, h_body));
        let h_ty = input.node(KNode::pi(b3, h_b));
        let q_a_r = {
            let qa = input.node(KNode::App(quot_u, b4));
            input.node(KNode::App(qa, b3))
        };
        let res = input.node(KNode::pi(q_a_r, b3));
        let p4 = input.node(KNode::pi(h_ty, res));
        let p3 = input.node(KNode::pi(f_ty, p4));
        let p2 = input.node(KNode::pi(sort_v, p3));
        let p1 = input.node(KNode::pi(rel_ty_a0, p2));
        input.node(KNode::pi(sort_u, p1))
    };
    let quot_ind_ty = {
        let q_a_r_2 = {
            let qa = input.node(KNode::App(quot_u, b1));
            input.node(KNode::App(qa, b0))
        };
        let beta_ty = input.node(KNode::pi(q_a_r_2, prop));
        let mk_a = {
            let m1 = input.node(KNode::App(quot_mk_u, b3));
            let m2 = input.node(KNode::App(m1, b2));
            input.node(KNode::App(m2, b0))
        };
        let b_mk_a = input.node(KNode::App(b1, mk_a));
        let h_ty = input.node(KNode::pi(b2, b_mk_a));
        let q_a_r_4 = {
            let qa = input.node(KNode::App(quot_u, b3));
            input.node(KNode::App(qa, b2))
        };
        let b_q = input.node(KNode::App(b2, b0));
        let res = input.node(KNode::pi(q_a_r_4, b_q));
        let p3 = input.node(KNode::pi(h_ty, res));
        let p2 = input.node(KNode::pi(beta_ty, p3));
        let p1 = input.node(KNode::pi(rel_ty_a0, p2));
        input.node(KNode::pi(sort_u, p1))
    };

    for (name, params, ty, kind) in [
        (quot_n, vec![u], quot_ty, QuotientKind::Type),
        (quot_mk_n, vec![u], quot_mk_ty, QuotientKind::Constructor),
        (quot_lift_n, vec![u, v], quot_lift_ty, QuotientKind::Lift),
        (quot_ind_n, vec![u], quot_ind_ty, QuotientKind::Induction),
    ] {
        input
            .declare(Declaration::Quotient { signature: Signature { name, params, ty }, kind })
            .map_err(|e| e.to_string())?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Post-flush verification records
// ---------------------------------------------------------------------------

struct PostInduct {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    nparams: u32,
    nindices: u32,
    all: Vec<kt::Name>,
    ctors: Vec<kt::Name>,
    is_rec: bool,
    flags: InductFlags,
    nnested: u32,
}

struct PostCtor {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    induct: kt::Name,
    cidx: u32,
    nparams: u32,
    nfields: u32,
}

struct PostRecRule {
    ctor: kt::Name,
    nfields: u32,
    rhs: kt::Expr,
}

struct PostRec {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    all: Vec<kt::Name>,
    nparams: u32,
    nindices: u32,
    nmotives: u32,
    nminors: u32,
    rules: Vec<PostRecRule>,
    k: bool,
}

struct PostQuot {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    unsafe_: bool,
    kind: u8,
}

struct DupThmProof {
    name: kt::Name,
    lparams: Vec<kt::Name>,
    ty: kt::Expr,
    val: kt::Expr,
}

#[derive(Default)]
struct PostChecks {
    inducts: Vec<PostInduct>,
    ctors: Vec<PostCtor>,
    recs: Vec<PostRec>,
    quots: Vec<PostQuot>,
    dup_thm_proofs: Vec<DupThmProof>,
    all_const_names: FxHashSet<kt::Name>,
}

fn verify_post_checks(input: &mut Input, post: &PostChecks) -> Result<(), String> {
    let ctor_names: FxHashSet<kt::Name> = post.ctors.iter().map(|c| c.name).collect();
    let rec_names: FxHashSet<kt::Name> = post.recs.iter().map(|r| r.name).collect();
    let mut expected_rec_all: FxHashMap<kt::Name, Vec<kt::Name>> = FxHashMap::default();

    for ind in &post.inducts {
        let dname = input.name_text(ind.name).to_string();
        let vis = input.visible_constant(ind.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such inductive {dname}"));
        };
        let KKind::Inductive {
            params, indices, ctors: kctors, recursive, nested, all: kall,
            is_impredicative, is_k, has_projections, has_eta, has_large_elim, ..
        } = &kdecl.kind
        else {
            return Err(format!("Invalid inductive {dname}"));
        };
        let kflags = InductFlags {
            is_impredicative: *is_impredicative,
            is_k: *is_k,
            has_projections: *has_projections,
            has_eta: *has_eta,
            has_large_elim: *has_large_elim,
        };
        let all_match = kall.len() == ind.all.len()
            && kall.iter().zip(&ind.all).all(|(&kn, &sn)| kname_eq_in(input, sn, kn));
        let ctors_match = kctors.len() == ind.ctors.len()
            && kctors.iter().zip(&ind.ctors).all(|(&kn, &sn)| kname_eq_in(input, sn, kn));
        let ok = kparams_eq_in(input, &ind.lparams, &kdecl.params)
            && kexpr_eq_in(input, ind.ty, kdecl.ty)
            && kdecl.unsafe_ == ind.unsafe_
            && *params == ind.nparams as usize
            && *indices == ind.nindices as usize
            && *recursive == ind.is_rec
            && kflags == ind.flags
            && *nested == ind.nnested as usize
            && all_match
            && ctors_match;
        if !ok {
            return Err(format!("Invalid inductive {dname}"));
        }
        for &cn in &ind.ctors {
            if !ctor_names.contains(&cn) {
                return Err(format!("No such constructor {}", input.name_text(cn)));
            }
        }
        let rec_name = input.str_name(ind.name, "rec");
        let rec_vis = input.visible_constant(rec_name);
        if input.get_decl(rec_vis).is_ok() {
            expected_rec_all.insert(rec_name, ind.all.clone());
            if !rec_names.contains(&rec_name) && !post.all_const_names.contains(&rec_name) {
                return Err(format!("No such recursor {}", input.name_text(rec_name)));
            }
        }
        if *nested > 0 && ind.all.first() == Some(&ind.name) {
            for i in 1..=*nested {
                let nrec = input.str_name(ind.name, &format!("rec_{i}"));
                let nrec_vis = input.visible_constant(nrec);
                if input.get_decl(nrec_vis).is_ok() {
                    expected_rec_all.insert(nrec, ind.all.clone());
                    if !rec_names.contains(&nrec) && !post.all_const_names.contains(&nrec) {
                        return Err(format!("No such recursor {}", input.name_text(nrec)));
                    }
                }
            }
        }
    }

    for c in &post.ctors {
        let dname = input.name_text(c.name).to_string();
        let vis = input.visible_constant(c.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such constructor {dname}"));
        };
        let KKind::Constructor { induct: kinduct, params, fields } = &kdecl.kind else {
            return Err(format!("No such constructor {dname}"));
        };
        let kth_ctor = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
            KKind::Inductive { ctors: kctors, .. } => kctors.get(c.cidx as usize).copied(),
            _ => None,
        });
        let cidx_ok = kth_ctor.is_some_and(|kn| kname_eq_in(input, c.name, kn));
        let ok = kparams_eq_in(input, &c.lparams, &kdecl.params)
            && kexpr_eq_in(input, c.ty, kdecl.ty)
            && kdecl.unsafe_ == c.unsafe_
            && kname_eq_in(input, c.induct, *kinduct)
            && *params == c.nparams as usize
            && *fields == c.nfields as usize
            && cidx_ok;
        if !ok {
            return Err(format!("Invalid constructor {dname}"));
        }
    }

    for r in &post.recs {
        let dname = input.name_text(r.name).to_string();
        let vis = input.visible_constant(r.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such recursor {dname}"));
        };
        let KKind::Recursor { params, indices, motives, minors, rules: krules, k: kk, induct: kinduct } = &kdecl.kind
        else {
            return Err(format!("No such recursor {dname}"));
        };
        let all_ok = if let Some(exp_all) = expected_rec_all.get(&r.name) {
            r.all == *exp_all
        } else {
            let kall = input.get_decl(*kinduct).ok().and_then(|id| match &id.kind {
                KKind::Inductive { all: kall, .. } => Some(kall.clone()),
                _ => None,
            });
            kall.is_some_and(|kall| {
                kall.len() == r.all.len() && kall.iter().zip(&r.all).all(|(&kn, &sn)| kname_eq_in(input, sn, kn))
            })
        };
        let rules_ok = krules.len() == r.rules.len()
            && krules.iter().zip(&r.rules).all(|(kr, sr)| {
                kname_eq_in(input, sr.ctor, kr.ctor)
                    && kr.nfields == sr.nfields as usize
                    && kexpr_eq_in(input, sr.rhs, kr.rhs)
            });
        let ok = kparams_eq_in(input, &r.lparams, &kdecl.params)
            && kexpr_eq_in(input, r.ty, kdecl.ty)
            && kdecl.unsafe_ == r.unsafe_
            && *params == r.nparams as usize
            && *indices == r.nindices as usize
            && *motives == r.nmotives as usize
            && *minors == r.nminors as usize
            && *kk == r.k
            && all_ok
            && rules_ok;
        if !ok {
            return Err(format!("Invalid recursor {dname}"));
        }
    }

    for q in &post.quots {
        let dname = input.name_text(q.name).to_string();
        let expected_kind = match q.kind {
            0 => "type",
            1 => "ctor",
            2 => "lift",
            3 => "ind",
            _ => return Err(format!("Invalid quotient {dname}")),
        };
        let vis = input.visible_constant(q.name);
        let Ok(kdecl) = input.get_decl(vis).cloned() else {
            return Err(format!("No such quotient {dname}"));
        };
        let KKind::Quot(qk) = &kdecl.kind else {
            return Err(format!("Invalid quotient {dname}"));
        };
        let ok = qk.as_str() == expected_kind
            && kparams_eq_in(input, &q.lparams, &kdecl.params)
            && kexpr_eq_in(input, q.ty, kdecl.ty)
            && kdecl.unsafe_ == q.unsafe_;
        if !ok {
            return Err(format!("Quotient constant mismatch on: {dname}"));
        }
    }

    if !post.dup_thm_proofs.is_empty() {
        let cp = input.checkpoint().map_err(|e| e.to_string())?;
        let mut check: Result<(), String> = Ok(());
        for (idx, dup) in post.dup_thm_proofs.iter().enumerate() {
            let fresh_name = input.str_name(dup.name, &format!("_leanchecker_dup_{idx}"));
            let kn = input.declaration_name(fresh_name);
            if let Err(e) = input.declare(Declaration::Theorem {
                signature: Signature { name: kn, params: dup.lparams.clone(), ty: dup.ty },
                value: dup.val,
            }) {
                let dname = input.name_text(dup.name).to_string();
                check = Err(format!("while replaying duplicate theorem '{dname}':\n{e}"));
                break;
            }
        }
        if check.is_ok()
            && let Err(e) = input.flush()
        {
            check = Err(format!("while replaying duplicate theorems:\n{e}"));
        }
        let rb = input.rollback(cp);
        rb.map_err(|e| format!("while rolling back duplicate theorems:\n{e}"))?;
        check?;
    }

    Ok(())
}

// ---------------------------------------------------------------------------
// Ownership & flat-Input replay + isolated per-module view fallback
// ---------------------------------------------------------------------------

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
        for (wi, &w) in self.0.iter().enumerate() {
            let mut bits = w;
            while bits != 0 {
                let b = bits.trailing_zeros();
                out.push((wi as u32) * 64 + b);
                bits &= bits - 1;
            }
        }
        out
    }
}

#[derive(PartialEq, Eq)]
enum ThmAll {
    NonThm,
    Single,
    Multi(Box<[kt::Name]>),
}

impl ThmAll {
    fn matches(&self, kn: kt::Name, k_all: &[kt::Name]) -> bool {
        match self {
            ThmAll::NonThm => false,
            ThmAll::Single => k_all.len() == 1 && k_all[0] == kn,
            ThmAll::Multi(b) => b.as_ref() == k_all,
        }
    }
}

#[derive(Default)]
struct FlatOwners {
    owners: FxHashMap<kt::Name, SmallVec<[(u32, ThmAll); 1]>>,
}

impl FlatOwners {
    fn record(&mut self, kn: kt::Name, mod_idx: u32, thm_all: ThmAll) {
        self.owners.entry(kn).or_default().push((mod_idx, thm_all));
    }
    fn visible_in(&self, kn: kt::Name, trans: &ModBitSet) -> bool {
        self.owners.get(&kn).is_some_and(|list| list.iter().any(|(m, _)| trans.contains(*m)))
    }
    fn first_visible_owner(&self, kn: kt::Name, trans: &ModBitSet) -> Option<u32> {
        self.owners.get(&kn)?.iter().find(|(m, _)| trans.contains(*m)).map(|(m, _)| *m)
    }
    fn all_visible_match_thm(&self, kn: kt::Name, trans: &ModBitSet, k_all: &[kt::Name]) -> bool {
        let Some(list) = self.owners.get(&kn) else {
            return false;
        };
        let mut any = false;
        for (m, blk) in list {
            if !trans.contains(*m) {
                continue;
            }
            if !blk.matches(kn, k_all) {
                return false;
            }
            any = true;
        }
        any
    }
    fn all_entries_match_thm(&self, kn: kt::Name, k_all: &[kt::Name]) -> bool {
        let Some(list) = self.owners.get(&kn) else {
            return false;
        };
        !list.is_empty() && list.iter().all(|(_, blk)| blk.matches(kn, k_all))
    }
}

#[derive(Default)]
struct ParentTimings {
    read_and_deps: Duration,
    translate: Duration,
    declare: Duration,
    flush: Duration,
    post: Duration,
    n_decls: usize,
    n_thms_full: usize,
    n_thms_omitted: usize,
}

const FALLBACK_SENTINEL: &str = "__LEANCHECKER_FALLBACK_VIEWS__";

fn conflict_err(
    input: &Input,
    owners: &FlatOwners,
    trans_imports: &ModBitSet,
    mod_headers: &[PipeHeaderMod],
    mod_idx: u32,
    kn: kt::Name,
) -> String {
    let decl = input.name_text(kn);
    let cur_mod = mod_headers.get(mod_idx as usize).map_or("<unknown>", |m| m.name.as_str());
    if let Some(prev_idx) = owners.first_visible_owner(kn, trans_imports)
        && let Some(prev_mod) = mod_headers.get(prev_idx as usize)
    {
        format!(
            "environment already contains '{decl}' (already declared in module '{}', redeclared in module '{cur_mod}')",
            prev_mod.name
        )
    } else {
        format!("environment already contains '{decl}' (in module '{cur_mod}')")
    }
}

#[allow(clippy::too_many_arguments)]
fn feed_module_flat(
    mod_idx: u32,
    mod_headers: &[PipeHeaderMod],
    pm: &PipeMod,
    k_names: &[kt::Name],
    k_levels: &[kt::Level],
    small_nats: &[Arc<BigUint>],
    cache: &mut TranslationCache,
    input: &mut Input,
    post: &mut PostChecks,
    owners: &mut FlatOwners,
    trans_imports: &ModBitSet,
    quot_declared: &mut bool,
    eq_name: kt::Name,
    is_fresh: bool,
    in_view: bool,
    emit_timing: bool,
    timings: &mut ParentTimings,
) -> Result<(), String> {
    let mut tr = PipeTranslator::new(pm, k_names, k_levels, small_nats, cache, in_view);

    let mut by_kname: FxHashMap<kt::Name, u32> =
        FxHashMap::with_capacity_and_hasher(pm.consts.len(), Default::default());
    // 0 = unvisited safe const, 1 = visiting, 2 = done (or skipped unsafe/partial)
    let mut state: Vec<u8> = vec![2; pm.consts.len()];
    let mut safe_order: Vec<(kt::Name, u32)> = Vec::with_capacity(pm.consts.len());

    for (ci, c) in pm.consts.iter().enumerate() {
        let is_partial = matches!(c.kind, ModKind::Def { partial: true, .. });
        if !c.unsafe_ && !is_partial {
            let kn = tr.name(c.name);
            by_kname.insert(kn, ci as u32);
            state[ci] = 0;
            safe_order.push((kn, ci as u32));
            post.all_const_names.insert(kn);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn replay_one(
        kn: kt::Name,
        ci: usize,
        mod_idx: u32,
        mod_headers: &[PipeHeaderMod],
        consts: &[ModConst],
        tr: &mut PipeTranslator<'_>,
        input: &mut Input,
        by_kname: &FxHashMap<kt::Name, u32>,
        state: &mut [u8],
        post: &mut PostChecks,
        owners: &FlatOwners,
        trans_imports: &ModBitSet,
        quot_declared: &mut bool,
        eq_name: kt::Name,
        is_fresh: bool,
        in_view: bool,
        emit_timing: bool,
        timings: &mut ParentTimings,
    ) -> Result<(), String> {
        if state[ci] != 0 {
            return Ok(());
        }
        state[ci] = 1;
        let c = &consts[ci];

        for &u in &c.used_consts {
            let dep_kn = tr.name(u);
            if let Some(&dep_ci) = by_kname.get(&dep_kn) {
                // The environment may have the constant of another module, over which the kernel would accept what rests on itself here.
                // Only the rules of recursors mention these recursors.
                if state[dep_ci as usize] == 1 && !matches!((&c.kind, &consts[dep_ci as usize].kind), (ModKind::Rec { .. }, ModKind::Rec { .. })) {
                    let (dname, dep_name) = (input.name_text(kn).to_string(), input.name_text(dep_kn).to_string());
                    return Err(format!("while replaying declaration '{dname}':\nunknown constant '{dep_name}'"));
                }
                if state[dep_ci as usize] == 0 {
                    replay_one(
                        dep_kn,
                        dep_ci as usize,
                        mod_idx,
                        mod_headers,
                        consts,
                        tr,
                        input,
                        by_kname,
                        state,
                        post,
                        owners,
                        trans_imports,
                        quot_declared,
                        eq_name,
                        is_fresh,
                        in_view,
                        emit_timing,
                        timings,
                    )?;
                }
            } else if !owners.visible_in(dep_kn, trans_imports) {
                let dname = input.name_text(kn).to_string();
                let dep_name = input.name_text(dep_kn).to_string();
                return Err(format!("while replaying declaration '{dname}':\nunknown constant '{dep_name}'"));
            }
        }
        if state[ci] != 1 {
            return Ok(());
        }

        let already_declared = input.declared(kn);
        timings.n_decls += 1;

        let res: Result<(), String> = (|| match &c.kind {
            ModKind::Axiom => {
                if already_declared {
                    if !in_view && (is_fresh || !owners.visible_in(kn, trans_imports)) {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, kn));
                }
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input.declare(Declaration::Axiom { signature: sig, unsafe_: c.unsafe_ }).map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::Def { value, hints, .. } => {
                if already_declared {
                    if !in_view && (is_fresh || !owners.visible_in(kn, trans_imports)) {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, kn));
                }
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input
                    .declare(Declaration::Definition {
                        signature: sig,
                        value: val,
                        hints: kernel_hints(hints),
                        safety: Safety::Safe,
                    })
                    .map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::ThmOmitted { all } => {
                timings.n_thms_omitted += 1;
                if already_declared {
                    let k_all: SmallVec<[kt::Name; 4]> = all.iter().map(|&n| tr.name(n)).collect();
                    let t0 = emit_timing.then(Instant::now);
                    let sig = tr.make_sig(input, c);
                    if let Some(t) = t0 {
                        timings.translate += t.elapsed();
                    }
                    let visible_clash = (in_view || !is_fresh) && owners.visible_in(kn, trans_imports);
                    let matching_thm = if visible_clash {
                        owners.all_visible_match_thm(kn, trans_imports, &k_all)
                    } else {
                        owners.all_entries_match_thm(kn, &k_all)
                    };
                    let vis = input.visible_constant(kn);
                    if matching_thm
                        && let Ok(existing) = input.get_decl(vis).cloned()
                        && matches!(existing.kind, KKind::Opaque | KKind::Axiom)
                        && !existing.unsafe_
                        && !existing.partial
                        && kparams_eq_in(input, &sig.params, &existing.params)
                        && kexpr_eq_in(input, sig.ty, existing.ty)
                    {
                        return Ok(());
                    }
                    if !in_view && !visible_clash {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, kn));
                }
                // Imported theorem in default mode: declare its statement as an Axiom so its type is checked
                // without decoding or checking its proof term.
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input.declare(Declaration::Axiom { signature: sig, unsafe_: false }).map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::Thm { value, all } => {
                timings.n_thms_full += 1;
                if already_declared {
                    let k_all: SmallVec<[kt::Name; 4]> = all.iter().map(|&n| tr.name(n)).collect();
                    let t0 = emit_timing.then(Instant::now);
                    let sig = tr.make_sig(input, c);
                    let val = tr.expr(input, *value);
                    if let Some(t) = t0 {
                        timings.translate += t.elapsed();
                    }
                    let visible_clash = (in_view || !is_fresh) && owners.visible_in(kn, trans_imports);
                    let matching_thm = if visible_clash {
                        owners.all_visible_match_thm(kn, trans_imports, &k_all)
                    } else {
                        owners.all_entries_match_thm(kn, &k_all)
                    };
                    let vis = input.visible_constant(kn);
                    if matching_thm
                        && let Ok(existing) = input.get_decl(vis).cloned()
                        && matches!(existing.kind, KKind::Opaque | KKind::Axiom)
                        && !existing.unsafe_
                        && !existing.partial
                        && kparams_eq_in(input, &sig.params, &existing.params)
                        && kexpr_eq_in(input, sig.ty, existing.ty)
                    {
                        post.dup_thm_proofs.push(DupThmProof {
                            name: kn,
                            lparams: sig.params,
                            ty: sig.ty,
                            val,
                        });
                        return Ok(());
                    }
                    if !in_view && (is_fresh || !visible_clash) {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, kn));
                }
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input.declare(Declaration::Theorem { signature: sig, value: val }).map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::Opaque { value, .. } => {
                if already_declared {
                    if !in_view && (is_fresh || !owners.visible_in(kn, trans_imports)) {
                        return Err(FALLBACK_SENTINEL.into());
                    }
                    return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, kn));
                }
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                let val = tr.expr(input, *value);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input
                    .declare(Declaration::Opaque { signature: sig, value: val, unsafe_: c.unsafe_ })
                    .map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::Induct { nparams, all, .. } => {
                if !all.contains(&c.name) {
                    return Err(format!("inductive type '{}' is not listed in its own `all`", input.name_text(kn)));
                }
                let mut block_indices: Vec<usize> = Vec::with_capacity(all.len());
                for &an in all {
                    let akn = tr.name(an);
                    if input.declared(akn) {
                        if !in_view && (is_fresh || !owners.visible_in(akn, trans_imports)) {
                            return Err(FALLBACK_SENTINEL.into());
                        }
                        return Err(conflict_err(input, owners, trans_imports, mod_headers, mod_idx, akn));
                    }
                    let &ti = by_kname
                        .get(&akn)
                        .ok_or_else(|| format!("missing mutual inductive type '{}'", input.name_text(akn)))?;
                    block_indices.push(ti as usize);
                }
                let mut ctor_lists: Vec<Vec<usize>> = Vec::with_capacity(block_indices.len());
                for &ti in &block_indices {
                    let t = &consts[ti];
                    let ModKind::Induct { ctors, .. } = &t.kind else {
                        return Err(format!("expected inductive type for '{}'", input.name_text(tr.name(t.name))));
                    };
                    let mut cs = Vec::with_capacity(ctors.len());
                    for &cn in ctors {
                        let ckn = tr.name(cn);
                        let &cci = by_kname
                            .get(&ckn)
                            .ok_or_else(|| format!("missing constructor '{}'", input.name_text(ckn)))?;
                        cs.push(cci as usize);
                    }
                    ctor_lists.push(cs);
                }
                // What the block's types and constructors use comes before all of them: nothing of it can use one.
                let members: Vec<usize> = block_indices.iter().copied().chain(ctor_lists.iter().flatten().copied()).collect();
                let before: Vec<u8> = members.iter().map(|&m| std::mem::replace(&mut state[m], 1)).collect();
                for &m in &members {
                    for &u in &consts[m].used_consts {
                        let dep_kn = tr.name(u);
                        if let Some(&dep_ci) = by_kname.get(&dep_kn) {
                            if members.contains(&(dep_ci as usize)) {
                                continue;
                            }
                            if state[dep_ci as usize] == 1 {
                                return Err(format!("unknown constant '{}'", input.name_text(dep_kn)));
                            }
                            if state[dep_ci as usize] == 0 {
                                replay_one(
                                    dep_kn,
                                    dep_ci as usize,
                                    mod_idx,
                                    mod_headers,
                                    consts,
                                    tr,
                                    input,
                                    by_kname,
                                    state,
                                    post,
                                    owners,
                                    trans_imports,
                                    quot_declared,
                                    eq_name,
                                    is_fresh,
                                    in_view,
                                    emit_timing,
                                    timings,
                                )?;
                            }
                        } else if !owners.visible_in(dep_kn, trans_imports) {
                            return Err(format!("unknown constant '{}'", input.name_text(dep_kn)));
                        }
                    }
                }
                // The constructors are still to be compared with the kernel's, each in its turn.
                for (k, (&m, was)) in members.iter().zip(before).enumerate() {
                    state[m] = if k < block_indices.len() { 2 } else { was };
                }
                let t0 = emit_timing.then(Instant::now);
                let mut types = Vec::with_capacity(block_indices.len());
                for (&ti, cs) in block_indices.iter().zip(ctor_lists) {
                    let t = &consts[ti];
                    let ModKind::Induct { nparams: np, nindices, all: tall, ctors: tctors, is_rec, flags, nnested } =
                        &t.kind
                    else {
                        unreachable!()
                    };
                    let signature = tr.make_sig(input, t);
                    let mut constructors = Vec::with_capacity(cs.len());
                    for cci in cs {
                        let cc = &consts[cci];
                        let ModKind::Ctor { nfields, .. } = &cc.kind else {
                            return Err(format!("expected constructor for '{}'", input.name_text(tr.name(cc.name))));
                        };
                        constructors.push(Constructor {
                            signature: tr.make_sig(input, cc),
                            fields: *nfields,
                            unsafe_: cc.unsafe_,
                        });
                    }
                    post.inducts.push(PostInduct {
                        name: tr.name(t.name),
                        lparams: signature.params.clone(),
                        ty: signature.ty,
                        unsafe_: t.unsafe_,
                        nparams: *np,
                        nindices: *nindices,
                        all: tall.iter().map(|&n| tr.name(n)).collect(),
                        ctors: tctors.iter().map(|&n| tr.name(n)).collect(),
                        is_rec: *is_rec,
                        flags: *flags,
                        nnested: *nnested,
                    });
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
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                let t1 = emit_timing.then(Instant::now);
                let r = input
                    .declare(Declaration::Inductive(InductiveBlock { params: *nparams, types }))
                    .map_err(|e| e.to_string());
                if let Some(t) = t1 {
                    timings.declare += t.elapsed();
                }
                r
            }
            ModKind::Ctor { induct, cidx, nparams, nfields } => {
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                post.ctors.push(PostCtor {
                    name: tr.name(c.name),
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    induct: tr.name(*induct),
                    cidx: *cidx,
                    nparams: *nparams,
                    nfields: *nfields,
                });
                Ok(())
            }
            ModKind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                let mut prules = Vec::with_capacity(rules.len());
                for r in rules {
                    prules.push(PostRecRule {
                        ctor: tr.name(r.ctor),
                        nfields: r.nfields,
                        rhs: tr.expr(input, r.rhs),
                    });
                }
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                post.recs.push(PostRec {
                    name: tr.name(c.name),
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    all: all.iter().map(|&n| tr.name(n)).collect(),
                    nparams: *nparams,
                    nindices: *nindices,
                    nmotives: *nmotives,
                    nminors: *nminors,
                    rules: prules,
                    k: *k,
                });
                Ok(())
            }
            ModKind::Quot(q) => {
                let t0 = emit_timing.then(Instant::now);
                let sig = tr.make_sig(input, c);
                if let Some(t) = t0 {
                    timings.translate += t.elapsed();
                }
                post.quots.push(PostQuot {
                    name: tr.name(c.name),
                    lparams: sig.params,
                    ty: sig.ty,
                    unsafe_: c.unsafe_,
                    kind: *q,
                });
                if let Some(&eq_ci) = by_kname.get(&eq_name)
                    && state[eq_ci as usize] == 0
                {
                    replay_one(
                        eq_name,
                        eq_ci as usize,
                        mod_idx,
                        mod_headers,
                        consts,
                        tr,
                        input,
                        by_kname,
                        state,
                        post,
                        owners,
                        trans_imports,
                        quot_declared,
                        eq_name,
                        is_fresh,
                        in_view,
                        emit_timing,
                        timings,
                    )?;
                }
                if !*quot_declared {
                    *quot_declared = true;
                    declare_canonical_quotient_k(input)?;
                }
                Ok(())
            }
        })();

        state[ci] = 2;
        match res {
            Ok(()) => Ok(()),
            Err(e) if e == FALLBACK_SENTINEL => Err(e),
            Err(e) => Err(format!("while replaying declaration '{}':\n{e}", input.name_text(kn))),
        }
    }

    safe_order.sort_unstable_by_key(|&(kn, _)| kn);
    for (kn, ci) in safe_order {
        if state[ci as usize] == 0 {
            replay_one(
                kn,
                ci as usize,
                mod_idx,
                mod_headers,
                &pm.consts,
                &mut tr,
                input,
                &by_kname,
                &mut state,
                post,
                owners,
                trans_imports,
                quot_declared,
                eq_name,
                is_fresh,
                in_view,
                emit_timing,
                timings,
            )?;
        }
    }

    for c in &pm.consts {
        if c.unsafe_ || matches!(c.kind, ModKind::Def { partial: true, .. }) {
            continue;
        }
        let kn = tr.name(c.name);
        let thm_all = match &c.kind {
            ModKind::Thm { all, .. } | ModKind::ThmOmitted { all } => {
                if all.len() == 1 && all[0] == c.name {
                    ThmAll::Single
                } else {
                    ThmAll::Multi(all.iter().map(|&n| tr.name(n)).collect::<Vec<_>>().into_boxed_slice())
                }
            }
            _ => ThmAll::NonThm,
        };
        owners.record(kn, mod_idx, thm_all);
    }

    Ok(())
}

type DecoderReader = WireReader<BufReader<std::process::ChildStdout>>;
type DecoderStream = (std::process::Child, DecoderReader);

/// Only the hashes come from the decoder. Paths and download locations come from the user's cache.
fn complete_decoder_partials(mut child: Decoder, mut reader: DecoderReader) -> Result<(), String> {
    let len = reader.u32()? as usize;
    if len == 0 {
        return Err("empty decoder artifact request".into());
    }
    if !len.is_multiple_of(size_of::<Hash>()) {
        return Err("invalid decoder artifact hashes".into());
    }
    let count = len / size_of::<Hash>();
    if count > MAX_PARTIAL_HASHES {
        return Err(format!("too many decoder artifact hashes: {count} (limit {MAX_PARTIAL_HASHES})"));
    }
    let mut hashes = vec![Hash::default(); count];
    reader.r.read_exact(bytemuck::cast_slice_mut(&mut hashes)).map_err(|e| format!("decoder stream truncated: {e}"))?;
    finish_child(child.0.take().unwrap(), &mut reader)?;
    super::partial::complete_requested(&crate::artifact::user_cache(), &hashes).map_err(|e| e.to_string())
}

/// A confined decoder may request one batch per check, including a restart with exact views.
fn spawn_decoder_child(
    req: &DecodeRequest,
    requested: &mut bool,
    spawn: &mut impl FnMut(&DecodeRequest) -> Result<DecoderStream, String>,
) -> Result<(std::process::Child, DecoderReader, PipeHeader), String> {
    use std::io::BufRead;
    loop {
        let (child, mut reader) = spawn(req)?;
        let mut child = Decoder(Some(child));
        if req.sandbox_ro_paths.is_some()
            && reader.r.fill_buf().map_err(|e| format!("decoder pipe read: {e}"))?.first() == Some(&TAG_PARTIAL)
        {
            if *requested {
                return Err("decoder requested artifact completion more than once per check".into());
            }
            *requested = true;
            reader.u8()?;
            complete_decoder_partials(child, reader)?;
            continue;
        }
        let header = reader.read_header(&req.targets)?;
        return Ok((child.0.take().unwrap(), reader, header));
    }
}

/// Spawn the fresh isolated decoder child process and send `req` on its stdin.
fn spawn_decoder_once(req: &DecodeRequest) -> Result<DecoderStream, String> {
    #[cfg(not(test))]
    let exe = std::env::current_exe().map_err(|e| format!("locate current executable: {e}"))?;
    #[cfg(test)]
    let exe = tests::decoder_exe().ok_or("build leap-elab before running the sandboxed decoder")?;
    let mut child = Command::new(&exe)
        .arg("--leanchecker-decode-child")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("spawn decoder child {}: {e}", exe.display()))?;
    {
        let mut stdin = child.stdin.take().ok_or("decoder child stdin missing")?;
        let payload = serde_json::to_vec(req).map_err(|e| format!("encode decoder request: {e}"))?;
        stdin.write_all(&payload).map_err(|e| format!("write decoder request: {e}"))?;
    }
    let stdout = child.stdout.take().ok_or("decoder child stdout missing")?;
    Ok((child, WireReader::new(BufReader::with_capacity(256 * 1024, stdout))))
}

// Dropping the completion callback on an early return must unblock a pending pipe read
// before leaving the thread scope, including on a restart with exact module views.
struct Decoder(Option<std::process::Child>);
impl Drop for Decoder {
    fn drop(&mut self) {
        if let Some(child) = self.0.take() {
            kill_child(child);
        }
    }
}

fn finish_child(mut child: std::process::Child, reader: &mut WireReader<BufReader<std::process::ChildStdout>>) -> Result<(), String> {
    // Confirm no trailing bytes after TAG_EOF.
    let mut extra = [0u8; 1];
    match reader.r.read(&mut extra) {
        Ok(0) => {}
        other => {
            kill_child(child);
            return Err(match other {
                Err(e) => format!("decoder pipe read: {e}"),
                Ok(_) => "decoder child sent trailing bytes after EOF".into(),
            });
        }
    }
    let status = child.wait().map_err(|e| format!("wait for decoder child: {e}"))?;
    if !status.success() {
        return Err(format!("decoder child exited with status {status}"));
    }
    Ok(())
}

fn kill_child(mut child: std::process::Child) {
    let _ = child.kill();
    let _ = child.wait();
}

/// Isolated per-module view path (used when an `is_module` target hides unexposed import definitions or
/// when a non-theorem sibling collision occurs, including multi-target `--fresh` and `leap check`).
/// Skips empty non-cone import modules so large Mathlib closures only open/commit the small active cone,
/// passing each active module's minimal direct active import frontier to `begin_module_artifact` so
/// kernel views match Lean's exact import closure.
#[allow(clippy::too_many_arguments)]
fn replay_views_isolated(
    child: std::process::Child,
    mut reader: WireReader<BufReader<std::process::ChildStdout>>,
    header: PipeHeader,
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    t_total: Instant,
    emit_timing: bool,
    k_threads: std::num::NonZeroUsize,
    allowed_axioms_opt: Option<&[&str]>,
) -> Result<AxiomCheckResult, String> {
    let mut child = Some(child);
    let res = replay_views_stream(
        &mut reader,
        header,
        req,
        verbose,
        silent,
        t_total,
        emit_timing,
        k_threads,
        allowed_axioms_opt,
        |r| finish_child(child.take().unwrap(), r),
    );
    if res.is_err()
        && let Some(c) = child.take()
    {
        kill_child(c);
    }
    res
}

#[allow(clippy::too_many_arguments)]
fn replay_views_stream<R: Read>(
    reader: &mut WireReader<R>,
    header: PipeHeader,
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    t_total: Instant,
    emit_timing: bool,
    k_threads: std::num::NonZeroUsize,
    allowed_axioms_opt: Option<&[&str]>,
    on_eof: impl FnOnce(&mut WireReader<R>) -> Result<(), String>,
) -> Result<AxiomCheckResult, String> {
    let mut input = Input::new(k_threads);
    let mut k_names: Vec<kt::Name> = vec![0];
    let mut k_levels: Vec<kt::Level> = vec![input.level(KUniv::Zero)];

    let eq_name = input.str_name(0, "Eq");
    let lit_support = LiteralSupportKNames::new(&mut input);
    let quot_name = input.str_name(0, "Quot");

    let allowed_axiom_knames: FxHashSet<kt::Name> = allowed_axioms_opt
        .map(|list| list.iter().map(|s| intern_dotted_kname(&mut input, s)).collect())
        .unwrap_or_default();
    let mut axiom_gids: FxHashMap<u32, SmallVec<[u32; 1]>> = FxHashMap::default();
    let mut axiom_best_ref: FxHashMap<kt::Name, kt::Name> = FxHashMap::default();
    let mut has_illegal_axiom = false;
    let mut deferred_kernel_err: Option<String> = None;

    let n_mods = header.mods.len();
    for (i, m) in header.mods.iter().enumerate() {
        input.name_native_module(i as u32, &m.name).map_err(|e| e.to_string())?;
    }

    // Precompute transitive imports, `import all` closures, and which modules are ever `import all`'d or depended on.
    let mut trans_imports: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    let mut import_all_closure: Vec<ModBitSet> = vec![ModBitSet::new(n_mods); n_mods];
    let mut has_dependent: Vec<bool> = vec![false; n_mods];
    for (idx, m) in header.mods.iter().enumerate() {
        let mut trans = ModBitSet::new(n_mods);
        let mut imp_all = ModBitSet::new(n_mods);
        for &(j, flags) in &m.imports {
            has_dependent[j as usize] = true;
            trans.insert(j);
            trans.union_with(&trans_imports[j as usize]);
            if (flags & 1) != 0 {
                imp_all.insert(j);
                imp_all.union_with(&import_all_closure[j as usize]);
            }
        }
        trans_imports[idx] = trans;
        import_all_closure[idx] = imp_all;
    }
    let mut ever_hidden: Vec<bool> = vec![false; n_mods];
    let mut ever_exposed_via_ia: Vec<bool> = vec![false; n_mods];
    if !req.fresh {
        for idx in 0..n_mods {
            if !header.mods[idx].is_module {
                continue;
            }
            for j in trans_imports[idx].to_vec() {
                if import_all_closure[idx].contains(j) {
                    ever_exposed_via_ia[j as usize] = true;
                } else {
                    ever_hidden[j as usize] = true;
                }
            }
        }
    }

    let small_nats = make_small_nats();
    let mut cache = TranslationCache::default();
    let toolchain = crate::artifact::toolchain();
    let mut section_hashes: Vec<Option<[u8; 32]>> = vec![None; n_mods];
    // For skipped empty non-cone modules, the minimal frontier of committed active modules in their
    // transitive import closure so downstream modules keep the exact same kernel closure with few imports.
    let mut active_frontier: Vec<Vec<u32>> = vec![Vec::new(); n_mods];
    // Committed modules whose `unexposed_defs` may be exposed via `import all` to some later `module`.
    let mut exposable_mods: Vec<u32> = Vec::new();

    let mut owners = FlatOwners::default();
    let mut timings = ParentTimings::default();
    let mut active_mods = 0usize;

    for idx in 0..n_mods {
        let m = &header.mods[idx];
        let allow_omit = !req.fresh && req.skip_import_thm_proofs && !m.is_target;
        let t_r = emit_timing.then(Instant::now);
        let mut pm = match reader.next_module(&mut input, &mut k_names, &mut k_levels, idx as u32, allow_omit)? {
            StreamEvent::Module(pm) => pm,
            StreamEvent::Eof { .. } => {
                return Err("decoder stream ended before all modules were sent".into());
            }
        };

        if allowed_axioms_opt.is_some() {
            let _ = record_module_used_axioms(
                idx as u32,
                &pm,
                &k_names,
                &input,
                &trans_imports[idx],
                &mut axiom_gids,
                &mut axiom_best_ref,
                &allowed_axiom_knames,
                &mut has_illegal_axiom,
            );
            if has_illegal_axiom || deferred_kernel_err.is_some() {
                // Keep scanning remaining modules for complete axiom reporting without spending kernel work.
                continue;
            }
        }

        let mut direct_active: Vec<u32> = Vec::new();
        for &(j, _) in &m.imports {
            if section_hashes[j as usize].is_some() {
                direct_active.push(j);
            } else {
                direct_active.extend_from_slice(&active_frontier[j as usize]);
            }
        }
        direct_active.sort_unstable();
        direct_active.dedup();
        if direct_active.len() > 1 {
            let snapshot = direct_active.clone();
            direct_active.retain(|&u| !snapshot.iter().any(|&v| v != u && trans_imports[v as usize].contains(u)));
        }

        if !m.is_target && pm.consts.is_empty() {
            active_frontier[idx] = direct_active;
            if let Some(t) = t_r {
                timings.read_and_deps += t.elapsed();
            }
            continue;
        }
        active_mods += 1;

        compute_pipe_used_consts(&mut pm, &k_names, &owners, &trans_imports[idx], &lit_support);
        if let Some(t) = t_r {
            timings.read_and_deps += t.elapsed();
        }

        let expose_all = req.fresh || !m.is_module;
        let expose_private_vec: Vec<u32> = if expose_all {
            Vec::new()
        } else {
            exposable_mods
                .iter()
                .copied()
                .filter(|&u| import_all_closure[idx].contains(u))
                .collect()
        };
        let direct_k_imports: Vec<KImport> = direct_active
            .iter()
            .map(|&u| KImport {
                module: u,
                hash: section_hashes[u as usize].expect("active import section hash"),
            })
            .collect();
        let k_mod = KModule {
            index: idx as u32,
            name: &m.name,
            toolchain,
            imports: &direct_k_imports,
            partial_axioms: &[],
            expose_all,
            expose_private_of: &expose_private_vec,
        };
        let cp = match input.begin_module_artifact(&k_mod) {
            Ok(cp) => cp,
            Err(e) => {
                let msg = format!("{}: {e}", m.name);
                if allowed_axioms_opt.is_some() {
                    deferred_kernel_err = Some(msg);
                    continue;
                }
                if !req.fresh && m.is_target {
                    eprintln!("leanchecker found a problem in {}", m.name);
                }
                return Err(msg);
            }
        };

        if verbose && !req.fresh {
            if m.is_target {
                println_unless_silent(&format!("replaying {}", m.name), silent);
            } else {
                eprintln!("leanchecker: rechecking import {}", m.name);
            }
        }

        let mut post = PostChecks::default();
        let mut quot_declared = input.get_decl(input.visible_constant(quot_name)).is_ok();
        let feed_res = feed_module_flat(
            idx as u32,
            &header.mods,
            &pm,
            &k_names,
            &k_levels,
            &small_nats,
            &mut cache,
            &mut input,
            &mut post,
            &mut owners,
            &trans_imports[idx],
            &mut quot_declared,
            eq_name,
            false,
            true,
            emit_timing,
            &mut timings,
        );
        if let Err(e) = feed_res {
            if allowed_axioms_opt.is_some() {
                // Do not roll back `cp`: rolling back pops `Input`'s name arena and invalidates `k_names`
                // needed while finishing the remaining axiom-only scan.
                deferred_kernel_err = Some(e);
                continue;
            }
            let _ = input.rollback_module_artifact(cp);
            if !req.fresh && m.is_target {
                eprintln!("leanchecker found a problem in {}", m.name);
            }
            return Err(e);
        }

        let t_fl = emit_timing.then(Instant::now);
        let mut res = input.flush().map_err(|e| e.to_string());
        if let Some(t) = t_fl {
            timings.flush += t.elapsed();
        }
        if res.is_ok() {
            let t_p = emit_timing.then(Instant::now);
            res = verify_post_checks(&mut input, &post);
            if let Some(t) = t_p {
                timings.post += t.elapsed();
            }
        }
        if let Err(e) = res {
            if allowed_axioms_opt.is_some() {
                deferred_kernel_err = Some(e);
                continue;
            }
            let _ = input.rollback_module_artifact(cp);
            if !req.fresh && m.is_target {
                eprintln!("leanchecker found a problem in {}", m.name);
            }
            return Err(e);
        }

        // Only roll back on the final leaf target: rolling back an earlier module pops `Input`'s name/level
        // arenas and would invalidate stream-global `k_names`/`k_levels` interned before it.
        if idx + 1 == n_mods && m.is_target && !has_dependent[idx] {
            input.rollback_module_artifact(cp).map_err(|e| e.to_string())?;
        } else {
            let section = input.commit_module_artifact(cp, &k_mod, Provenance::StandIn).map_err(|e| e.to_string())?;
            if has_dependent[idx] {
                section_hashes[idx] = Some(section.hash);
                if !pm.unexposed_defs.is_empty() && ever_hidden[idx] {
                    let unexp_knames: Vec<kt::Name> = pm.unexposed_defs.iter().map(|&gid| k_names[gid as usize]).collect();
                    input.register_unexposed_defs(idx as u32, &unexp_knames).map_err(|e| format!("{}: {e}", m.name))?;
                    if ever_exposed_via_ia[idx] {
                        exposable_mods.push(idx as u32);
                    }
                }
            }
        }
    }

    let (discover_ms, decode_ms, child_rss_kib) =
        match reader.next_module(&mut input, &mut k_names, &mut k_levels, n_mods as u32, false)? {
            StreamEvent::Eof { n_mods: eof_n, discover_ms, decode_ms, child_rss_kib }
                if eof_n as usize == n_mods =>
            {
                (discover_ms, decode_ms, child_rss_kib)
            }
            _ => {
                return Err("decoder stream module count mismatch at EOF".into());
            }
        };
    on_eof(reader)?;

    let (used_axioms, illegal_axioms) = if allowed_axioms_opt.is_some() {
        finalize_axioms(&input, axiom_best_ref, &allowed_axiom_knames)
    } else {
        (Vec::new(), Vec::new())
    };

    if emit_timing {
        let parent_rss_mib = current_vm_hwm_kib() as f64 / 1024.0;
        let child_rss_mib = child_rss_kib as f64 / 1024.0;
        eprintln!(
            "leanchecker-timing: mode=views mods={n_mods} active_mods={active_mods} decls={} thms_full={} thms_omitted={} \
             total_ms={} child_discover_ms={discover_ms} child_decode_ms={decode_ms} \
             parent_read_ms={} parent_translate_ms={} parent_declare_ms={} parent_flush_ms={} parent_post_ms={} \
             parent_hwm_mib={parent_rss_mib:.1} child_hwm_mib={child_rss_mib:.1}",
            timings.n_decls,
            timings.n_thms_full,
            timings.n_thms_omitted,
            t_total.elapsed().as_millis(),
            timings.read_and_deps.as_millis(),
            timings.translate.as_millis(),
            timings.declare.as_millis(),
            timings.flush.as_millis(),
            timings.post.as_millis(),
        );
    }

    Ok(AxiomCheckResult {
        used_release_core: header.used_release_core,
        used_axioms,
        kernel_error: if illegal_axioms.is_empty() { deferred_kernel_err } else { None },
        illegal_axioms,
    })
}

/// Result of `run_isolated_check_for_lake_check` (`leap check` / `lake check` over `.oleap` / `.olean`).
pub(super) struct AxiomCheckResult {
    pub(super) used_release_core: bool,
    /// `(axiom_name, least_referring_const_name)` sorted by Lean `Name.cmp`.
    pub(super) used_axioms: Vec<(String, String)>,
    /// Subset of `used_axioms` whose axiom is not in the permitted list.
    pub(super) illegal_axioms: Vec<(String, String)>,
    /// `Some(msg)` if the kernel rejected the environment (only meaningful when `illegal_axioms.is_empty()`).
    pub(super) kernel_error: Option<String>,
}

/// Exact Lean 4 `Name.cmp` (`Lean/Data/Name.lean:67-80`): `anonymous < num < str`, comparing prefixes first
/// within the same constructor kind.
fn cmp_kname(input: &Input, a: kt::Name, b: kt::Name) -> std::cmp::Ordering {
    use leap_kernel::env::NameKey;
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    match (input.name_key(a), input.name_key(b)) {
        (NameKey::Root, NameKey::Root) => Ordering::Equal,
        (NameKey::Root, _) => Ordering::Less,
        (_, NameKey::Root) => Ordering::Greater,
        (NameKey::Num(_, _), NameKey::Str(_, _)) => Ordering::Less,
        (NameKey::Str(_, _), NameKey::Num(_, _)) => Ordering::Greater,
        (NameKey::Num(p1, i1), NameKey::Num(p2, i2)) => {
            let (p1, p2) = (*p1, *p2);
            match cmp_kname(input, p1, p2) {
                Ordering::Equal => i1.cmp(i2),
                ord => ord,
            }
        }
        (NameKey::Str(p1, s1), NameKey::Str(p2, s2)) => {
            let (p1, p2) = (*p1, *p2);
            match cmp_kname(input, p1, p2) {
                Ordering::Equal => s1.as_ref().cmp(s2.as_ref()),
                ord => ord,
            }
        }
    }
}

/// Record direct references to any declared `Axiom` constant from safe non-partial declarations in `pm`,
/// matching `Lake.Check.usedAxioms` (`Lake/Check/Axioms.lean:62-75`).
///
/// Returns `true` if any safe non-partial declaration in `pm` references a name that is declared as
/// a safe `Axiom` only in modules outside `mod_idx` and `trans_imports`. On the flat path (where the
/// kernel shares one environment across modules), the caller treats `true` as a views-fallback trigger
/// so the kernel enforces each module's exact import closure before accepting or ignoring the reference.
#[allow(clippy::too_many_arguments)]
fn record_module_used_axioms(
    mod_idx: u32,
    pm: &PipeMod,
    k_names: &[kt::Name],
    input: &Input,
    trans_imports: &ModBitSet,
    axiom_gids: &mut FxHashMap<u32, SmallVec<[u32; 1]>>,
    axiom_best_ref: &mut FxHashMap<kt::Name, kt::Name>,
    allowed_axioms: &FxHashSet<kt::Name>,
    has_illegal_axiom: &mut bool,
) -> bool {
    for c in &pm.consts {
        if !c.unsafe_ && matches!(c.kind, ModKind::Axiom) {
            axiom_gids.entry(c.name).or_default().push(mod_idx);
        }
    }
    if axiom_gids.is_empty() {
        return false;
    }
    let is_visible_ax = |n: u32| -> bool {
        let Some(mods) = axiom_gids.get(&n) else {
            return false;
        };
        mods.iter().any(|&m| m == mod_idx || trans_imports.contains(m))
    };
    // Single forward pass over `pm.exprs` (wire order guarantees `child < parent`).
    let mut has_ax = vec![false; pm.exprs.len()];
    let mut any_ax = false;
    for (i, ex) in pm.exprs.iter().enumerate() {
        let hit = match ex {
            ModExpr::Const(n, _, _) => axiom_gids.contains_key(n),
            ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                has_ax[*f as usize] || has_ax[*a as usize]
            }
            ModExpr::Let(t, v, b, _, _) => {
                has_ax[*t as usize] || has_ax[*v as usize] || has_ax[*b as usize]
            }
            ModExpr::Proj(_, _, inner) => has_ax[*inner as usize],
            _ => false,
        };
        has_ax[i] = hit;
        any_ax |= hit;
    }
    if !any_ax {
        return false;
    }

    let mut saw_out_of_scope_ax = false;
    let mut stack: Vec<u32> = Vec::new();
    let mut seen_expr: Vec<u32> = vec![0; pm.exprs.len()];
    let mut stamp: u32 = 0;

    for c in &pm.consts {
        if c.unsafe_ || matches!(c.kind, ModKind::Def { partial: true, .. }) {
            continue;
        }
        let mut push_root = |e: u32, st: &mut Vec<u32>| {
            if has_ax[e as usize] {
                st.push(e);
            }
        };
        stack.clear();
        push_root(c.ty, &mut stack);
        match &c.kind {
            ModKind::Def { value, .. } | ModKind::Thm { value, .. } | ModKind::Opaque { value, .. } => {
                push_root(*value, &mut stack);
            }
            ModKind::Rec { rules, .. } => {
                for r in rules {
                    push_root(r.rhs, &mut stack);
                }
            }
            _ => {}
        }
        if stack.is_empty() {
            continue;
        }
        stamp = stamp.wrapping_add(1);
        if stamp == 0 {
            seen_expr.fill(0);
            stamp = 1;
        }
        let ref_kn = k_names[c.name as usize];
        while let Some(eid) = stack.pop() {
            if seen_expr[eid as usize] == stamp {
                continue;
            }
            seen_expr[eid as usize] = stamp;
            match &pm.exprs[eid as usize] {
                ModExpr::Const(n, _, _) => {
                    if axiom_gids.contains_key(n) {
                        if is_visible_ax(*n) {
                            if *n != c.name {
                                let ax_kn = k_names[*n as usize];
                                if !allowed_axioms.contains(&ax_kn) {
                                    *has_illegal_axiom = true;
                                }
                                axiom_best_ref
                                    .entry(ax_kn)
                                    .and_modify(|cur| {
                                        if cmp_kname(input, ref_kn, *cur) == std::cmp::Ordering::Less {
                                            *cur = ref_kn;
                                        }
                                    })
                                    .or_insert(ref_kn);
                            }
                        } else {
                            saw_out_of_scope_ax = true;
                        }
                    }
                }
                ModExpr::App(f, a) | ModExpr::Lam(f, a, ..) | ModExpr::Pi(f, a, ..) => {
                    if has_ax[*f as usize] {
                        stack.push(*f);
                    }
                    if has_ax[*a as usize] {
                        stack.push(*a);
                    }
                }
                ModExpr::Let(t, v, b, _, _) => {
                    if has_ax[*t as usize] {
                        stack.push(*t);
                    }
                    if has_ax[*v as usize] {
                        stack.push(*v);
                    }
                    if has_ax[*b as usize] {
                        stack.push(*b);
                    }
                }
                ModExpr::Proj(_, _, inner) => {
                    if has_ax[*inner as usize] {
                        stack.push(*inner);
                    }
                }
                _ => {}
            }
        }
    }
    saw_out_of_scope_ax
}

fn finalize_axioms(
    input: &Input,
    axiom_best_ref: FxHashMap<kt::Name, kt::Name>,
    allowed_axiom_knames: &FxHashSet<kt::Name>,
) -> (Vec<(String, String)>, Vec<(String, String)>) {
    let mut pairs: Vec<(kt::Name, kt::Name)> = axiom_best_ref.into_iter().collect();
    pairs.sort_by(|(a, _), (b, _)| cmp_kname(input, *a, *b));
    let mut used_axioms = Vec::with_capacity(pairs.len());
    let mut illegal_axioms = Vec::new();
    for (ax_kn, ref_kn) in pairs {
        let ax_s = input.name_text(ax_kn).to_string();
        let ref_s = input.name_text(ref_kn).to_string();
        if !allowed_axiom_knames.contains(&ax_kn) {
            illegal_axioms.push((ax_s.clone(), ref_s.clone()));
        }
        used_axioms.push((ax_s, ref_s));
    }
    (used_axioms, illegal_axioms)
}

/// Complete partial artifacts in place only for trusted sets. Even the manifest and lock
/// files of a sandboxed build can be symlinks chosen by the project.
fn complete_oleap_set_for_request(req: &DecodeRequest) -> Result<(), String> {
    if req.sandbox_ro_paths.is_some() {
        return Ok(());
    }
    let Some(ref set_dir) = req.oleap_set_dir else {
        return Ok(());
    };
    let need_closure = req.fresh || !req.skip_import_thm_proofs;
    if super::deps::DependencySet::is_complete(set_dir) {
        let set = super::deps::DependencySet::load(set_dir);
        let index: FxHashMap<&str, usize> = set.names().enumerate().map(|(k, n)| (n, k)).collect();
        let mut seen = vec![false; set.modules.len()];
        let mut order = Vec::new();
        fn visit(
            set: &super::deps::DependencySet,
            index: &FxHashMap<&str, usize>,
            k: usize,
            seen: &mut [bool],
            order: &mut Vec<usize>,
        ) {
            if std::mem::replace(&mut seen[k], true) {
                return;
            }
            for d in &set.modules[k].header.direct {
                if let Some(&i) = index.get(d.module.as_str()) {
                    visit(set, index, i, seen, order);
                }
            }
            order.push(k);
        }
        for t in &req.targets {
            if let Some(&k) = index.get(t.as_str()) {
                if need_closure {
                    visit(&set, &index, k, &mut seen, &mut order);
                } else if !std::mem::replace(&mut seen[k], true) {
                    order.push(k);
                }
            }
        }
        let mods: Vec<&super::deps::Module> = order.iter().map(|&k| &set.modules[k]).collect();
        return super::partial::complete_modules(&mods);
    }
    if !set_dir.join("modules.txt").is_file() {
        return Ok(());
    }
    let map = load_set_index(set_dir)?;
    let target_set: FxHashSet<&str> = req.targets.iter().map(String::as_str).collect();
    let mut items = Vec::new();
    for (module, (path, hash)) in map {
        if !need_closure && !target_set.contains(module.as_str()) {
            continue;
        }
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if crate::artifact::recorded_cut(&hash)
            .ok()
            .flatten()
            .is_some_and(|cut| cut as u64 == meta.len())
        {
            items.push((path, hash, Some(module)));
        }
    }
    super::partial::complete_set_artifacts(&items)
}

/// Run the isolated parent/child checker (both default mode and `--fresh` mode).
/// Returns `Ok(used_release_core)` on acceptance.
pub(super) fn run_isolated_check(
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
) -> Result<bool, String> {
    complete_oleap_set_for_request(req)?;
    let total_threads = kernel_threads();
    if !req.fresh && req.skip_import_thm_proofs && req.targets.len() >= 16 && total_threads.get() >= 2 {
        return run_isolated_check_sharded(req, verbose, silent, total_threads.get());
    }
    let res = run_isolated_check_inner(req, verbose, silent, None, total_threads, spawn_decoder_once)?;
    if let Some(err) = res.kernel_error {
        return Err(err);
    }
    Ok(res.used_release_core)
}

/// Parallel sharding for multi-target default-mode runs (e.g. `leanchecker Init`, `leanchecker Std`,
/// or multi-module `module`-system projects): partitions sorted targets into `n_workers` contiguous
/// equal-weight slices across independent isolated decoder+kernel pairs so namespace locality keeps
/// each shard's import cone small while proof-checking work stays balanced. Every target module is
/// checked in full in exactly one shard; non-owned imports use cone-pruning with imported theorem
/// proofs omitted (matching stock).
fn run_isolated_check_sharded(
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    total_threads: usize,
) -> Result<bool, String> {
    let t_total = Instant::now();
    let emit_timing = std::env::var_os("LEAP_CHECKER_TIMING").is_some();

    let mut sorted = req.targets.clone();
    sorted.sort_unstable();
    sorted.dedup();

    let n_targets = sorted.len();
    let n_workers = total_threads.min(8).min((n_targets / 4).max(1)).max(1);
    let k_per_worker = std::num::NonZeroUsize::new((total_threads / n_workers).max(1)).unwrap();

    // Partition sorted target names into `n_workers` contiguous equal-weight slices using exact
    // min-max binary search over proof artifact sizes (`.olean.private` when present, else `.olean`
    // or `.oleap`). Keeping targets contiguous by name preserves namespace locality so each shard
    // replays a much smaller import cone while balancing proof checking work across workers.
    // Reading the set index here is purely a scheduling hint; each child validates the set index itself.
    let oleap_map = req
        .oleap_set_dir
        .as_deref()
        .and_then(|d| load_set_index(d).ok())
        .unwrap_or_default();
    let weighted: Vec<(String, u64)> = sorted
        .into_iter()
        .map(|m| {
            let w = if let Some((p, _)) = oleap_map.get(&m) {
                fs::metadata(p).map(|md| md.len()).unwrap_or(1)
            } else if let Some(ol) = find_olean_on_path(&m, &req.lean_path) {
                let priv_p = super::leanchecker::adjust_olean_level(&ol, ".private");
                fs::metadata(&priv_p)
                    .or_else(|_| fs::metadata(&ol))
                    .map(|md| md.len())
                    .unwrap_or(1)
            } else {
                1
            };
            (m, w.max(1))
        })
        .collect();

    let mut lo = weighted.iter().map(|(_, w)| *w).max().unwrap_or(1);
    let mut hi: u64 = weighted.iter().fold(0u64, |acc, (_, w)| acc.saturating_add(*w)).max(lo);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let mut cnt = 1usize;
        let mut cur = 0u64;
        for &(_, w) in &weighted {
            if cur.saturating_add(w) > mid {
                cnt += 1;
                cur = w;
            } else {
                cur = cur.saturating_add(w);
            }
        }
        if cnt <= n_workers {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }

    let mut buckets: Vec<Vec<String>> = vec![Vec::new()];
    let mut cur_w = 0u64;
    for (m, w) in weighted {
        if !buckets.last().unwrap().is_empty() && cur_w.saturating_add(w) > lo && buckets.len() < n_workers {
            buckets.push(Vec::new());
            cur_w = 0;
        }
        buckets.last_mut().unwrap().push(m);
        cur_w = cur_w.saturating_add(w);
    }
    buckets.retain(|b| !b.is_empty());
    let num_chunks = buckets.len();

    let queue: Mutex<VecDeque<Vec<String>>> = Mutex::new(buckets.into_iter().collect());
    let failed = AtomicBool::new(false);
    let first_err: Mutex<Option<String>> = Mutex::new(None);
    let used_core = AtomicBool::new(false);

    std::thread::scope(|s| {
        for _ in 0..n_workers {
            let queue = &queue;
            let failed = &failed;
            let first_err = &first_err;
            let used_core = &used_core;
            s.spawn(move || {
                loop {
                    if failed.load(Ordering::Acquire) {
                        return;
                    }
                    let chunk = {
                        let mut g = queue.lock().unwrap();
                        g.pop_front()
                    };
                    let Some(chunk_targets) = chunk else { return };
                    let shard_req = DecodeRequest {
                        targets: chunk_targets,
                        decode_threads: Some(k_per_worker.get()),
                        ..req.clone()
                    };
                    match run_isolated_check_inner(&shard_req, verbose, silent, None, k_per_worker, spawn_decoder_once) {
                        Ok(res) => {
                            if let Some(err) = res.kernel_error {
                                failed.store(true, Ordering::Release);
                                let mut g = first_err.lock().unwrap();
                                if g.is_none() {
                                    *g = Some(err);
                                }
                                return;
                            }
                            if res.used_release_core {
                                used_core.store(true, Ordering::Release);
                            }
                        }
                        Err(e) => {
                            failed.store(true, Ordering::Release);
                            let mut g = first_err.lock().unwrap();
                            if g.is_none() {
                                *g = Some(e);
                            }
                            return;
                        }
                    }
                    if !queue.lock().unwrap().is_empty() {
                        leap_sys::allocator::collect(true);
                    }
                }
            });
        }
    });

    if let Some(e) = first_err.into_inner().unwrap() {
        return Err(e);
    }
    if emit_timing {
        let parent_rss_mib = current_vm_hwm_kib() as f64 / 1024.0;
        eprintln!(
            "leanchecker-timing: mode=sharded targets={n_targets} workers={n_workers} chunks={num_chunks} total_ms={} parent_hwm_mib={parent_rss_mib:.1}",
            t_total.elapsed().as_millis(),
        );
    }
    Ok(used_core.load(Ordering::Acquire))
}

/// Run the isolated parent/child `--fresh` checker for `leap check` / `lake check`, collecting
/// `usedAxioms` before reporting kernel results and skipping kernel checks if an illegal axiom is found.
pub(super) fn run_isolated_check_for_lake_check(
    req: &DecodeRequest,
    allowed_axioms: &[&str],
) -> Result<AxiomCheckResult, String> {
    if !req.fresh || req.skip_import_thm_proofs {
        return Err("leap check requires fresh mode with all theorem proofs checked".into());
    }
    complete_oleap_set_for_request(req)?;
    run_isolated_check_inner(req, false, true, Some(allowed_axioms), kernel_threads(), spawn_decoder_once)
}

fn intern_dotted_kname(input: &mut Input, dotted: &str) -> kt::Name {
    let mut cur: kt::Name = 0;
    for seg in dotted.split('.') {
        cur = input.str_name(cur, seg);
    }
    cur
}

enum FlatStreamOutcome {
    Done(AxiomCheckResult),
    NeedViewsFallback,
}

fn run_isolated_check_inner(
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    allowed_axioms_opt: Option<&[&str]>,
    k_threads: std::num::NonZeroUsize,
    mut spawn: impl FnMut(&DecodeRequest) -> Result<DecoderStream, String>,
) -> Result<AxiomCheckResult, String> {
    if allowed_axioms_opt.is_some() && (!req.fresh || req.skip_import_thm_proofs) {
        return Err("axiom-checked replay requires fresh mode with all theorem proofs checked".into());
    }
    let t_total = Instant::now();
    let emit_timing = std::env::var_os("LEAP_CHECKER_TIMING").is_some();

    let mut requested = false;
    let mut start = || spawn_decoder_child(req, &mut requested, &mut spawn);
    let (child, mut reader, header) = start()?;
    let any_module_target = !req.fresh && header.mods.iter().any(|m| m.is_target && m.is_module);
    // Module-system targets use exact per-module views directly (reusing the already-spawned
    // decoder child) so hidden definitions and `import all` visibility are checked in one pass.
    if allowed_axioms_opt.is_none() && any_module_target {
        return replay_views_isolated(
            child,
            reader,
            header,
            req,
            verbose,
            silent,
            t_total,
            emit_timing,
            k_threads,
            None,
        );
    }

    let mut decoder = Decoder(Some(child));
    match replay_flat_stream(
        &mut reader, header, req, verbose, silent, t_total, emit_timing, k_threads, allowed_axioms_opt,
        move |r| finish_child(decoder.0.take().unwrap(), r),
    )? {
        FlatStreamOutcome::Done(res) => Ok(res),
        FlatStreamOutcome::NeedViewsFallback => {
            let t_total = Instant::now();
            let (child, reader, header) = start()?;
            replay_views_isolated(child, reader, header, req, verbose, silent, t_total, emit_timing, k_threads, allowed_axioms_opt)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn replay_flat_stream<R: Read + Send>(
    reader: &mut WireReader<R>,
    header: PipeHeader,
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    t_total: Instant,
    emit_timing: bool,
    k_threads: std::num::NonZeroUsize,
    allowed_axioms_opt: Option<&[&str]>,
    on_eof: impl FnOnce(&mut WireReader<R>) -> Result<(), String>,
) -> Result<FlatStreamOutcome, String> {
    // A rendezvous lets the reader prepare at most one more module while the caller
    // replays this one. Only the replay thread installs definitions, in wire order.
    std::thread::scope(|scope| {
        let (send, events) = std::sync::mpsc::sync_channel(0);
        let mods = &header.mods;
        let worker = std::thread::Builder::new().name("leanchecker-reader".into()).spawn_scoped(scope, move || {
            for idx in 0..=mods.len() {
                let allow_omit = !req.fresh && req.skip_import_thm_proofs && mods.get(idx).is_some_and(|m| !m.is_target);
                let mut defs = Vec::new();
                let event = reader.read_event(idx as u32, allow_omit, |def| defs.push(def));
                let stop = !matches!(event, Ok(StreamEvent::Module(_)));
                if send.send(event.map(|e| (defs, e))).is_err() || stop {
                    break;
                }
            }
            reader
        }).map_err(|e| format!("start decoder pipe reader: {e}"))?;
        let mut worker = Some(worker);
        let result = replay_flat_modules(
            events, &header, req, verbose, silent, t_total, emit_timing, k_threads, allowed_axioms_opt,
            || on_eof(worker.take().unwrap().join().map_err(|_| "decoder pipe reader panicked")?),
        );
        if let Some(worker) = worker {
            worker.join().map_err(|_| "decoder pipe reader panicked")?;
        }
        result
    })
}

#[allow(clippy::too_many_arguments)]
fn replay_flat_modules(
    events: std::sync::mpsc::Receiver<Result<(Vec<WireDef>, StreamEvent), String>>,
    header: &PipeHeader,
    req: &DecodeRequest,
    verbose: bool,
    silent: bool,
    t_total: Instant,
    emit_timing: bool,
    k_threads: std::num::NonZeroUsize,
    allowed_axioms_opt: Option<&[&str]>,
    on_eof: impl FnOnce() -> Result<(), String>,
) -> Result<FlatStreamOutcome, String> {
    let receive = |input: &mut Input, names: &mut Vec<kt::Name>, levels: &mut Vec<kt::Level>| {
        let (defs, event) = events.recv().map_err(|_| "decoder pipe reader stopped")??;
        for def in defs {
            def.install(input, names, levels);
        }
        Ok::<_, String>(event)
    };
    let n_mods = header.mods.len();
    let total_imports = header.mods.iter().filter(|m| !m.is_target).count();

    let mut mod_trans_imports = vec![ModBitSet::new(n_mods); n_mods];
    for (idx, m) in header.mods.iter().enumerate() {
        let mut trans = ModBitSet::new(n_mods);
        for &(j, _) in &m.imports {
            trans.insert(j);
            trans.union_with(&mod_trans_imports[j as usize]);
        }
        mod_trans_imports[idx] = trans;
    }

    let mut input = Input::new(k_threads);
    let mut k_names: Vec<kt::Name> = vec![0];
    let mut k_levels: Vec<kt::Level> = vec![input.level(KUniv::Zero)];

    let eq_name = input.str_name(0, "Eq");
    let lit_support = LiteralSupportKNames::new(&mut input);

    let allowed_axiom_knames: FxHashSet<kt::Name> = allowed_axioms_opt
        .map(|list| list.iter().map(|s| intern_dotted_kname(&mut input, s)).collect())
        .unwrap_or_default();
    let mut axiom_gids: FxHashMap<u32, SmallVec<[u32; 1]>> = FxHashMap::default();
    let mut axiom_best_ref: FxHashMap<kt::Name, kt::Name> = FxHashMap::default();
    let mut has_illegal_axiom = false;
    let mut deferred_kernel_err: Option<String> = None;

    let small_nats = make_small_nats();
    let mut cache = TranslationCache::default();
    let mut post = PostChecks::default();
    let mut owners = FlatOwners::default();
    let mut quot_declared = false;
    let mut timings = ParentTimings::default();

    let mut checked_imports = 0usize;
    let mut last_progress = Instant::now();
    let mut pending_fresh_decls = 0usize;
    const FRESH_FLUSH_CHUNK: usize = 8_000;

    for idx in 0..n_mods {
        let m = &header.mods[idx];
        let t_r = emit_timing.then(Instant::now);
        let mut pm = match receive(&mut input, &mut k_names, &mut k_levels)? {
            StreamEvent::Module(pm) => pm,
            StreamEvent::Eof { .. } => {
                return Err("decoder stream ended before all modules were sent".into());
            }
        };
        if allowed_axioms_opt.is_some() {
            let saw_out_of_scope_ax = record_module_used_axioms(
                idx as u32,
                &pm,
                &k_names,
                &input,
                &mod_trans_imports[idx],
                &mut axiom_gids,
                &mut axiom_best_ref,
                &allowed_axiom_knames,
                &mut has_illegal_axiom,
            );
            if saw_out_of_scope_ax {
                return Ok(FlatStreamOutcome::NeedViewsFallback);
            }
            if has_illegal_axiom || deferred_kernel_err.is_some() {
                // Keep scanning remaining modules for complete axiom reporting without spending kernel work.
                continue;
            }
        }
        compute_pipe_used_consts(&mut pm, &k_names, &owners, &mod_trans_imports[idx], &lit_support);
        if let Some(t) = t_r {
            timings.read_and_deps += t.elapsed();
        }

        if !req.fresh {
            if m.is_target {
                if verbose {
                    println_unless_silent(&format!("replaying {}", m.name), silent);
                }
            } else if verbose {
                eprintln!("leanchecker: rechecking import {}", m.name);
            }
        }

        let feed_res = feed_module_flat(
            idx as u32,
            &header.mods,
            &pm,
            &k_names,
            &k_levels,
            &small_nats,
            &mut cache,
            &mut input,
            &mut post,
            &mut owners,
            &mod_trans_imports[idx],
            &mut quot_declared,
            eq_name,
            req.fresh,
            false,
            emit_timing,
            &mut timings,
        );
        match feed_res {
            Ok(()) => {}
            Err(e) if e == FALLBACK_SENTINEL => {
                return Ok(FlatStreamOutcome::NeedViewsFallback);
            }
            Err(e) => {
                if allowed_axioms_opt.is_some() {
                    deferred_kernel_err = Some(e);
                    continue;
                }
                if !req.fresh && m.is_target {
                    eprintln!("leanchecker found a problem in {}", m.name);
                }
                return Err(e);
            }
        }

        if req.fresh {
            pending_fresh_decls += pm.consts.len();
            if pending_fresh_decls >= FRESH_FLUSH_CHUNK {
                pending_fresh_decls = 0;
                let t_fl = Instant::now();
                if let Err(e) = input.flush().map_err(|e| e.to_string()) {
                    if allowed_axioms_opt.is_some() {
                        deferred_kernel_err = Some(e);
                        continue;
                    }
                    return Err(e);
                }
                timings.flush += t_fl.elapsed();
                let t_post = Instant::now();
                if let Err(e) = verify_post_checks(&mut input, &post) {
                    if allowed_axioms_opt.is_some() {
                        deferred_kernel_err = Some(e);
                        continue;
                    }
                    return Err(e);
                }
                timings.post += t_post.elapsed();
                // Keep full sharing while the interner is small. Only allocate the
                // bounded cache for streams that span multiple batches.
                if matches!(cache.nodes, NodeBuilder::Intern) && idx + 1 < n_mods {
                    cache.nodes = NodeBuilder::Append(vec![None; 1 << 16].into_boxed_slice());
                }
                post = PostChecks::default();
                leap_sys::allocator::collect(true);
            }
        } else if !m.is_target {
            checked_imports += 1;
            if total_imports > 10 && last_progress.elapsed() >= Duration::from_secs(5) {
                eprintln!("leanchecker: checking imports ({checked_imports}/{total_imports})...");
                last_progress = Instant::now();
            }
        }
    }

    let (discover_ms, decode_ms, child_rss_kib) =
        match receive(&mut input, &mut k_names, &mut k_levels)? {
            StreamEvent::Eof { n_mods: eof_n, discover_ms, decode_ms, child_rss_kib }
                if eof_n as usize == n_mods =>
            {
                (discover_ms, decode_ms, child_rss_kib)
            }
            _ => {
                return Err("decoder stream module count mismatch at EOF".into());
            }
        };
    on_eof()?;

    // Build sorted `usedAxioms` / `illegalAxioms` before freeing maps or flushing kernel.
    let (used_axioms, illegal_axioms) = if allowed_axioms_opt.is_some() {
        finalize_axioms(&input, axiom_best_ref, &allowed_axiom_knames)
    } else {
        (Vec::new(), Vec::new())
    };
    if allowed_axioms_opt.is_some() {
        if !illegal_axioms.is_empty() {
            return Ok(FlatStreamOutcome::Done(AxiomCheckResult {
                used_release_core: header.used_release_core,
                used_axioms,
                illegal_axioms,
                kernel_error: None,
            }));
        }
        if let Some(err) = deferred_kernel_err {
            return Ok(FlatStreamOutcome::Done(AxiomCheckResult {
                used_release_core: header.used_release_core,
                used_axioms,
                illegal_axioms,
                kernel_error: Some(err),
            }));
        }
    }

    // Free parent-only tracking maps and purge allocator pages before final `flush()`.
    drop(owners);
    drop(mod_trans_imports);
    drop(k_names);
    drop(k_levels);
    drop(cache);
    drop(small_nats);
    leap_sys::allocator::collect(true);
    let pre_flush_hwm_mib = if emit_timing { current_vm_hwm_kib() as f64 / 1024.0 } else { 0.0 };

    let t_fl = Instant::now();
    if let Err(e) = input.flush().map_err(|e| e.to_string()) {
        if allowed_axioms_opt.is_some() {
            return Ok(FlatStreamOutcome::Done(AxiomCheckResult {
                used_release_core: header.used_release_core,
                used_axioms,
                illegal_axioms,
                kernel_error: Some(e),
            }));
        }
        if !req.fresh && let Some(t) = req.targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(e);
    }
    timings.flush += t_fl.elapsed();

    let t_post = Instant::now();
    if let Err(e) = verify_post_checks(&mut input, &post) {
        if allowed_axioms_opt.is_some() {
            return Ok(FlatStreamOutcome::Done(AxiomCheckResult {
                used_release_core: header.used_release_core,
                used_axioms,
                illegal_axioms,
                kernel_error: Some(e),
            }));
        }
        if !req.fresh && let Some(t) = req.targets.first() {
            eprintln!("leanchecker found a problem in {t}");
        }
        return Err(e);
    }
    timings.post += t_post.elapsed();

    if emit_timing {
        let parent_rss_mib = current_vm_hwm_kib() as f64 / 1024.0;
        let child_rss_mib = child_rss_kib as f64 / 1024.0;
        eprintln!(
            "leanchecker-timing: mods={n_mods} decls={} thms_full={} thms_omitted={} \
             total_ms={} child_discover_ms={discover_ms} child_decode_ms={decode_ms} \
             parent_read_ms={} parent_translate_ms={} parent_declare_ms={} parent_flush_ms={} parent_post_ms={} \
             pre_flush_hwm_mib={pre_flush_hwm_mib:.1} parent_hwm_mib={parent_rss_mib:.1} child_hwm_mib={child_rss_mib:.1}",
            timings.n_decls,
            timings.n_thms_full,
            timings.n_thms_omitted,
            t_total.elapsed().as_millis(),
            timings.read_and_deps.as_millis(),
            timings.translate.as_millis(),
            timings.declare.as_millis(),
            timings.flush.as_millis(),
            timings.post.as_millis(),
        );
    }

    Ok(FlatStreamOutcome::Done(AxiomCheckResult {
        used_release_core: header.used_release_core,
        used_axioms,
        illegal_axioms,
        kernel_error: None,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fresh_node_cache_compares_complete_keys_on_collision() {
        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        let mut builder = NodeBuilder::Append(vec![None].into_boxed_slice());
        let prop = builder.build(&mut input, KNode::Sort(0));
        assert_eq!(builder.build(&mut input, KNode::Sort(0)), prop);
        let name = input.str_name(0, "C");
        for node in [
            KNode::Bound(0),
            KNode::Const(name, kt::universe_args(&[])),
            KNode::Const(name, kt::universe_args(&[0])),
            KNode::App(prop, prop),
            KNode::Lam(prop, prop, name, 0),
            KNode::Pi(prop, prop, name, 0),
            KNode::Let(prop, prop, prop, name, false),
        ] {
            let handle = builder.build(&mut input, node.clone());
            assert_eq!(input.get_node(handle), node);
        }
    }

    fn encode_header(mods: &[(&str, bool, bool)]) -> Vec<u8> {
        let mut buf = Vec::new();
        buf.push(TAG_HEADER);
        buf.push(0); // used_release_core
        buf.extend_from_slice(&(mods.len() as u32).to_le_bytes());
        for &(name, is_module, is_target) in mods {
            buf.extend_from_slice(&(name.len() as u32).to_le_bytes());
            buf.extend_from_slice(name.as_bytes());
            buf.push(u8::from(is_module));
            buf.push(u8::from(is_target));
            buf.extend_from_slice(&0u32.to_le_bytes()); // n_imps
        }
        buf
    }

    #[test]
    fn flat_replay_checks_the_last_event_before_finishing() {
        let req = DecodeRequest {
            fresh: true,
            skip_import_thm_proofs: false,
            targets: vec!["A".into()],
            oleap_set_dir: None,
            lean_path: vec![],
            release_core_dir: None,
            report_target_err: false,
            decode_threads: Some(1),
            sandbox_ro_paths: None,
        };
        #[cfg(panic = "unwind")]
        {
            struct PanickingReader;
            impl Read for PanickingReader {
                fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                    panic!("test reader failure")
                }
            }
            let bytes = encode_header(&[("A", false, true)]);
            let header = WireReader::new(&bytes[..]).read_header(&req.targets).unwrap();
            let result = replay_flat_stream(
                &mut WireReader::new(PanickingReader), header, &req, false, true, Instant::now(), false,
                std::num::NonZeroUsize::MIN, None, |_| panic!("unexpected EOF"),
            );
            assert_eq!(result.err().unwrap(), "decoder pipe reader panicked");
        }
        let mut bytes = encode_header(&[("A", false, true)]);
        let mut writer = WireWriter::new(&mut bytes);
        writer.write_module(0, &DecodedMod { consts: vec![], arena: ModArena::new(), unexposed_defs: vec![] }).unwrap();
        let check = |bytes: &[u8]| {
            let mut reader = WireReader::new(bytes);
            let header = reader.read_header(&req.targets).unwrap();
            let result = replay_flat_stream(
                &mut reader, header, &req, false, true, Instant::now(), false, std::num::NonZeroUsize::MIN, None,
                |_| Err("decoder exit failure".into()),
            );
            result.err().expect("invalid stream or failed decoder must be refused")
        };
        assert!(check(&bytes).contains("truncated"));
        let mut bad = bytes.clone();
        WireWriter::new(&mut bad).write_error("late failure").unwrap();
        assert_eq!(check(&bad), "late failure");
        let mut wrong_count = bytes.clone();
        WireWriter::new(&mut wrong_count).write_eof(2, 0, 0, 0).unwrap();
        assert!(check(&wrong_count).contains("module count mismatch"));
        WireWriter::new(&mut bytes).write_eof(1, 0, 0, 0).unwrap();
        assert_eq!(check(&bytes), "decoder exit failure");
    }

    #[test]
    fn fresh_replay_reuses_terms_after_duplicate_proof_rollback() {
        fn replay(padding: usize, bad_duplicate: bool) -> Result<(), String> {
            let mods = [("A", false, true), ("B", false, true), ("C", false, true)];
            let mut bytes = encode_header(&mods);
            let mut writer = WireWriter::new(&mut bytes);
            for (idx, (module, _, _)) in mods.iter().enumerate() {
                let mut arena = ModArena::new();
                let prop = arena.push_expr(ModExpr::Sort(0));
                let p = arena.push_expr(ModExpr::BVar(0));
                let outer = arena.push_expr(ModExpr::BVar(1));
                let imp = arena.push_expr(ModExpr::Pi(p, outer, 0, 0));
                let ty = arena.push_expr(ModExpr::Pi(prop, imp, 0, 0));
                let id = arena.push_expr(ModExpr::Lam(p, p, 0, 0));
                let value = arena.push_expr(ModExpr::Lam(prop, id, 0, 0));
                let mut consts = Vec::new();
                // Flush A to enable sharing, then B to check the second proof and
                // roll back its temporary declaration before C uses the same terms.
                if idx < 2 {
                    for i in 0..padding {
                        let name = arena.intern_name(ModName::Str(0, format!("{module}{i}").into()));
                        consts.push(ModConst {
                            name, lparams: vec![], ty: prop, kind: ModKind::Axiom, unsafe_: false, used_consts: vec![],
                        });
                    }
                }
                let name = arena.intern_name(ModName::Str(0, if idx == 2 { "U" } else { "T" }.into()));
                let proof = if idx == 1 && bad_duplicate { prop } else { value };
                consts.push(ModConst {
                    name, lparams: vec![], ty, kind: ModKind::Thm { value: proof, all: vec![name] },
                    unsafe_: false, used_consts: vec![],
                });
                writer.write_module(idx as u32, &DecodedMod { consts, arena, unexposed_defs: vec![] }).unwrap();
            }
            writer.write_eof(3, 0, 0, 0).unwrap();
            let req = DecodeRequest {
                fresh: true,
                skip_import_thm_proofs: false,
                targets: mods.iter().map(|m| m.0.to_string()).collect(),
                oleap_set_dir: None,
                lean_path: vec![],
                release_core_dir: None,
                report_target_err: false,
                decode_threads: Some(1),
                sandbox_ro_paths: None,
            };
            let mut reader = WireReader::new(&bytes[..]);
            let header = reader.read_header(&req.targets)?;
            let threads = std::num::NonZeroUsize::MIN;
            match replay_flat_stream(&mut reader, header, &req, false, true, Instant::now(), false, threads, None, |_| Ok(()))? {
                FlatStreamOutcome::Done(result) => result.kernel_error.map_or(Ok(()), Err),
                FlatStreamOutcome::NeedViewsFallback => panic!("unexpected views fallback"),
            }
        }

        replay(7_999, false).unwrap();
        let err = replay(0, true).unwrap_err();
        assert!(err.contains("duplicate theorem"), "{err}");
        assert_eq!(replay(7_999, true).unwrap_err(), err);
    }

    #[test]
    fn read_header_enforces_exact_requested_targets() {
        let targets = vec!["Pkg.Target".to_string()];

        // Valid: import marked false, requested target marked true.
        let ok_bytes = encode_header(&[("Pkg.Imp", false, false), ("Pkg.Target", false, true)]);
        let h = WireReader::new(&ok_bytes[..]).read_header(&targets).unwrap();
        assert_eq!(h.mods.len(), 2);
        assert!(!h.mods[0].is_target);
        assert!(h.mods[1].is_target);

        // Hostile/buggy child marks requested target as import (is_target = false): must fail.
        let downgraded = encode_header(&[("Pkg.Imp", false, false), ("Pkg.Target", false, false)]);
        let err = match WireReader::new(&downgraded[..]).read_header(&targets) {
            Err(e) => e,
            Ok(_) => panic!("expected target mismatch to fail"),
        };
        assert!(err.contains("target mismatch"), "{err}");

        // Hostile/buggy child omits requested target completely: must fail.
        let missing = encode_header(&[("Pkg.Imp", false, false)]);
        let err = match WireReader::new(&missing[..]).read_header(&targets) {
            Err(e) => e,
            Ok(_) => panic!("expected omitted target to fail"),
        };
        assert!(err.contains("omitted requested target"), "{err}");

        // Duplicate module name in header: must fail.
        let dup = encode_header(&[("Pkg.Target", false, true), ("Pkg.Target", false, true)]);
        let err = match WireReader::new(&dup[..]).read_header(&targets) {
            Err(e) => e,
            Ok(_) => panic!("expected duplicate module to fail"),
        };
        assert!(err.contains("duplicate module"), "{err}");
    }

    #[test]
    fn next_module_rejects_omitted_theorem_when_disallowed() {
        let mut arena = ModArena::new();
        let name = arena.intern_name(ModName::Str(0, "T".into()));
        let l0 = arena.push_level(ModLevel::Zero);
        let prop = arena.push_expr(ModExpr::Sort(l0));
        let dm = DecodedMod {
            consts: vec![ModConst {
                name,
                lparams: Vec::new(),
                ty: prop,
                unsafe_: false,
                kind: ModKind::ThmOmitted { all: vec![name] },
                used_consts: Vec::new(),
            }],
            arena,
            unexposed_defs: Vec::new(),
        };
        let mut bytes = Vec::new();
        {
            let mut w = WireWriter::new(&mut bytes);
            w.write_module(0, &dm).unwrap();
        }

        // Disallowed (`--fresh` or target module): omitted proof must be refused.
        let one = std::num::NonZeroUsize::new(1).unwrap();
        let mut input = Input::new(one);
        let mut k_names = vec![0u32];
        let mut k_levels = vec![input.level(KUniv::Zero)];
        let err = match WireReader::new(&bytes[..]).next_module(&mut input, &mut k_names, &mut k_levels, 0, false) {
            Err(e) => e,
            Ok(_) => panic!("expected omitted theorem proof to be refused"),
        };
        assert!(err.contains("omit a required theorem proof"), "{err}");

        // Allowed (default-mode non-target import): omitted proof is accepted.
        let mut input2 = Input::new(one);
        let mut k_names2 = vec![0u32];
        let mut k_levels2 = vec![input2.level(KUniv::Zero)];
        match WireReader::new(&bytes[..]).next_module(&mut input2, &mut k_names2, &mut k_levels2, 0, true) {
            Ok(StreamEvent::Module(m)) => {
                assert_eq!(m.consts.len(), 1);
                assert!(matches!(m.consts[0].kind, ModKind::ThmOmitted { .. }));
            }
            Ok(StreamEvent::Eof { .. }) => panic!("expected module event"),
            Err(e) => panic!("expected omitted import proof to be accepted: {e}"),
        }
    }

    #[test]
    fn part_consistency_rejects_mismatched_body() {
        let mut arena = ModArena::new();
        let f = arena.intern_name(ModName::Str(0, "f".into()));
        let l0 = arena.push_level(ModLevel::Zero);
        let prop = arena.push_expr(ModExpr::Sort(l0));
        let v1 = arena.push_expr(ModExpr::Nat(1));
        let v2 = arena.push_expr(ModExpr::Nat(2));
        let priv_c = ModConst {
            name: f,
            lparams: vec![],
            ty: prop,
            kind: ModKind::Def { value: v2, hints: Hints::Opaque, all: vec![f], partial: false },
            unsafe_: false,
            used_consts: vec![],
        };
        let exp_mismatch = ModConst {
            name: f,
            lparams: vec![],
            ty: prop,
            kind: ModKind::Def { value: v1, hints: Hints::Opaque, all: vec![f], partial: false },
            unsafe_: false,
            used_consts: vec![],
        };
        let exp_stub = ModConst {
            name: f,
            lparams: vec![],
            ty: prop,
            kind: ModKind::Axiom,
            unsafe_: false,
            used_consts: vec![],
        };
        let mut priv_map = FxHashMap::default();
        priv_map.insert(f, &priv_c);

        assert!(verify_mod_part_constant(&arena, "M", "exported", &exp_stub, &priv_map).is_ok());
        assert!(verify_mod_part_constant(&arena, "M", "exported", &exp_mismatch, &priv_map).is_err());
    }

    #[test]
    fn unsafe_bit_on_theorem_or_quotient_is_rejected() {
        // 1. Parent wire reader rejects unsafe=true on Thm, ThmOmitted, and Quot.
        let one = std::num::NonZeroUsize::new(1).unwrap();
        for kind_fn in [
            |name, prop| ModKind::Thm { value: prop, all: vec![name] },
            |name, _prop| ModKind::ThmOmitted { all: vec![name] },
            |_name, _prop| ModKind::Quot(0),
        ] {
            let mut arena = ModArena::new();
            let name = arena.intern_name(ModName::Str(0, "Bad".into()));
            let l0 = arena.push_level(ModLevel::Zero);
            let prop = arena.push_expr(ModExpr::Sort(l0));
            let dm = DecodedMod {
                consts: vec![ModConst {
                    name,
                    lparams: Vec::new(),
                    ty: prop,
                    unsafe_: true,
                    kind: kind_fn(name, prop),
                    used_consts: Vec::new(),
                }],
                arena,
                unexposed_defs: Vec::new(),
            };
            let mut bytes = Vec::new();
            WireWriter::new(&mut bytes).write_module(0, &dm).unwrap();
            let mut input = Input::new(one);
            let mut k_names = vec![0u32];
            let mut k_levels = vec![input.level(KUniv::Zero)];
            let err = match WireReader::new(&bytes[..]).next_module(&mut input, &mut k_names, &mut k_levels, 0, true) {
                Err(e) => e,
                Ok(_) => panic!("expected unsafe theorem/quotient on wire to be refused"),
            };
            assert!(err.contains("unsafe flag set on theorem or quotient"), "{err}");
        }

        // 2. `.oleap` ConstSection raw decoders (full, cone index, and subset) reject a theorem
        //    or quotient record whose serialized flags word carries bit 8 (`unsafe`), constructed
        //    by flipping bit 8 directly in the serialized section bytes.
        let mut st = crate::env::Store::empty();
        let env = crate::env::Env::new(Vec::new());
        let prop = st.prop();
        let bad_thm_name = st.names.of("BadThm");
        let bad_quot_name = st.names.of("BadQuot");
        let bad_thm = crate::env::Const {
            name: bad_thm_name,
            lparams: vec![],
            ty: prop,
            kind: crate::env::Kind::Thm { value: crate::env::LazyExpr::ready(prop), all: crate::env::Block::Alone },
            unsafe_: false,
        };
        let bad_quot = crate::env::Const {
            name: bad_quot_name,
            lparams: vec![],
            ty: prop,
            kind: crate::env::Kind::Quot(0),
            unsafe_: false,
        };
        for (label, c) in [("thm", &bad_thm), ("quot", &bad_quot)] {
            let mut bytes = crate::build::const_section::write(&st, &[c], &env);
            // Flip bit 8 (`1 << 8`) in constant 0's flags word.
            let u32_at = |b: &[u8], off: usize| u32::from_le_bytes(b[off..off + 4].try_into().unwrap()) as usize;
            let off_const_offsets = u32_at(&bytes, 8 + 20 * 4);
            let off_const_records = u32_at(&bytes, 8 + 21 * 4);
            let rec_off = off_const_records + u32_at(&bytes, off_const_offsets);
            let n_lparams = u32_at(&bytes, rec_off + 4);
            let flags_off = rec_off + 8 + (n_lparams + 1) * 4;
            let new_flags = u32::from_le_bytes(bytes[flags_off..flags_off + 4].try_into().unwrap()) | (1 << 8);
            bytes[flags_off..flags_off + 4].copy_from_slice(&new_flags.to_le_bytes());

            let sec = crate::build::const_section::ConstSection::parse(&bytes).unwrap();
            let err_raw = sec.raw_const_record(0).err().expect("raw_const_record must reject unsafe flag");
            assert!(err_raw.contains("unsafe flag"), "{label}: {err_raw}");
            let err_idx = sec.raw_const_index_entry(0).err().expect("raw_const_index_entry must reject unsafe flag");
            assert!(err_idx.contains("unsafe flag"), "{label}: {err_idx}");

            // Store as a real `.oleap` set (`modules.txt` + `artifacts/<hash>.oleap`) and run
            // full, index, subset decoders plus end-to-end `run_isolated_check` and
            // `run_isolated_check_for_lake_check` via the real sandboxed child.
            let tmp = std::env::temp_dir().join(format!(
                "leap-unsafe-{label}-{}-{}",
                std::process::id(),
                std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
            ));
            let arts = tmp.join("artifacts");
            std::fs::create_dir_all(&arts).unwrap();
            let hdr = crate::artifact::Header {
                module: "BadMod".into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: Vec::new(),
            };
            let hash = crate::kernel::recorded::store_for_test(&arts, &hdr, &[], &[(crate::artifact::Section::Constants, &bytes)]).unwrap();
            std::fs::write(tmp.join("modules.txt"), format!("BadMod {}\n", crate::artifact::hex(&hash))).unwrap();
            let art_path = crate::artifact::path(&arts, &hash);
            let art = crate::artifact::Artifact::open(&arts, &hash).unwrap();
            assert!(
                decode_oleap_mod_direct("BadMod", &art_path, &hash, false).is_err(),
                "{label}: decode_oleap_mod_direct must fail"
            );
            assert!(scan_oleap_index_from_art("BadMod", &art).is_err(), "{label}: scan_oleap_index_from_art must fail");
            let src = ChildModSource::Oleap { path: art_path, hash };
            assert!(
                decode_subset_child("BadMod", &src, &[0], false, None).is_err(),
                "{label}: decode_subset_child must fail"
            );
            let _ = std::fs::remove_dir_all(&tmp);
        }
    }

    // The unit-test executable runs libtest, not --leanchecker-decode-child.
    pub(super) fn decoder_exe() -> Option<PathBuf> {
        std::env::current_exe().ok()?.ancestors().map(|d| d.join("leap-elab")).find(|p| p.is_file())
    }

    #[test]
    fn sandboxed_check_leaves_the_build_set_to_the_decoder() {
        use std::os::unix::fs::symlink;
        let root = leap_sys::fs::create_private_dir(&std::env::temp_dir(), "leap-check").unwrap();
        let set = root.join("set");
        fs::create_dir(&set).unwrap();
        symlink("..", set.join("artifacts")).unwrap();
        fs::write(set.join("format"), crate::artifact::hex(&crate::artifact::toolchain())).unwrap();
        fs::write(set.join("head.jsonl"), "").unwrap();
        fs::write(set.join(super::super::deps::BUILTIN_PARSER), "").unwrap();
        fs::write(set.join("modules.txt"), "").unwrap();
        symlink("../readers", set.join(".readers.lock")).unwrap();
        symlink("../update", set.join(".update.lock")).unwrap();
        let req = DecodeRequest {
            fresh: true, skip_import_thm_proofs: false, targets: vec!["A".into()],
            oleap_set_dir: Some(set.clone()), lean_path: vec![], release_core_dir: None,
            report_target_err: false, decode_threads: None, sandbox_ro_paths: Some(vec![set.clone()]),
        };
        assert!(super::super::deps::DependencySet::is_complete(&set));
        let sandbox = leap_sys::sandbox::probe_available().is_ok() && decoder_exe().is_some();
        let check = || run_isolated_check_for_lake_check(&req, &[]).err().expect("check must fail");
        let denied = io::Error::from_raw_os_error(libc::EACCES);
        if sandbox {
            // An empty manifest reaches the decoder without taking either lock.
            assert_eq!(check(), "unknown module 'A'");

            // Reading the external file would give a format error, not a denied open.
            let hash = [1; 32];
            fs::write(set.join("modules.txt"), format!("A {}\n", crate::artifact::hex(&hash))).unwrap();
            fs::write(crate::artifact::path(&root, &hash), b"invalid artifact").unwrap();
            let path = crate::artifact::path(&set.join("artifacts"), &hash);
            assert_eq!(check(), format!("A: {}: {denied}", path.display()));
        } else {
            complete_oleap_set_for_request(&req).unwrap();
        }
        assert!(!root.join("readers").exists() && !root.join("update").exists());

        // An incomplete set must not trigger even the fallback manifest read in the parent.
        fs::remove_file(set.join("format")).unwrap();
        fs::remove_file(set.join("modules.txt")).unwrap();
        fs::write(root.join("outside"), "A outside-field").unwrap();
        symlink("../outside", set.join("modules.txt")).unwrap();
        if sandbox {
            assert_eq!(check(), format!("{}: {denied}", set.join("modules.txt").display()));
        } else {
            complete_oleap_set_for_request(&req).unwrap();
        }
        let err = load_set_index(&set).unwrap_err();
        assert!(err.contains("invalid artifact hash") && !err.contains("outside-field"));
        fs::remove_dir_all(root).unwrap();
    }

    // A short scripted reply still goes through the child's pipe, exit check and restart logic.
    fn decoder_reply(bytes: &[u8]) -> Result<DecoderStream, String> {
        let mut child = Command::new("cat").stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(bytes).unwrap();
        let reader = WireReader::new(BufReader::new(child.stdout.take().unwrap()));
        Ok((child, reader))
    }

    fn check_decoder_requests(req: &DecodeRequest, hash: Hash, module: &DecodedMod) {
        let req = DecodeRequest { targets: vec!["Dep".into(), "Top".into()], ..req.clone() };
        let rejected = |replies: &[&[u8]], reason: &str| {
            let mut replies = replies.iter();
            let result = run_isolated_check_inner(&req, false, true, Some(&["P", "h"]), std::num::NonZeroUsize::MIN,
                |_| decoder_reply(replies.next().expect("unexpected decoder restart")));
            let err = result.err().expect("decoder request accepted");
            assert!(err.contains(reason), "{err}");
            assert!(replies.next().is_none());
        };
        let request = |bytes: &[u8]| {
            let mut buf = vec![TAG_PARTIAL];
            WireWriter::new(&mut buf).bytes(bytes).unwrap();
            buf
        };
        rejected(&[&request(&[])], "empty decoder artifact request");
        rejected(&[&request(&hash[..31])], "invalid decoder artifact hashes");
        rejected(&[&request(&[0; 32])], "no record of a partial artifact");
        // Refuse the length before reading the payload or looking up any records.
        let mut oversized = vec![TAG_PARTIAL];
        WireWriter::new(&mut oversized).u32(((MAX_PARTIAL_HASHES + 1) * size_of::<Hash>()) as u32).unwrap();
        rejected(&[&oversized], "too many decoder artifact hashes");

        // The first request names an artifact completed concurrently. Two sibling modules
        // declaring the same axiom force the flat replay to restart with exact views.
        let known = request(&hash);
        let mut siblings = encode_header(&[("Dep", false, true), ("Top", false, true)]);
        let mut writer = WireWriter::new(&mut siblings);
        writer.write_module(0, module).unwrap();
        writer.write_module(1, module).unwrap();
        writer.write_eof(2, 0, 0, 0).unwrap();
        rejected(&[&known, &known], "more than once per check");
        rejected(&[&known, &siblings, &known], "more than once per check");
    }

    #[test]
    fn complete_oleap_set_completes_for_fresh_and_skips_import_proofs_in_default() {
        let name = "build::leanchecker_stream::tests::complete_oleap_set_completes_for_fresh_and_skips_import_proofs_in_default";
        super::super::partial::tests::in_home(name, 0, &[], || {
            let cache = crate::artifact::user_cache();
            let store = cache.join("artifacts");
            let root = cache.parent().unwrap().join("lc-partial-test");
            let served = root.join("served");
            std::fs::create_dir_all(&served).unwrap();
            let url = format!("{}/pack", super::super::dependency_cache::tests::serve(served.clone()));

            // Build Dep (with a theorem proof so it splits cleanly into prefix + deferred suffix)
            // and Top (importing Dep).
            let mut st = crate::env::Store::empty();
            let (p_name, h_name, t_name) = (st.names.of("P"), st.names.of("h"), st.names.of("T"));
            let prop = st.prop();
            let pe = st.cnst(p_name, &[]);
            let he = st.cnst(h_name, &[]);
            let p_ax = crate::env::Const {
                name: p_name,
                lparams: vec![],
                ty: prop,
                kind: crate::env::Kind::Axiom,
                unsafe_: false,
            };
            let h_ax = crate::env::Const {
                name: h_name,
                lparams: vec![],
                ty: pe,
                kind: crate::env::Kind::Axiom,
                unsafe_: false,
            };
            let thm = crate::env::Const {
                name: t_name,
                lparams: vec![],
                ty: pe,
                kind: crate::env::Kind::Thm {
                    value: crate::env::LazyExpr::ready(he),
                    all: crate::env::Block::Alone,
                },
                unsafe_: false,
            };
            let dep_consts = crate::build::const_section::write(&st, &[&p_ax, &h_ax, &thm], &crate::env::Env::new(Vec::new()));
            let dep_hdr = crate::artifact::Header {
                module: "Dep".into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: vec![],
            };
            let dep_hash = crate::kernel::recorded::store_for_test(
                &store,
                &dep_hdr,
                &[],
                &[
                    (ArtifactSection::Constants, &dep_consts),
                    (ArtifactSection::Records, b"records"),
                    (ArtifactSection::Module, br#"{"imports":[],"parser":null,"visibility":{},"renames":[],"recursion":null}"#),
                    (ArtifactSection::Kernel, b"kernel"),
                ],
            )
            .unwrap();

            let top_consts = crate::build::const_section::write(&st, &[], &crate::env::Env::new(Vec::new()));
            let top_hdr = crate::artifact::Header {
                module: "Top".into(),
                origin: crate::artifact::Origin::Built,
                base: [0; 32],
                direct: vec![crate::artifact::DirectImport {
                    module: "Dep".into(),
                    public: true,
                    all: true,
                    meta: false,
                }],
            };
            let top_hash = crate::kernel::recorded::store_for_test(
                &store,
                &top_hdr,
                &[],
                &[
                    (ArtifactSection::Constants, &top_consts),
                    (ArtifactSection::Records, b"records"),
                    (ArtifactSection::Module, br#"{"imports":[],"parser":null,"visibility":{},"renames":[],"recursion":null}"#),
                    (ArtifactSection::Kernel, b"kernel"),
                ],
            )
            .unwrap();

            let (dep_partial_store, dep_whole_bytes, frame) =
                super::super::partial::tests::install(&cache, &dep_hash, &url, false);
            let top_store_path = crate::artifact::path(&store, &top_hash);

            let mk_set = |dir: &Path| {
                let arts = dir.join("artifacts");
                std::fs::create_dir_all(&arts).unwrap();
                std::fs::write(dir.join("format"), format!("{}\n", crate::artifact::hex(&crate::artifact::toolchain()))).unwrap();
                std::fs::write(
                    dir.join("modules.txt"),
                    format!("Dep {}\nTop {}\n", crate::artifact::hex(&dep_hash), crate::artifact::hex(&top_hash)),
                )
                .unwrap();
                std::fs::write(dir.join("head.jsonl"), "").unwrap();
                std::fs::write(dir.join("builtin-parser.json"), "{}").unwrap();
                let dep_dst = crate::artifact::path(&arts, &dep_hash);
                let top_dst = crate::artifact::path(&arts, &top_hash);
                std::fs::hard_link(&dep_partial_store, &dep_dst).unwrap();
                std::fs::hard_link(&top_store_path, &top_dst).unwrap();
                dep_dst
            };

            let set_live = root.join("set-live");
            let set_stale = root.join("set-stale");
            let dep_live = mk_set(&set_live);
            let dep_stale = mk_set(&set_stale);

            // 1. Default mode (`skip_import_thm_proofs: true`) with target `Top` leaves partial import `Dep`
            //    untouched (no pack served yet) and still decodes `Dep`'s non-proof prefix cleanly.
            let default_req = DecodeRequest {
                fresh: false,
                skip_import_thm_proofs: true,
                targets: vec!["Top".into()],
                oleap_set_dir: Some(set_live.clone()),
                lean_path: vec![],
                release_core_dir: None,
                report_target_err: false,
                decode_threads: None,
                sandbox_ro_paths: None,
            };
            complete_oleap_set_for_request(&default_req).unwrap();
            assert!(crate::artifact::Artifact::map(&dep_live, &dep_hash).unwrap().is_partial());
            let dm = decode_oleap_mod_direct("Dep", &dep_live, &dep_hash, true).unwrap();
            assert_eq!(dm.consts.len(), 3);

            // 2. `leanchecker --fresh` completes `Dep` in place before starting the decoder.
            std::fs::write(served.join("pack"), &frame).unwrap();
            let fresh_req = DecodeRequest { fresh: true, skip_import_thm_proofs: false, ..default_req.clone() };
            complete_oleap_set_for_request(&fresh_req).unwrap();
            assert!(!crate::artifact::Artifact::map(&dep_live, &dep_hash).unwrap().is_partial());
            assert_eq!(std::fs::read(&dep_live).unwrap(), dep_whole_bytes);
            let dm_full = decode_oleap_mod_direct("Dep", &dep_live, &dep_hash, false).unwrap();
            assert_eq!(dm_full.consts.len(), 3);

            // 3. Stale set hard-linked to the old partial inode after `~/.cache/leap/artifacts/<hash>` was
            //    already completed links the whole artifact into the set without touching the network.
            std::fs::remove_file(served.join("pack")).unwrap();
            assert!(crate::artifact::Artifact::map(&dep_stale, &dep_hash).unwrap().is_partial());
            let stale_req = DecodeRequest { oleap_set_dir: Some(set_stale), ..fresh_req };
            complete_oleap_set_for_request(&stale_req).unwrap();
            assert!(!crate::artifact::Artifact::map(&dep_stale, &dep_hash).unwrap().is_partial());
            assert_eq!(std::fs::read(&dep_stale).unwrap(), dep_whole_bytes);

            // 4. The sandboxed decoder requests the deferred proof by hash. The parent
            //    completes only its cache, and replay uses it despite the stale set link.
            super::super::partial::tests::install(&cache, &dep_hash, &url, false);
            let check_set = root.join("set-check");
            let dep_check = mk_set(&check_set);
            let check_req = DecodeRequest {
                targets: vec!["Dep".into()], oleap_set_dir: Some(check_set.clone()),
                sandbox_ro_paths: Some(vec![check_set, cache.clone()]), ..stale_req
            };
            // Two names for the same prefix must cost the parent only one lookup.
            let hex = crate::artifact::hex(&dep_hash);
            fs::write(check_req.oleap_set_dir.as_ref().unwrap().join("modules.txt"), format!("Dep {hex}\nAlias {hex}\n")).unwrap();
            let mut aliases = check_req.clone();
            aliases.targets.push("Alias".into());
            let mut request = Vec::new();
            run_decode_child(aliases, &mut WireWriter::new(&mut request)).unwrap();
            let mut reader = WireReader::new(&request[..]);
            assert_eq!(reader.u8().unwrap(), TAG_PARTIAL);
            assert_eq!(reader.bytes().unwrap(), dep_hash);
            assert!(reader.r.is_empty());

            fs::write(served.join("pack"), &frame).unwrap();
            let result = if leap_sys::sandbox::probe_available().is_ok() && decoder_exe().is_some() {
                run_isolated_check_for_lake_check(&check_req, &["P", "h"]).unwrap()
            } else {
                run_isolated_check_inner(&check_req, false, true, Some(&["P", "h"]), std::num::NonZeroUsize::MIN, |req| {
                    let mut bytes = Vec::new();
                    run_decode_child(req.clone(), &mut WireWriter::new(&mut bytes))?;
                    decoder_reply(&bytes)
                }).unwrap()
            };
            assert!(result.illegal_axioms.is_empty() && result.kernel_error.is_none());
            assert_eq!(fs::read(&dep_partial_store).unwrap(), dep_whole_bytes);
            assert!(Artifact::map(&dep_check, &dep_hash).unwrap().is_partial());
            check_decoder_requests(&check_req, dep_hash, &dm_full);
        });
    }

    #[test]
    fn crafted_unimported_axiom_triggers_views_and_is_rejected() {
        fn build_stream(mods: &[(&str, DecodedMod)]) -> Vec<u8> {
            let hdr_specs: Vec<(&str, bool, bool)> = mods.iter().map(|(n, _)| (*n, false, true)).collect();
            let mut bytes = encode_header(&hdr_specs);
            let mut w = WireWriter::new(&mut bytes);
            for (i, (_, dm)) in mods.iter().enumerate() {
                w.write_module(i as u32, dm).unwrap();
            }
            w.write_eof(mods.len() as u32, 0, 0, 0).unwrap();
            bytes
        }

        fn mk_unused_axiom_mod(ax_name: &str) -> DecodedMod {
            let mut arena = ModArena::new();
            let n = arena.intern_name(ModName::Str(0, ax_name.into()));
            let l0 = arena.push_level(ModLevel::Zero);
            let prop = arena.push_expr(ModExpr::Sort(l0));
            let b0 = arena.push_expr(ModExpr::BVar(0));
            let false_ty = arena.push_expr(ModExpr::Pi(prop, b0, 0, 0)); // ∀ (p : Prop), p
            DecodedMod {
                consts: vec![ModConst {
                    name: n,
                    lparams: vec![],
                    ty: false_ty,
                    kind: ModKind::Axiom,
                    unsafe_: false,
                    used_consts: vec![],
                }],
                arena,
                unexposed_defs: vec![],
            }
        }

        fn mk_crafted_use_mod(thm_name: &str, ax_name: &str) -> DecodedMod {
            let mut arena = ModArena::new();
            let tn = arena.intern_name(ModName::Str(0, thm_name.into()));
            let an = arena.intern_name(ModName::Str(0, ax_name.into()));
            let l0 = arena.push_level(ModLevel::Zero);
            let prop = arena.push_expr(ModExpr::Sort(l0));
            let b0 = arena.push_expr(ModExpr::BVar(0));
            let false_ty = arena.push_expr(ModExpr::Pi(prop, b0, 0, 0));
            let ax_ref = arena.push_expr(ModExpr::Const(an, 0, 0));
            DecodedMod {
                consts: vec![ModConst {
                    name: tn,
                    lparams: vec![],
                    ty: false_ty,
                    kind: ModKind::Thm { value: ax_ref, all: vec![tn] },
                    unsafe_: false,
                    used_consts: vec![an],
                }],
                arena,
                unexposed_defs: vec![],
            }
        }

        fn mk_honest_def_sibling_mod(def_name: &str, thm_name: &str) -> DecodedMod {
            let mut arena = ModArena::new();
            let dn = arena.intern_name(ModName::Str(0, def_name.into()));
            let tn = arena.intern_name(ModName::Str(0, thm_name.into()));
            let l0 = arena.push_level(ModLevel::Zero);
            let prop = arena.push_expr(ModExpr::Sort(l0));
            let b0 = arena.push_expr(ModExpr::BVar(0));
            let false_ty = arena.push_expr(ModExpr::Pi(prop, b0, 0, 0));
            let def_ref = arena.push_expr(ModExpr::Const(dn, 0, 0));
            let id_ty = arena.push_expr(ModExpr::Pi(def_ref, def_ref, 0, 0)); // foo → foo
            let id_val = arena.push_expr(ModExpr::Lam(def_ref, b0, 0, 0)); // fun h => h
            DecodedMod {
                consts: vec![
                    ModConst {
                        name: dn,
                        lparams: vec![],
                        ty: prop,
                        kind: ModKind::Def { value: false_ty, hints: Hints::Opaque, all: vec![dn], partial: false },
                        unsafe_: false,
                        used_consts: vec![],
                    },
                    ModConst {
                        name: tn,
                        lparams: vec![],
                        ty: id_ty,
                        kind: ModKind::Thm { value: id_val, all: vec![tn] },
                        unsafe_: false,
                        used_consts: vec![dn],
                    },
                ],
                arena,
                unexposed_defs: vec![],
            }
        }

        let one = std::num::NonZeroUsize::new(1).unwrap();
        let run_flat_and_views = |bytes: &[u8], targets: &[&str], allowed: &[&str]| -> (bool, AxiomCheckResult) {
            let req = DecodeRequest {
                fresh: true,
                skip_import_thm_proofs: false,
                targets: targets.iter().map(|s| (*s).to_string()).collect(),
                oleap_set_dir: None,
                lean_path: vec![],
                release_core_dir: None,
                report_target_err: false,
                decode_threads: Some(1),
                sandbox_ro_paths: None,
            };
            let mut r1 = WireReader::new(bytes);
            let h1 = r1.read_header(&req.targets).unwrap();
            match replay_flat_stream(&mut r1, h1, &req, false, true, Instant::now(), false, one, Some(allowed), |_| Ok(())).unwrap() {
                FlatStreamOutcome::Done(res) => (false, res),
                FlatStreamOutcome::NeedViewsFallback => {
                    let mut r2 = WireReader::new(bytes);
                    let h2 = r2.read_header(&req.targets).unwrap();
                    let res = replay_views_stream(&mut r2, h2, &req, false, true, Instant::now(), false, one, Some(allowed), |_| Ok(())).unwrap();
                    (true, res)
                }
            }
        };

        // 1. Crafted artifact: `A` declares unused `axiom cheat`, `M` (not importing `A`) declares
        //    `theorem bad := cheat`. Flat mode must fall back to views, and views must reject `bad`.
        let hostile = build_stream(&[("A", mk_unused_axiom_mod("cheat")), ("M", mk_crafted_use_mod("bad", "cheat"))]);
        // A restart must close a stalled writer before joining the reader. The child
        // emits a byte after a deadline so a missing cancellation fails instead of hanging.
        {
            struct StalledPipe(std::process::ChildStdout);
            impl Read for StalledPipe {
                fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                    let n = self.0.read(buf)?;
                    assert_eq!(n, 0, "decoder was not cancelled");
                    Ok(n)
                }
            }
            let mut child = Command::new("python3").args(["-c", "import time; time.sleep(20); print(1)"])
                .stdout(Stdio::piped()).spawn().unwrap();
            let pipe = StalledPipe(child.stdout.take().unwrap());
            let decoder = Decoder(Some(child));
            let mut eof = Vec::new();
            WireWriter::new(&mut eof).write_eof(2, 0, 0, 0).unwrap();
            let mut reader = WireReader::new(hostile.strip_suffix(&eof[..]).unwrap().chain(pipe));
            let req = DecodeRequest {
                fresh: true, skip_import_thm_proofs: false, targets: vec!["A".into(), "M".into()],
                oleap_set_dir: None, lean_path: vec![], release_core_dir: None, report_target_err: false,
                decode_threads: Some(1), sandbox_ro_paths: None,
            };
            let header = reader.read_header(&req.targets).unwrap();
            let outcome = replay_flat_stream(
                &mut reader, header, &req, false, true, Instant::now(), false, one, Some(&[]),
                move |_| { drop(decoder); panic!("unexpected EOF") },
            ).unwrap();
            assert!(matches!(outcome, FlatStreamOutcome::NeedViewsFallback));
        }
        for allowed in [&[][..], &["cheat"][..]] {
            let (fell_back, res) = run_flat_and_views(&hostile, &["A", "M"], allowed);
            assert!(fell_back, "flat mode must fall back to views on out-of-scope axiom ref (allowed={allowed:?})");
            let err = res.kernel_error.as_deref().expect("views mode must reject unimported axiom ref");
            assert!(err.contains("unknown constant 'cheat'"), "unexpected error: {err}");
        }

        // 2. Honest sibling: `A` declares unused `axiom foo`, `B` (not importing `A`) declares
        //    `def foo` + `theorem ok : foo → foo`. Both orders fall back to views and are accepted.
        let order_ab = build_stream(&[("A", mk_unused_axiom_mod("foo")), ("B", mk_honest_def_sibling_mod("foo", "ok"))]);
        let order_ba = build_stream(&[("B", mk_honest_def_sibling_mod("foo", "ok")), ("A", mk_unused_axiom_mod("foo"))]);
        for (label, stream, targets) in [
            ("A,B", &order_ab[..], &["A", "B"][..]),
            ("B,A", &order_ba[..], &["B", "A"][..]),
        ] {
            let (fell_back, res) = run_flat_and_views(stream, targets, &[]);
            assert!(fell_back, "{label}: flat mode must fall back to views");
            assert!(res.kernel_error.is_none(), "{label}: unexpected kernel error: {:?}", res.kernel_error);
            assert!(res.illegal_axioms.is_empty(), "{label}: unexpected illegal axioms: {:?}", res.illegal_axioms);
            assert!(res.used_axioms.is_empty(), "{label}: unexpected used axioms: {:?}", res.used_axioms);
        }
    }

    /// Build a minimal valid `.olean` file containing one `ConstantInfo.axiomInfo` constant
    /// named `const_name` whose type is `Expr.const(ref_name, [])`, matching `SafeOlean`'s exact
    /// header, alignment, DAG-order, and trailer checks.
    fn make_single_axiom_olean(const_name: &str, ref_name: &str, is_module: bool) -> Vec<u8> {
        const HEADER: usize = 88;
        const DATA_OFFSET: usize = HEADER + 8;
        const BASE: u64 = 0x1000_0000;
        const SCALAR_ZERO: u64 = 1; // tagged scalar 0 (Name.anonymous / List.nil)

        let mut data: Vec<u8> = vec![0u8; 8]; // slot for root pointer at DATA_OFFSET
        let push_align = |buf: &mut Vec<u8>| {
            while buf.len() % 8 != 0 {
                buf.push(0);
            }
        };
        let ptr_of = |off_in_data: usize| -> u64 { BASE + (DATA_OFFSET + off_in_data) as u64 };
        let push_string = |buf: &mut Vec<u8>, s: &str| -> u64 {
            push_align(buf);
            let off = buf.len();
            let n = s.len() + 1;
            let cap = (n + 7) & !7;
            buf.resize(off + 32 + cap, 0);
            buf[off + 7] = 249; // STRING_TAG
            buf[off + 8..off + 16].copy_from_slice(&(n as u64).to_le_bytes());
            buf[off + 16..off + 24].copy_from_slice(&(cap as u64).to_le_bytes());
            buf[off + 24..off + 32].copy_from_slice(&(s.chars().count() as u64).to_le_bytes());
            buf[off + 32..off + 32 + s.len()].copy_from_slice(s.as_bytes());
            ptr_of(off)
        };
        let push_name_str = |buf: &mut Vec<u8>, s_ptr: u64| -> u64 {
            push_align(buf);
            let off = buf.len();
            buf.resize(off + 32, 0);
            buf[off + 4..off + 6].copy_from_slice(&32u16.to_le_bytes());
            buf[off + 6] = 2; // objs
            buf[off + 7] = 1; // Name.str
            buf[off + 8..off + 16].copy_from_slice(&SCALAR_ZERO.to_le_bytes());
            buf[off + 16..off + 24].copy_from_slice(&s_ptr.to_le_bytes());
            ptr_of(off)
        };

        // Empty array (24 bytes)
        let empty_arr_off = data.len();
        data.resize(empty_arr_off + 24, 0);
        data[empty_arr_off + 7] = 246; // ARRAY_TAG
        let empty_arr_ptr = ptr_of(empty_arr_off);

        let const_str_ptr = push_string(&mut data, const_name);
        let const_name_ptr = push_name_str(&mut data, const_str_ptr);
        let ref_str_ptr = push_string(&mut data, ref_name);
        let ref_name_ptr = push_name_str(&mut data, ref_str_ptr);

        // Expr.const(ref_name, []): tag=4, objs=2, cs_sz=32
        let expr_off = data.len();
        data.resize(expr_off + 32, 0);
        data[expr_off + 4..expr_off + 6].copy_from_slice(&32u16.to_le_bytes());
        data[expr_off + 6] = 2;
        data[expr_off + 7] = 4;
        data[expr_off + 8..expr_off + 16].copy_from_slice(&ref_name_ptr.to_le_bytes());
        data[expr_off + 16..expr_off + 24].copy_from_slice(&SCALAR_ZERO.to_le_bytes());
        let expr_ptr = ptr_of(expr_off);

        // ConstantVal(const_name, [], expr): tag=0, objs=3, cs_sz=32
        let cv_off = data.len();
        data.resize(cv_off + 32, 0);
        data[cv_off + 4..cv_off + 6].copy_from_slice(&32u16.to_le_bytes());
        data[cv_off + 6] = 3;
        data[cv_off + 7] = 0;
        data[cv_off + 8..cv_off + 16].copy_from_slice(&const_name_ptr.to_le_bytes());
        data[cv_off + 16..cv_off + 24].copy_from_slice(&SCALAR_ZERO.to_le_bytes());
        data[cv_off + 24..cv_off + 32].copy_from_slice(&expr_ptr.to_le_bytes());
        let cv_ptr = ptr_of(cv_off);

        // AxiomVal(cv, isUnsafe=false): tag=0, objs=1, cs_sz=17 (padded to 24)
        let ax_off = data.len();
        data.resize(ax_off + 24, 0);
        data[ax_off + 4..ax_off + 6].copy_from_slice(&17u16.to_le_bytes());
        data[ax_off + 6] = 1;
        data[ax_off + 7] = 0;
        data[ax_off + 8..ax_off + 16].copy_from_slice(&cv_ptr.to_le_bytes());
        let ax_ptr = ptr_of(ax_off);

        // ConstantInfo.axiomInfo(ax): tag=0, objs=1, cs_sz=16
        let ci_off = data.len();
        data.resize(ci_off + 16, 0);
        data[ci_off + 4..ci_off + 6].copy_from_slice(&16u16.to_le_bytes());
        data[ci_off + 6] = 1;
        data[ci_off + 7] = 0;
        data[ci_off + 8..ci_off + 16].copy_from_slice(&ax_ptr.to_le_bytes());
        let ci_ptr = ptr_of(ci_off);

        // Array[const_name] and Array[const_info] (32 bytes each)
        let names_arr_off = data.len();
        data.resize(names_arr_off + 32, 0);
        data[names_arr_off + 7] = 246;
        data[names_arr_off + 8..names_arr_off + 16].copy_from_slice(&1u64.to_le_bytes());
        data[names_arr_off + 16..names_arr_off + 24].copy_from_slice(&1u64.to_le_bytes());
        data[names_arr_off + 24..names_arr_off + 32].copy_from_slice(&const_name_ptr.to_le_bytes());
        let names_arr_ptr = ptr_of(names_arr_off);

        let consts_arr_off = data.len();
        data.resize(consts_arr_off + 32, 0);
        data[consts_arr_off + 7] = 246;
        data[consts_arr_off + 8..consts_arr_off + 16].copy_from_slice(&1u64.to_le_bytes());
        data[consts_arr_off + 16..consts_arr_off + 24].copy_from_slice(&1u64.to_le_bytes());
        data[consts_arr_off + 24..consts_arr_off + 32].copy_from_slice(&ci_ptr.to_le_bytes());
        let consts_arr_ptr = ptr_of(consts_arr_off);

        // ModuleData: tag=0, objs=7, cs_sz=72
        let root_off = data.len();
        data.resize(root_off + 72, 0);
        data[root_off + 4..root_off + 6].copy_from_slice(&72u16.to_le_bytes());
        data[root_off + 6] = 7;
        data[root_off + 7] = 0;
        let fields = [
            empty_arr_ptr,
            names_arr_ptr,
            consts_arr_ptr,
            empty_arr_ptr,
            empty_arr_ptr,
            empty_arr_ptr,
            empty_arr_ptr,
        ];
        for (f, ptr) in fields.into_iter().enumerate() {
            let p = root_off + 8 + f * 8;
            data[p..p + 8].copy_from_slice(&ptr.to_le_bytes());
        }
        data[root_off + 8 + 7 * 8] = u8::from(is_module);

        // Root pointer at data[0..8]
        let root_ptr = ptr_of(root_off);
        data[0..8].copy_from_slice(&root_ptr.to_le_bytes());

        let data_size = data.len();
        let mut buf = vec![0u8; DATA_OFFSET + data_size + 8];
        buf[0..5].copy_from_slice(b"olean");
        buf[5] = lean_rt::region::OLEAN_VERSION; // VERSION
        buf[6] = 0; // flags (no GMP in 4.38+)
        let ver = STOCK_TOOLCHAIN.version.as_bytes();
        buf[7..7 + ver.len()].copy_from_slice(ver);
        buf[40..80].copy_from_slice(STOCK_TOOLCHAIN.githash.as_bytes());
        buf[80..88].copy_from_slice(&BASE.to_le_bytes());
        buf[HEADER..DATA_OFFSET].copy_from_slice(&(data_size as u64).to_le_bytes());
        buf[DATA_OFFSET..DATA_OFFSET + data_size].copy_from_slice(&data);
        // Trailer (num_closures=0, num_libs=0) is already zeroed.
        buf
    }

    fn name_str_of(arena: &ModArena, id: u32) -> String {
        match &arena.names[id as usize] {
            ModName::Anon => String::new(),
            ModName::Str(pre, s) => {
                let p = name_str_of(arena, *pre);
                if p.is_empty() { s.to_string() } else { format!("{p}.{s}") }
            }
            ModName::Num(pre, n) => {
                let p = name_str_of(arena, *pre);
                if p.is_empty() { n.to_string() } else { format!("{p}.{n}") }
            }
        }
    }

    #[test]
    fn safe_olean_copy_isolates_from_on_disk_mutation() {
        let tmp = std::env::temp_dir().join(format!(
            "leap-olean-copy-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        std::fs::create_dir_all(&tmp).unwrap();
        let olean = tmp.join("Snap.olean");
        std::fs::write(&olean, make_single_axiom_olean("AxiomA", "RefA", false)).unwrap();

        let src = ChildModSource::Olean(olean.clone());
        let cache = Mutex::new(OpenModCache::default());

        // Step 4 opens the file into the cache and walks constant 0.
        let mut refs = Vec::new();
        collect_refs_subset_child(0, "Snap", &src, &[0], true, None, &cache, &mut refs).unwrap();
        assert_eq!(refs, vec![name_key_from_str("RefA")]);

        // Replace the on-disk file with a DIFFERENT valid `.olean` between Step 4 and Step 5.
        std::fs::write(&olean, make_single_axiom_olean("AxiomB", "RefB", false)).unwrap();

        // Cached Step 5 decodes the exact owned snapshot from Step 4 ("AxiomA"), not "AxiomB".
        let opened = open_cached_mod(0, "Snap", &src, false, &cache).unwrap();
        let dm = decode_subset_child_from_opened("Snap", &opened, &[0], true, None).unwrap();
        assert_eq!(dm.consts.len(), 1);
        assert_eq!(name_str_of(&dm.arena, dm.consts[0].name), "AxiomA");
        drop(opened);

        // Replace on disk with garbage: cached snapshot still holds "AxiomA", while an uncached open rejects it.
        std::fs::write(&olean, b"corrupted-after-open").unwrap();
        let still_cached = open_cached_mod(0, "Snap", &src, false, &cache).unwrap();
        let dm2 = decode_subset_child_from_opened("Snap", &still_cached, &[0], true, None).unwrap();
        assert_eq!(name_str_of(&dm2.arena, dm2.consts[0].name), "AxiomA");
        assert!(
            SafeOlean::open_owned(&olean, true, &STOCK_TOOLCHAIN).is_err(),
            "uncached open must reject on-disk corruption"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn cone_step5_revalidates_on_disk_mutation_between_bfs_and_final_decode() {
        let tmp = std::env::temp_dir().join(format!(
            "leap-cone-toctou-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        std::fs::create_dir_all(&tmp).unwrap();
        let olean = tmp.join("Mut.olean");
        std::fs::write(&olean, make_single_axiom_olean("MutA", "DepA", false)).unwrap();

        // Full (0-remaining) cache forces Step 5 to re-read from disk after Step 4 runs on constant 0.
        let src = ChildModSource::Olean(olean.clone());
        let full_cache = Mutex::new(OpenModCache {
            map: FxHashMap::default(),
            oleap_count: 0,
            olean_bytes: MAX_CACHED_OLEAN_BYTES,
        });
        let mut refs = Vec::new();
        collect_refs_subset_child(0, "Mut", &src, &[0], true, None, &full_cache, &mut refs).unwrap();
        assert_eq!(refs, vec![name_key_from_str("DepA")], "Step 4 must actually read and walk constant 0");

        // Case 1: Replace on disk with a different valid `.olean` between Step 4 and Step 5.
        // Step 5 re-opens, validates, and decodes the replacement ("MutB") rather than trusting Step 4.
        std::fs::write(&olean, make_single_axiom_olean("MutB", "DepB", false)).unwrap();
        let opened_b = open_cached_mod(0, "Mut", &src, false, &full_cache).unwrap();
        let dm_b = decode_subset_child_from_opened("Mut", &opened_b, &[0], true, None).unwrap();
        assert_eq!(dm_b.consts.len(), 1);
        assert_eq!(name_str_of(&dm_b.arena, dm_b.consts[0].name), "MutB");

        // Case 2: Replace on disk with corrupted bytes between Step 4 and Step 5.
        // Step 5 re-opens and rejects the tampered file.
        std::fs::write(&olean, b"tampered-between-passes").unwrap();
        assert!(
            open_cached_mod(0, "Mut", &src, false, &full_cache).is_err(),
            "Step 5 must reject file mutated on disk after Step 4"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn expr_annotations_survive_section_wire_and_translator_and_reject_bad_binder_info() {
        let mut st = crate::env::Store::empty();
        let env = crate::env::Env::new(Vec::new());
        let prop = st.prop();
        let b0 = st.bvar(0);

        let lam_specs = [
            ("l_def", crate::expr::BI::Default),
            ("l_imp", crate::expr::BI::Implicit),
            ("l_simp", crate::expr::BI::StrictImplicit),
            ("l_inst", crate::expr::BI::Inst),
        ];
        let pi_specs = [
            ("p_def", crate::expr::BI::Default),
            ("p_imp", crate::expr::BI::Implicit),
            ("p_simp", crate::expr::BI::StrictImplicit),
            ("p_inst", crate::expr::BI::Inst),
        ];
        let let_specs = [("let_dep", false), ("let_nondep", true)];

        let mut const_vals = Vec::new();
        let ind_name = st.names.of("I0");
        for (i, &(name, bi)) in lam_specs.iter().enumerate() {
            let bn = st.names.of(name);
            let ty = st.lam(bn, bi, prop, b0);
            const_vals.push(crate::env::Const {
                name: st.names.of(&format!("C{i}")),
                lparams: vec![],
                ty,
                kind: crate::env::Kind::Ctor { induct: ind_name, cidx: i as u32, nparams: 0, nfields: 0 },
                unsafe_: false,
            });
        }
        for (i, &(name, bi)) in pi_specs.iter().enumerate() {
            let bn = st.names.of(name);
            let ty = st.pi(bn, bi, prop, b0);
            const_vals.push(crate::env::Const {
                name: st.names.of(&format!("C{}", 4 + i)),
                lparams: vec![],
                ty,
                kind: crate::env::Kind::Ctor { induct: ind_name, cidx: (4 + i) as u32, nparams: 0, nfields: 0 },
                unsafe_: false,
            });
        }
        for (i, &(name, nd)) in let_specs.iter().enumerate() {
            let bn = st.names.of(name);
            let ty = st.mk(crate::expr::E::Let(bn, prop, prop, b0, nd));
            const_vals.push(crate::env::Const {
                name: st.names.of(&format!("C{}", 8 + i)),
                lparams: vec![],
                ty,
                kind: crate::env::Kind::Ctor { induct: ind_name, cidx: (8 + i) as u32, nparams: 0, nfields: 0 },
                unsafe_: false,
            });
        }
        // Ordinary declarations: non-inductive binders share canonical (0, 0) in PipeTranslator while
        // keeping exact annotations in ModExpr and always preserving Let.nonDep.
        let ord_a_n = st.names.of("ord_a");
        let ord_lam_a = st.lam(ord_a_n, crate::expr::BI::Default, prop, b0);
        let ord_b_n = st.names.of("ord_b");
        let ord_lam_b = st.lam(ord_b_n, crate::expr::BI::Implicit, prop, b0);
        let ord_ld_n = st.names.of("ord_ld");
        let ord_let_dep = st.mk(crate::expr::E::Let(ord_ld_n, prop, prop, b0, false));
        let ord_lnd_n = st.names.of("ord_lnd");
        let ord_let_nondep = st.mk(crate::expr::E::Let(ord_lnd_n, prop, prop, b0, true));
        // Shared expression translated via an ordinary declaration FIRST, also used by an Inductive.
        let shared_x_n = st.names.of("shared_x");
        let shared_pi = st.pi(shared_x_n, crate::expr::BI::StrictImplicit, prop, b0);
        for (cname, ty, kind) in [
            ("OrdLamA", ord_lam_a, crate::env::Kind::Axiom),
            ("OrdLamB", ord_lam_b, crate::env::Kind::Axiom),
            ("OrdLetDep", ord_let_dep, crate::env::Kind::Axiom),
            ("OrdLetNonDep", ord_let_nondep, crate::env::Kind::Axiom),
            ("OrdSharedFirst", shared_pi, crate::env::Kind::Axiom),
            (
                "IndSharedSecond",
                shared_pi,
                crate::env::Kind::Induct {
                    nparams: 0,
                    nindices: 0,
                    all: vec![st.names.of("IndSharedSecond")],
                    ctors: vec![],
                    is_rec: false,
                    flags: crate::env::InductFlags::default(),
                    nnested: 0,
                },
            ),
        ] {
            const_vals.push(crate::env::Const {
                name: st.names.of(cname),
                lparams: vec![],
                ty,
                kind,
                unsafe_: false,
            });
        }

        let const_refs: Vec<&crate::env::Const> = const_vals.iter().collect();
        let sec_bytes = crate::build::const_section::write(&st, &const_refs, &env);
        let tmp = std::env::temp_dir().join(format!(
            "leap-annot-{}-{}",
            std::process::id(),
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let arts = tmp.join("artifacts");
        std::fs::create_dir_all(&arts).unwrap();
        let hdr = crate::artifact::Header {
            module: "Annot".into(),
            origin: crate::artifact::Origin::Built,
            base: [0; 32],
            direct: Vec::new(),
        };
        let hash = crate::kernel::recorded::store_for_test(
            &arts,
            &hdr,
            &[],
            &[(crate::artifact::Section::Constants, &sec_bytes)],
        )
        .unwrap();
        let art_path = crate::artifact::path(&arts, &hash);

        let full_dm = decode_oleap_mod_direct("Annot", &art_path, &hash, false).unwrap();
        let art = crate::artifact::Artifact::map(&art_path, &hash).unwrap();
        let wanted: Vec<u32> = (0..const_vals.len() as u32).collect();
        let subset_dm = decode_subset_child_from_opened("Annot", &CachedMod::Oleap(art), &wanted, false, None).unwrap();

        let mods = [("Annot", false, true)];
        for (label, dm) in [("full_section", full_dm), ("subset_section", subset_dm)] {
            // Before wire serialization, ModArena keeps exact binder annotations on every declaration
            // (used by child-side `mod_expr_eq` part-consistency checks).
            match dm.arena.exprs[dm.consts[10].ty as usize] {
                ModExpr::Lam(_, _, n, bi) => {
                    assert_eq!(dm.arena.display_name(n), "ord_a", "{label}: mod_expr ord_a");
                    assert_eq!(bi, 0, "{label}: mod_expr ord_a bi");
                }
                _ => panic!("{label}: expected ModExpr::Lam for ord_a"),
            }
            match dm.arena.exprs[dm.consts[11].ty as usize] {
                ModExpr::Lam(_, _, n, bi) => {
                    assert_eq!(dm.arena.display_name(n), "ord_b", "{label}: mod_expr ord_b");
                    assert_eq!(bi, 1, "{label}: mod_expr ord_b bi");
                }
                _ => panic!("{label}: expected ModExpr::Lam for ord_b"),
            }
            let mut bytes = encode_header(&mods);
            let mut writer = WireWriter::new(&mut bytes);
            writer.write_module(0, &dm).unwrap();
            writer.write_eof(1, 0, 0, 0).unwrap();

            let mut reader = WireReader::new(&bytes[..]);
            let _header = reader.read_header(&["Annot".into()]).unwrap();
            let mut input = Input::new(std::num::NonZeroUsize::MIN);
            let mut k_names = vec![0];
            let mut k_levels = vec![input.level(KUniv::Zero)];
            let StreamEvent::Module(pm) = reader.next_module(&mut input, &mut k_names, &mut k_levels, 0, false).unwrap()
            else {
                panic!("{label}: expected module");
            };
            // Ordinary proof/def binder names must NOT leak across the wire into `k_names` / `Input`.
            for leaked in ["ord_a", "ord_b", "ord_ld", "ord_lnd"] {
                assert!(
                    !k_names.iter().skip(1).any(|&kn| input.name_text(kn) == leaked),
                    "{label}: ordinary binder name {leaked} leaked across wire into k_names",
                );
            }

            let small_nats = make_small_nats();
            let mut cache = TranslationCache::default();
            let mut tr = PipeTranslator::new(&pm, &k_names, &k_levels, &small_nats, &mut cache, false);

            for (i, &(expected_name, expected_bi)) in lam_specs.iter().enumerate() {
                let ke = tr.expr(&mut input, pm.consts[i].ty);
                match input.get_node(ke) {
                    KNode::Lam(_, _, name, bi) => {
                        assert_eq!(input.name_text(name), expected_name, "{label}: lam {i}");
                        assert_eq!(bi, expected_bi.code(), "{label}: lam bi {i}");
                    }
                    other => panic!("{label}: expected Lam, got {other:?}"),
                }
            }
            for (i, &(expected_name, expected_bi)) in pi_specs.iter().enumerate() {
                let ke = tr.expr(&mut input, pm.consts[4 + i].ty);
                match input.get_node(ke) {
                    KNode::Pi(_, _, name, bi) => {
                        assert_eq!(input.name_text(name), expected_name, "{label}: pi {i}");
                        assert_eq!(bi, expected_bi.code(), "{label}: pi bi {i}");
                    }
                    other => panic!("{label}: expected Pi, got {other:?}"),
                }
            }
            for (i, &(expected_name, expected_nd)) in let_specs.iter().enumerate() {
                let ke = tr.expr(&mut input, pm.consts[8 + i].ty);
                match input.get_node(ke) {
                    KNode::Let(_, _, _, name, nd) => {
                        assert_eq!(input.name_text(name), expected_name, "{label}: let {i}");
                        assert_eq!(nd, expected_nd, "{label}: let nd {i}");
                    }
                    other => panic!("{label}: expected Let, got {other:?}"),
                }
            }
            // Ordinary declarations were canonicalized before the wire so differently annotated
            // ordinary binders share one KNode.
            let ke_ord_a = tr.expr(&mut input, pm.consts[10].ty);
            let ke_ord_b = tr.expr(&mut input, pm.consts[11].ty);
            assert_eq!(ke_ord_a, ke_ord_b, "{label}: ordinary Lam nodes with different binder annotations must share");
            assert!(matches!(input.get_node(ke_ord_a), KNode::Lam(_, _, 0, 0)), "{label}: ordinary Lam canonicalized");
            // Ordinary Let canonicalizes name to 0 but MUST preserve nonDep (true vs false).
            let ke_ord_dep = tr.expr(&mut input, pm.consts[12].ty);
            let ke_ord_nondep = tr.expr(&mut input, pm.consts[13].ty);
            assert_ne!(ke_ord_dep, ke_ord_nondep, "{label}: ordinary Let must distinguish nonDep");
            assert!(matches!(input.get_node(ke_ord_dep), KNode::Let(_, _, _, 0, false)), "{label}: ordinary Let dep");
            assert!(matches!(input.get_node(ke_ord_nondep), KNode::Let(_, _, _, 0, true)), "{label}: ordinary Let nonDep");
            // Shared expression translated via an ordinary declaration FIRST must still retain its
            // full annotations because premarking covers the later Inductive using the same expr ID.
            assert_eq!(pm.consts[14].ty, pm.consts[15].ty, "{label}: shared expr id");
            let ke_first = tr.expr(&mut input, pm.consts[14].ty);
            let ke_second = tr.expr(&mut input, pm.consts[15].ty);
            assert_eq!(ke_first, ke_second, "{label}: shared expr handle");
            match input.get_node(ke_second) {
                KNode::Pi(_, _, name, bi) => {
                    assert_eq!(input.name_text(name), "shared_x", "{label}: shared_x preserved");
                    assert_eq!(bi, crate::expr::BI::StrictImplicit.code(), "{label}: shared bi preserved");
                }
                other => panic!("{label}: expected Pi, got {other:?}"),
            }
        }
        let _ = std::fs::remove_dir_all(&tmp);

        // Reject out-of-range BinderInfo (> 3) on the decoder wire stream.
        let mut bad_arena = ModArena::new();
        let prop = bad_arena.push_expr(ModExpr::Sort(0));
        let b0 = bad_arena.push_expr(ModExpr::BVar(0));
        let bad = bad_arena.push_expr(ModExpr::Pi(prop, b0, 0, 4));
        let mut bad_bytes = encode_header(&mods);
        let mut bw = WireWriter::new(&mut bad_bytes);
        bw.write_module(
            0,
            &DecodedMod {
                consts: vec![ModConst {
                    name: bad_arena.intern_name(ModName::Str(0, "Bad".into())),
                    lparams: vec![],
                    ty: bad,
                    kind: ModKind::Ctor { induct: 0, cidx: 0, nparams: 0, nfields: 0 },
                    unsafe_: false,
                    used_consts: vec![],
                }],
                arena: bad_arena,
                unexposed_defs: vec![],
            },
        )
        .unwrap();
        bw.write_eof(1, 0, 0, 0).unwrap();
        let mut br = WireReader::new(&bad_bytes[..]);
        let _ = br.read_header(&["Annot".into()]).unwrap();
        let mut bi_input = Input::new(std::num::NonZeroUsize::MIN);
        let mut bk_names = vec![0];
        let mut bk_levels = vec![bi_input.level(KUniv::Zero)];
        let err = br.next_module(&mut bi_input, &mut bk_names, &mut bk_levels, 0, false).err().expect("must reject bi=4");
        assert!(err.contains("binder metadata out of range"), "unexpected error: {err}");

        // `mod_expr_eq` (part-consistency check) must distinguish binder names, BinderInfo, and `let` names.
        let mut eq_arena = ModArena::new();
        let p = eq_arena.push_expr(ModExpr::Sort(0));
        let b = eq_arena.push_expr(ModExpr::BVar(0));
        let nx = eq_arena.intern_name(ModName::Str(0, "x".into()));
        let ny = eq_arena.intern_name(ModName::Str(0, "y".into()));
        let pi_x_def = eq_arena.push_expr(ModExpr::Pi(p, b, nx, 0));
        let pi_y_def = eq_arena.push_expr(ModExpr::Pi(p, b, ny, 0));
        let pi_x_imp = eq_arena.push_expr(ModExpr::Pi(p, b, nx, 1));
        let lam_x_def = eq_arena.push_expr(ModExpr::Lam(p, b, nx, 0));
        let lam_y_def = eq_arena.push_expr(ModExpr::Lam(p, b, ny, 0));
        let lam_x_imp = eq_arena.push_expr(ModExpr::Lam(p, b, nx, 1));
        let let_x = eq_arena.push_expr(ModExpr::Let(p, p, b, nx, false));
        let let_y = eq_arena.push_expr(ModExpr::Let(p, p, b, ny, false));
        assert!(!mod_expr_eq(&eq_arena, pi_x_def, pi_y_def));
        assert!(!mod_expr_eq(&eq_arena, pi_x_def, pi_x_imp));
        assert!(!mod_expr_eq(&eq_arena, lam_x_def, lam_y_def));
        assert!(!mod_expr_eq(&eq_arena, lam_x_def, lam_x_imp));
        assert!(!mod_expr_eq(&eq_arena, let_x, let_y));
    }

    #[test]
    fn canonical_quotient_k_declarations_match_kernel() {
        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        let u = input.str_name(0, "u");
        let lu = input.level(KUniv::Param(u));
        let zero = input.level(KUniv::Zero);
        let prop = input.node(KNode::Sort(zero));
        let sort_u = input.node(KNode::Sort(lu));
        let b0 = input.node(KNode::Bound(0));
        let b1 = input.node(KNode::Bound(1));
        let eq_n = input.str_name(0, "Eq");
        let eq_refl_n = input.str_name(eq_n, "refl");
        let eq_c = input.node(KNode::Const(eq_n, kt::universe_args(&[lu])));
        let eq_ty = {
            let p2 = input.node(KNode::pi(b1, prop));
            let p1 = input.node(KNode::pi(b0, p2));
            input.node(KNode::pi(sort_u, p1))
        };
        let eq_refl_ty = {
            let app1 = input.node(KNode::App(eq_c, b1));
            let app2 = input.node(KNode::App(app1, b0));
            let app3 = input.node(KNode::App(app2, b0));
            let p1 = input.node(KNode::pi(b0, app3));
            input.node(KNode::pi(sort_u, p1))
        };
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 2,
                types: vec![Inductive {
                    signature: Signature { name: eq_n, params: vec![u], ty: eq_ty },
                    indices: 1,
                    constructors: vec![Constructor {
                        signature: Signature { name: eq_refl_n, params: vec![u], ty: eq_refl_ty },
                        fields: 0,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                    is_impredicative: true,
                    is_k: true,
                    has_projections: false,
                    has_eta: false,
                    has_large_elim: false,
                }],
            }))
            .unwrap();
        declare_canonical_quotient_k(&mut input).expect("declare_canonical_quotient_k must match kernel");
    }

    #[test]
    fn literal_support_constants_ordered_before_literal_users() {
        let mut input = Input::new(std::num::NonZeroUsize::MIN);
        let lit_support = LiteralSupportKNames::new(&mut input);
        let mut k_names = vec![0];
        let mut intern = |s: &str| -> u32 {
            let kn = intern_dotted_kname(&mut input, s);
            let gid = k_names.len() as u32;
            k_names.push(kn);
            gid
        };

        let aaa_nat = intern("AAA_UsesNat");
        let aaa_ba = intern("AAA_UsesBytes");
        let aaa_str = intern("AAA_UsesStr");
        let nat_gids = ["Nat", "Nat.zero", "Nat.succ"].map(&mut intern);
        let ba_extra = [
            "List", "List.nil", "List.cons", "UInt8", "UInt8.ofNat", "Array", "Array.mk", "ByteArray", "ByteArray.mk",
        ]
        .map(&mut intern);
        let str_extra = ["Char", "Char.ofNat", "String", "String.ofList"].map(&mut intern);

        let exprs = vec![
            ModExpr::Sort(0),
            ModExpr::Nat(42),
            ModExpr::ByteArray(vec![1, 2].into_boxed_slice()),
            ModExpr::Str("hi".into()),
        ];
        let mut consts = vec![
            ModConst {
                name: aaa_nat,
                lparams: vec![],
                ty: 0,
                kind: ModKind::Def { value: 1, hints: Hints::Opaque, all: vec![aaa_nat], partial: false },
                unsafe_: false,
                used_consts: vec![],
            },
            ModConst {
                name: aaa_ba,
                lparams: vec![],
                ty: 0,
                kind: ModKind::Def { value: 2, hints: Hints::Opaque, all: vec![aaa_ba], partial: false },
                unsafe_: false,
                used_consts: vec![],
            },
            ModConst {
                name: aaa_str,
                lparams: vec![],
                ty: 0,
                kind: ModKind::Def { value: 3, hints: Hints::Opaque, all: vec![aaa_str], partial: false },
                unsafe_: false,
                used_consts: vec![],
            },
        ];
        for &g in nat_gids.iter().chain(&ba_extra).chain(&str_extra) {
            consts.push(ModConst {
                name: g,
                lparams: vec![],
                ty: 0,
                kind: ModKind::Axiom,
                unsafe_: false,
                used_consts: vec![],
            });
        }
        let mut pm = PipeMod { exprs, u32_pool: vec![], consts, unexposed_defs: vec![] };
        let owners = FlatOwners::default();
        let trans = ModBitSet::new(1);
        compute_pipe_used_consts(&mut pm, &k_names, &owners, &trans, &lit_support);

        for &g in &nat_gids {
            assert!(pm.consts[0].used_consts.contains(&g), "Nat literal must depend on gid {g}");
        }
        for &g in nat_gids.iter().chain(&ba_extra) {
            assert!(pm.consts[1].used_consts.contains(&g), "ByteArray literal must depend on gid {g}");
        }
        for &g in nat_gids.iter().chain(&ba_extra).chain(&str_extra) {
            assert!(pm.consts[2].used_consts.contains(&g), "String literal must depend on gid {g}");
        }
    }
}
