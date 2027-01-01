//! Direct `Lean.IR -> LLVM IR` emitter for standalone native executables (`#![forbid(unsafe_code)]`).
//!
//! Translates `lean_rt::ir` declarations directly into standalone LLVM IR targeting stock Lean 4.37's
//! `lean.h` ABI and prebuilt core archives (`libInit.a`, `libStd.a`, `libLean.a`, `libLake.a`,
//! `libleanrt.a`, `libleancpp.a`):
//! - Intra-compiled Lean calls use fast `@t_<mangled>` entries (`ccc` for register-fit arities,
//!   `tailcc` for wide arities with AArch64 even stack-arg padding and `@leap.exe.tshim.N`).
//! - Calls into stock prebuilt core archives, C `@[extern]`s, `@[export]`s, module initializers,
//!   and closure entries use stock's C ABI (`ccc` with `zeroext` on `uint8_t`/`uint16_t`/`bool`,
//!   `dso_local`, and `nounwind uwtable` matching stock `leanc` C mode).
//! - Allocation, deallocation, sticky RC (`LEAN_RC_STICKY`, `LEAN_RC_INC_MAX`), once cells,
//!   static simple ground terms, `initialize_*`, and `main`/`run_main` match stock Lean 4.37
//!   `lean.h`, `SimpleGroundExpr.lean`, and `EmitC.lean`.
#![forbid(unsafe_code)]

use crate::exe_borrow::{
    BorrowDeclInput, BorrowWorkerSummary, CalleeTarget, analyze_module_borrow, borrow_worker_sym,
    rewrite_caller_calls, rewrite_precomputed_workers,
};
use crate::exe_lean_h::emit_lean_h_inline;
use lean_rt::ir::*;
use lean_rt::layout;
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use lean_rt::views::Name;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeSet;
use std::fmt::Write;

pub(crate) const MAX_SMALL_NAT: u64 = (usize::MAX >> 1) as u64;

/// Lean 4.37 `lean.h:671-705` inline increment threshold (larger counts call `lean_inc_ref_huge_n`).
const LEAN_RC_INC_MAX: u32 = 0x1_0000;

/// Lean 4.37 `lean.h:642`: `INT_MIN + 0x10000000` (`0x9000_0000` as u32 / `-1879048192` as i32).
const LEAN_RC_STICKY_I32: i32 = i32::MIN + 0x1000_0000;

/// Unwind-table attribute matching stock `clang` on each target: Apple arm64 defaults to
/// `uwtable(sync)` (compact unwind; `uwtable` / async disables AArch64 epilogue duplication and
/// shrink-wrapping), while Linux defaults to `uwtable` (async).
#[cfg(target_os = "macos")]
const UWTABLE_ATTR: &str = "uwtable(sync)";
#[cfg(not(target_os = "macos"))]
const UWTABLE_ATTR: &str = "uwtable";

pub use crate::exe_meta::{
    CExternSig, ExeImport, ExeModuleInfo, ExeName, ExeWorld, ExternEntryKind, InitEntry, InitPhase,
    ModSet, NameSeg, mk_module_init_fn, to_c_name,
};

/// Internal function symbol for direct calls between compiled modules.
pub fn fn_sym(name: &ExeName) -> String {
    format!("@t_{}", name.mangle(""))
}

/// Strictly private (`internal` in single-CGU, `dso_local hidden` in multi-CGU) closure adapter
/// symbol for non-boxed/extern closure targets, scoped by module tag so cross-CGU externalization
/// never collides across modules.
pub fn private_ccc_sym(mod_tag: &str, name: &ExeName) -> String {
    format!("@c_{mod_tag}_{}", name.mangle(""))
}

/// Public C-ABI symbol matching stock `EmitC.toCName` (`@[export]`, `_lean_main`, `l_*` / `lp_<pkg>_*`).
pub fn public_c_sym(world: &ExeWorld, name: &ExeName) -> String {
    format!("@{}", world.c_name(name))
}

/// Module initializer C symbol matching stock `mkModuleInitializationFunctionName`.
pub fn init_fn_sym(module_name: &ExeName, pkg: Option<&str>, phase: InitPhase) -> String {
    format!("@{}", mk_module_init_fn(module_name, pkg, phase))
}

fn c_abi_align(ty: &Ty) -> usize {
    match ty {
        Ty::U8 => 1,
        Ty::U16 => 2,
        Ty::U32 | Ty::Float32 => 4,
        _ => 8,
    }
}

fn scalar_ll_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 | Ty::Float32 => "i32",
        _ => "i64",
    }
}

pub(crate) fn is_ptr_ty(ty: &Ty) -> bool {
    !matches!(
        ty,
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::USize | Ty::Float | Ty::Float32
    )
}

pub(crate) fn ll_val_ty(ty: &Ty) -> &'static str {
    if is_ptr_ty(ty) { "ptr" } else { "i64" }
}

pub(crate) fn box_const(v: u64) -> String {
    format!("inttoptr (i64 {} to ptr)", (v << 1) | 1)
}

fn c_abi_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8",
        Ty::U16 => "i16",
        Ty::U32 => "i32",
        Ty::U64 | Ty::USize => "i64",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "ptr",
    }
}

/// Return type with C-ABI `zeroext` attribute for narrow unsigned types (`uint8_t`, `uint16_t`, `bool`).
fn c_abi_ret_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "zeroext i8",
        Ty::U16 => "zeroext i16",
        Ty::U32 => "i32",
        Ty::U64 | Ty::USize => "i64",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "ptr",
    }
}

/// Parameter type with C-ABI `zeroext` attribute for narrow unsigned types (`uint8_t`, `uint16_t`, `bool`).
fn c_abi_param_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "i8 zeroext",
        Ty::U16 => "i16 zeroext",
        Ty::U32 => "i32",
        Ty::U64 | Ty::USize => "i64",
        Ty::Float32 => "float",
        Ty::Float => "double",
        _ => "ptr",
    }
}

fn once_cold_fn(ty: &Ty) -> (&'static str, &'static str, &'static str) {
    match ty {
        Ty::U8 => ("@lean_uint8_once_cold", "i8", "zeroext i8"),
        Ty::U16 => ("@lean_uint16_once_cold", "i16", "zeroext i16"),
        Ty::U32 => ("@lean_uint32_once_cold", "i32", "i32"),
        Ty::U64 => ("@lean_uint64_once_cold", "i64", "i64"),
        Ty::USize => ("@lean_usize_once_cold", "i64", "i64"),
        Ty::Float32 => ("@lean_float32_once_cold", "float", "float"),
        Ty::Float => ("@lean_float_once_cold", "double", "double"),
        _ => ("@lean_obj_once_cold", "ptr", "ptr"),
    }
}

/// Whether `callee`'s public C-ABI entry `@<world.c_name(callee)>` directly conforms to Lean's
/// boxed closure calling convention (`ccc` taking `arity` `i64` words for `arity <= 16`, or
/// `ptr %_args` for `arity > 16`).
fn public_c_is_closure_compatible(world: &ExeWorld, callee: &ExeName, arity: usize) -> bool {
    if world.has_c_extern(callee) {
        return false;
    }
    if world.is_stock_core_decl(callee) {
        return true;
    }
    if arity > 16 && !callee.is_boxed() {
        return false;
    }
    if let Some((ptys, ret)) = world.decl_sig(callee) {
        if ptys.len() != arity {
            return false;
        }
        let all_i64_params = ptys
            .iter()
            .all(|t| !matches!(t, Ty::Void | Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32));
        let i64_ret = !matches!(ret, Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32);
        return all_i64_params && i64_ret;
    }
    arity <= 16
}

fn exe_fn_cc(nparams: usize) -> &'static str {
    let reg_limit = if cfg!(target_arch = "aarch64") { 8 } else { 6 };
    if nparams > reg_limit { "tailcc " } else { "" }
}

fn exe_tail_padded(nparams: usize) -> bool {
    cfg!(target_arch = "aarch64") && nparams > 8 && (nparams - 8) % 2 == 1
}

fn exe_tail_shimmed(nparams: usize) -> bool {
    cfg!(target_arch = "aarch64") && nparams > 8
}

/// LLVM return type for an internal `@t_*` function. Non-wide functions (`1 <= nparams <= 6`)
/// use their exact LLVM type (`ptr` for objects, `i8`/`i16`/`i32`/`i64`/`float`/`double` for
/// scalars) so LLVM preserves pointer provenance and `TailCallElim` converts associative scalar
/// accumulator recursion into loops. Nullary init thunks and non-shimmed wide functions use
/// `ptr`/`i64`; shimmed AArch64 wide functions (`nparams > 8`) keep uniform `i64`.
fn exe_fn_ret_ty(nparams: usize, ret: &Ty) -> &'static str {
    if exe_tail_shimmed(nparams) {
        return "i64";
    }
    if nparams == 0 || nparams > 6 {
        return ll_val_ty(ret);
    }
    c_abi_ty(ret)
}

fn exe_fn_param_ty(nparams: usize, ty: &Ty) -> &'static str {
    if exe_tail_shimmed(nparams) {
        "i64"
    } else {
        ll_val_ty(ty)
    }
}

fn tail_shim_def(words: usize) -> String {
    let params: String = (0..words).map(|i| format!(", i64 %a{i}")).collect();
    let args: String = (0..words)
        .map(|i| format!("i64 %a{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "define linkonce_odr dso_local hidden i64 @leap.exe.tshim.{words}(ptr %f{params}) noinline nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{\n  %r = notail call tailcc i64 %f({args})\n  ret i64 %r\n}}\n"
    )
}

fn bytes_lit(b: &[u8]) -> String {
    let mut s = String::with_capacity(b.len());
    for &c in b {
        if (c.is_ascii_graphic() && c != b'"' && c != b'\\') || c == b' ' {
            s.push(c as char);
        } else {
            let _ = write!(s, "\\{c:02X}");
        }
    }
    s
}

#[derive(Default)]
struct Callees {
    names: Vec<ExeName>,
    by_name: NameMap<u32>,
}

impl Resolve for Callees {
    fn fun(&mut self, name: Ref<'_, Name>) -> u32 {
        if let Some(&k) = self.by_name.get(&NameRef(name)) {
            return k;
        }
        let k = self.names.len() as u32;
        let owned = name.to_owned();
        self.names.push(ExeName::from_lean(name));
        self.by_name.insert(NameKey::from_owned(owned), k);
        k
    }
}

struct ModuleEmitter<'a> {
    world: &'a ExeWorld,
    module_mangled: String,
    mod_tag: String,
    defined_fns: FxHashSet<ExeName>,
    defined_borrow_workers: FxHashSet<(ExeName, BorrowWorkerSummary)>,
    local_sigs: FxHashMap<ExeName, (Vec<Ty>, Ty)>,
    defined_globals: FxHashMap<ExeName, Ty>,
    local_closed_terms: FxHashMap<ExeName, Ty>,
    static_ground: FxHashMap<ExeName, String>,
    extern_fn_decls: BTreeSet<(ExeName, usize)>,
    extern_borrow_decls: BTreeSet<(ExeName, BorrowWorkerSummary, usize)>,
    extern_public_c_decls: BTreeSet<String>,
    extern_global_decls: BTreeSet<(String, &'static str)>,
    extern_c_decls: FxHashMap<String, String>,
    inline_c_shims: Vec<InlineCShim>,
    inline_c_shim_syms: FxHashSet<String>,
    private_ccc_wrappers: BTreeSet<(ExeName, usize, bool)>,
    str_lits: Vec<String>,
    str_map: FxHashMap<String, usize>,
    nat_lits: Vec<String>,
    nat_map: FxHashMap<String, usize>,
    static_paps: Vec<(ExeName, usize, String)>,
    static_pap_map: FxHashMap<(ExeName, usize), usize>,
    shims: BTreeSet<usize>,
}

/// Generated C helper for an `@[extern c inline "..."]` pattern that is not lowered directly to
/// LLVM IR. Compiled alongside the module's `.llvm.o` only when non-empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlineCShim {
    pub sym: String,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub pattern: String,
}

/// Output of emitting a single Lean module to LLVM IR.
pub struct EmittedExeModule {
    pub ll_ir: String,
    pub ir_refs: Vec<String>,
    pub inline_c_shims: Vec<InlineCShim>,
}

/// Configuration for splitting a Lean module into one-shot cold (`-O0`) and parallel regular
/// (`-O3`) LLVM codegen units (CGUs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CguSplitConfig {
    /// Maximum number of regular (`-O3`) CGUs (`1` disables regular splitting).
    pub max_reg_cgus: usize,
    /// Target LLVM IR byte size per regular CGU when `max_reg_cgus > 1`.
    pub reg_chunk_bytes: usize,
    /// Separate one-shot startup functions (`_closed_*`, `initval_*`, `nat.init.*`,
    /// `initialize_*`) into cold CGU(s) compiled directly with `llc -O0`.
    pub split_cold: bool,
    /// Minimum total cold IR bytes before emitting a dedicated cold CGU (unless `n_reg > 1`).
    pub min_cold_bytes: usize,
    /// Target LLVM IR byte size per cold CGU when cold IR is large.
    pub cold_chunk_bytes: usize,
}

impl CguSplitConfig {
    pub const fn single() -> Self {
        Self {
            max_reg_cgus: 1,
            reg_chunk_bytes: usize::MAX,
            split_cold: false,
            min_cold_bytes: usize::MAX,
            cold_chunk_bytes: usize::MAX,
        }
    }

    /// Deterministic CGU partition determined solely by the module's optimization level
    /// (independent of job count or how many modules are dirty).
    pub fn for_opt_level(opt_level: Option<&str>) -> Self {
        let want_size_opt = matches!(opt_level, Some("-Os") | Some("-Oz"));
        Self {
            max_reg_cgus: 8,
            reg_chunk_bytes: 256 * 1024,
            split_cold: !want_size_opt,
            min_cold_bytes: 64 * 1024,
            cold_chunk_bytes: 4 * 1024 * 1024,
        }
    }
}

/// One LLVM codegen unit emitted for a Lean module.
pub struct EmittedCgu {
    pub ll_ir: String,
    pub is_cold: bool,
}

/// Output of emitting a Lean module into one or more LLVM codegen units together with a
/// split-independent canonical IR hash (`canonical_ll_hash`).
pub struct EmittedExeCgus {
    pub cgus: Vec<EmittedCgu>,
    pub canonical_ll_hash: [u8; 32],
    pub ir_refs: Vec<String>,
    pub inline_c_shims: Vec<InlineCShim>,
}

impl<'a> ModuleEmitter<'a> {
    fn new(world: &'a ExeWorld, module_mangled: String) -> Self {
        let mod_tag = lean_rt::native::hex(&blake3::hash(module_mangled.as_bytes()).as_bytes()[..8]);
        Self {
            world,
            module_mangled,
            mod_tag,
            defined_fns: FxHashSet::default(),
            defined_borrow_workers: FxHashSet::default(),
            local_sigs: FxHashMap::default(),
            defined_globals: FxHashMap::default(),
            local_closed_terms: FxHashMap::default(),
            static_ground: FxHashMap::default(),
            extern_fn_decls: BTreeSet::new(),
            extern_borrow_decls: BTreeSet::new(),
            extern_public_c_decls: BTreeSet::new(),
            extern_global_decls: BTreeSet::new(),
            extern_c_decls: FxHashMap::default(),
            inline_c_shims: Vec::new(),
            inline_c_shim_syms: FxHashSet::default(),
            private_ccc_wrappers: BTreeSet::new(),
            str_lits: Vec::new(),
            str_map: FxHashMap::default(),
            nat_lits: Vec::new(),
            nat_map: FxHashMap::default(),
            static_paps: Vec::new(),
            static_pap_map: FxHashMap::default(),
            shims: BTreeSet::new(),
        }
    }

    fn intern_str(&mut self, s: &str) -> usize {
        if let Some(&id) = self.str_map.get(s) {
            return id;
        }
        let id = self.str_lits.len();
        self.str_lits.push(s.to_owned());
        self.str_map.insert(s.to_owned(), id);
        id
    }

    fn intern_nat(&mut self, dec: &str) -> usize {
        if let Some(&id) = self.nat_map.get(dec) {
            return id;
        }
        let id = self.nat_lits.len();
        self.nat_lits.push(dec.to_owned());
        self.nat_map.insert(dec.to_owned(), id);
        id
    }

    fn fn_sig(&self, name: &ExeName, arity: usize) -> (Vec<Ty>, Ty) {
        if let Some((ps, r)) = self.local_sigs.get(name)
            && ps.len() == arity
        {
            return (ps.clone(), *r);
        }
        if let Some((ps, r)) = self.world.decl_sig(name)
            && ps.len() == arity
        {
            return (ps, r);
        }
        (vec![Ty::Object; arity], Ty::Object)
    }

    fn declare_c(&mut self, sym: &str, decl: &str) {
        self.extern_c_decls.entry(sym.to_owned()).or_insert_with(|| {
            if decl.ends_with("nounwind") {
                decl.to_owned()
            } else {
                format!("{decl} nounwind")
            }
        });
    }

    /// Resolve the `ccc` function symbol to place inside a `lean_closure_object` for `callee`.
    fn resolve_closure_sym(&mut self, callee: &ExeName, arity: usize) -> String {
        if public_c_is_closure_compatible(self.world, callee, arity) {
            let sym = public_c_sym(self.world, callee);
            if !self.defined_fns.contains(callee) {
                self.extern_public_c_decls.insert(sym.clone());
            }
            sym
        } else {
            let is_lean_tail = !self.world.has_c_extern(callee)
                && !self.world.is_stock_core_decl(callee);
            if is_lean_tail && !self.defined_fns.contains(callee) {
                self.extern_fn_decls.insert((callee.clone(), arity));
            }
            self.private_ccc_wrappers
                .insert((callee.clone(), arity, is_lean_tail));
            private_ccc_sym(&self.mod_tag, callee)
        }
    }

    fn intern_static_pap(&mut self, callee: &ExeName, arity: usize) -> usize {
        let key = (callee.clone(), arity);
        if let Some(&id) = self.static_pap_map.get(&key) {
            return id;
        }
        let csym = self.resolve_closure_sym(callee, arity);
        let id = self.static_paps.len();
        self.static_paps.push((callee.clone(), arity, csym));
        self.static_pap_map.insert(key, id);
        id
    }
}

fn collect_block_var_tys(b: &Block, var_is_ptr: &mut [bool]) {
    for ins in &b.instrs {
        if let Instr::VDecl(x, ty, _) = ins
            && let Some(slot) = var_is_ptr.get_mut(*x as usize)
        {
            *slot = is_ptr_ty(ty);
        }
    }
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, sub) in alts {
            collect_block_var_tys(sub, var_is_ptr);
        }
    }
}

fn compute_var_is_ptr(head: &DeclHead, code: &Code) -> Vec<bool> {
    let mut var_is_ptr = vec![true; code.nvars as usize];
    for p in &head.params {
        if let Some(slot) = var_is_ptr.get_mut(p.x as usize) {
            *slot = is_ptr_ty(&p.ty);
        }
    }
    for jp in &code.jps {
        for p in &jp.params {
            if let Some(slot) = var_is_ptr.get_mut(p.x as usize) {
                *slot = is_ptr_ty(&p.ty);
            }
        }
        collect_block_var_tys(&jp.body, &mut var_is_ptr);
    }
    collect_block_var_tys(&code.body, &mut var_is_ptr);
    var_is_ptr
}

pub(crate) struct ExeFun<'a, 'b> {
    m: &'a mut ModuleEmitter<'b>,
    me_target: CalleeTarget,
    callees: &'a [CalleeTarget],
    code: &'a Code,
    var_is_ptr: Vec<bool>,
    known_ctor_objs: Vec<Option<u32>>,
    nparams: usize,
    ret_ty: Ty,
    ret_c_abi: bool,
    out: String,
    cur_block: String,
    tmp: u32,
    label: u32,
    buf: usize,
    wide_tail: bool,
}

impl ExeFun<'_, '_> {
    pub(crate) fn t(&mut self) -> String {
        self.tmp += 1;
        format!("%t{}", self.tmp)
    }
    pub(crate) fn l(&mut self) -> String {
        self.label += 1;
        format!("l{}", self.label)
    }
    pub(crate) fn line(&mut self, s: &str) {
        self.out.push_str("  ");
        self.out.push_str(s);
        self.out.push('\n');
    }
    pub(crate) fn begin(&mut self, label: &str) {
        self.cur_block.clear();
        self.cur_block.push_str(label);
        let _ = writeln!(self.out, "{label}:");
    }
    pub(crate) fn cur(&mut self) -> String {
        self.cur_block.clone()
    }
    pub(crate) fn declare_c(&mut self, sym: &str, decl: &str) {
        self.m.declare_c(sym, decl);
    }
    pub(crate) fn static_str_ptr(&mut self, s: &str) -> String {
        let id = self.m.intern_str(s);
        format!("@str.{}.{id}", self.m.mod_tag)
    }
    pub(crate) fn coerce(&mut self, v: &str, from_ptr: bool, to_ptr: bool) -> String {
        if from_ptr == to_ptr {
            v.to_owned()
        } else if from_ptr {
            let r = self.t();
            self.line(&format!("{r} = ptrtoint ptr {v} to i64"));
            r
        } else {
            let r = self.t();
            self.line(&format!("{r} = inttoptr i64 {v} to ptr"));
            r
        }
    }
    fn rd(&mut self, x: u32) -> (String, bool) {
        let is_p = self.var_is_ptr.get(x as usize).copied().unwrap_or(true);
        let t = self.t();
        if is_p {
            self.line(&format!("{t} = load ptr, ptr %v{x}"));
        } else {
            self.line(&format!("{t} = load i64, ptr %v{x}"));
        }
        (t, is_p)
    }
    fn rd_ptr(&mut self, x: u32) -> String {
        let (v, is_p) = self.rd(x);
        self.coerce(&v, is_p, true)
    }
    fn rd_i64(&mut self, x: u32) -> String {
        let (v, is_p) = self.rd(x);
        self.coerce(&v, is_p, false)
    }
    fn rd_as(&mut self, x: u32, want_ptr: bool) -> String {
        let (v, is_p) = self.rd(x);
        self.coerce(&v, is_p, want_ptr)
    }
    fn arg_as(&mut self, a: &Arg, want_ptr: bool) -> String {
        match a {
            Arg::Var(x) => self.rd_as(*x, want_ptr),
            Arg::Erased => {
                if want_ptr {
                    box_const(0)
                } else {
                    "1".to_owned()
                }
            }
        }
    }
    fn st_var(&mut self, x: u32, v: &str, v_is_ptr: bool) {
        let slot_is_p = self.var_is_ptr.get(x as usize).copied().unwrap_or(true);
        let cv = self.coerce(v, v_is_ptr, slot_is_p);
        if slot_is_p {
            self.line(&format!("store ptr {cv}, ptr %v{x}"));
        } else {
            self.line(&format!("store i64 {cv}, ptr %v{x}"));
        }
    }
    pub(crate) fn is_scalar(&mut self, o: &str) -> String {
        let i = self.t();
        self.line(&format!("{i} = ptrtoint ptr {o} to i64"));
        let b = self.t();
        self.line(&format!("{b} = and i64 {i}, 1"));
        let c = self.t();
        self.line(&format!("{c} = icmp ne i64 {b}, 0"));
        c
    }
    /// Record for LLVM that `o` is a non-null 8-byte-aligned heap object pointer, emitted only
    /// right before an unconditional dereference of `o` as a constructor `lean_object*`. Using
    /// operand bundles avoids `ptrtoint`, keeping `noalias` and `captures(none)` provenance intact.
    pub(crate) fn assume_heap(&mut self, o: &str) {
        self.line(&format!(
            "call void @llvm.assume(i1 true) [ \"align\"(ptr {o}, i64 8), \"nonnull\"(ptr {o}) ]"
        ));
    }
    pub(crate) fn bx(&mut self, n: &str) -> String {
        let s = self.t();
        self.line(&format!("{s} = shl i64 {n}, 1"));
        let r = self.t();
        self.line(&format!("{r} = or i64 {s}, 1"));
        let p = self.t();
        self.line(&format!("{p} = inttoptr i64 {r} to ptr"));
        p
    }
    pub(crate) fn unbx(&mut self, o: &str) -> String {
        let i = self.t();
        self.line(&format!("{i} = ptrtoint ptr {o} to i64"));
        let r = self.t();
        self.line(&format!("{r} = lshr i64 {i}, 1"));
        r
    }
    pub(crate) fn at(&mut self, o: &str, off: u64) -> String {
        if off == 0 {
            o.to_owned()
        } else {
            let q = self.t();
            self.line(&format!("{q} = getelementptr i8, ptr {o}, i64 {off}"));
            q
        }
    }
    pub(crate) fn load(&mut self, ty: &str, o: &str, off: u64) -> String {
        let p = self.at(o, off);
        let v = self.t();
        self.line(&format!("{v} = load {ty}, ptr {p}"));
        if ty == "i64" {
            v
        } else {
            let z = self.t();
            self.line(&format!("{z} = zext {ty} {v} to i64"));
            z
        }
    }
    pub(crate) fn load_ptr(&mut self, o: &str, off: u64) -> String {
        let p = self.at(o, off);
        let v = self.t();
        self.line(&format!("{v} = load ptr, ptr {p}, align 8"));
        v
    }
    pub(crate) fn store(&mut self, ty: &str, o: &str, off: u64, v: &str) {
        let p = self.at(o, off);
        let val = if ty == "i64" {
            v.to_owned()
        } else {
            let t = self.t();
            self.line(&format!("{t} = trunc i64 {v} to {ty}"));
            t
        };
        self.line(&format!("store {ty} {val}, ptr {p}"));
    }
    pub(crate) fn store_ptr(&mut self, o: &str, off: u64, v: &str) {
        let p = self.at(o, off);
        self.line(&format!("store ptr {v}, ptr {p}, align 8"));
    }
    pub(crate) fn phi(&mut self, a: (&str, &str), b: (&str, &str)) -> String {
        let r = self.t();
        self.line(&format!(
            "{r} = phi i64 [ {}, %{} ], [ {}, %{} ]",
            a.0, a.1, b.0, b.1
        ));
        r
    }
    pub(crate) fn phi_ptr(&mut self, a: (&str, &str), b: (&str, &str)) -> String {
        let r = self.t();
        self.line(&format!(
            "{r} = phi ptr [ {}, %{} ], [ {}, %{} ]",
            a.0, a.1, b.0, b.1
        ));
        r
    }
    pub(crate) fn inc_n(&mut self, o: &str, n: u32) {
        if n == 0 {
            return;
        }
        if n <= LEAN_RC_INC_MAX {
            self.line(&format!("call void @lean_inc(ptr {o}, i32 {n})"));
        } else {
            let s = self.is_scalar(o);
            let (do_inc, done) = (self.l(), self.l());
            self.line(&format!("br i1 {s}, label %{done}, label %{do_inc}"));
            self.begin(&do_inc);
            self.line(&format!("call void @lean_inc_ref_huge_n(ptr {o}, i64 {n})"));
            self.line(&format!("br label %{done}"));
            self.begin(&done);
        }
    }
    pub(crate) fn inc_ref_n(&mut self, o: &str, n: u32) {
        if n == 0 {
            return;
        }
        if n <= LEAN_RC_INC_MAX {
            self.line(&format!("call void @lean_inc_ref(ptr {o}, i32 {n})"));
        } else {
            self.line(&format!("call void @lean_inc_ref_huge_n(ptr {o}, i64 {n})"));
        }
    }
    pub(crate) fn dec_obj(&mut self, o: &str) {
        self.line(&format!("call void @lean_dec(ptr {o})"));
    }
    pub(crate) fn dec_ref(&mut self, o: &str) {
        self.line(&format!("call void @lean_dec_ref(ptr {o})"));
    }
    /// Stock Lean 4.37 `lean_dec_ref_known(o, objs)` (`lean.h:876-886`): when `o` is known to be a
    /// heap constructor with `objs` object fields and is exclusive (`m_rc == 1`), decrement its
    /// fields inline and free `o` directly instead of dispatching through `lean_dec_ref_cold`.
    pub(crate) fn dec_ref_known(&mut self, o: &str, objs: u32) {
        self.assume_heap(o);
        let rc = self.t();
        self.line(&format!("{rc} = load i32, ptr {o}, align 4"));
        let excl = self.t();
        self.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
        let (l_excl, l_other, l_done) = (self.l(), self.l(), self.l());
        self.line(&format!("br i1 {excl}, label %{l_excl}, label %{l_other}"));
        self.begin(&l_excl);
        for i in 0..objs {
            let f = self.load_ptr(o, layout::ctor_word(i as u64));
            self.dec_obj(&f);
        }
        self.line(&format!("call void @lean_free_object(ptr {o})"));
        self.line(&format!("br label %{l_done}"));
        self.begin(&l_other);
        self.dec_ref(o);
        self.line(&format!("br label %{l_done}"));
        self.begin(&l_done);
    }
    fn fill_buf_ptrs(&mut self, vs: &[String]) {
        if vs.len() > self.buf {
            self.buf = vs.len();
        }
        for (i, v) in vs.iter().enumerate() {
            let p = self.t();
            self.line(&format!("{p} = getelementptr ptr, ptr %buf, i64 {i}"));
            self.line(&format!("store ptr {v}, ptr {p}, align 8"));
        }
    }

    /// Stock `lean_alloc_ctor_memory` (`lean.h:527-572`): uses `lean_alloc_small_object_core`
    /// (with heartbeat accounting) up to 1024 B, or `lean_inc_heartbeat` + `mi_malloc` + OOM panic
    /// above 1024 B, writes the ST header (`m_rc = 1, m_cs_sz = sz, m_other = objs, m_tag = tag`),
    /// and zeroes the rounded scalar/padding tail.
    fn alloc_ctor(&mut self, tag: u32, objs: u32, scalars: u32) -> String {
        let raw_sz = 8u64 + 8 * (objs as u64) + (scalars as u64);
        let sz = (raw_sz + 7) & !7;
        debug_assert!(sz <= u16::MAX as u64);
        let p = self.t();
        if sz <= 1024 {
            self.line(&format!(
                "{p} = call noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32 {sz})"
            ));
        } else {
            self.line("call void @lean_inc_heartbeat()");
            self.line(&format!("{p} = call noalias align 8 ptr @mi_malloc(i64 {sz})"));
            let is_null = self.t();
            self.line(&format!("{is_null} = icmp eq ptr {p}, null"));
            let (oom, ok) = (self.l(), self.l());
            self.line(&format!("br i1 {is_null}, label %{oom}, label %{ok}, !prof !0"));
            self.begin(&oom);
            self.line("call void @lean_internal_panic_out_of_memory()");
            self.line("unreachable");
            self.begin(&ok);
        }
        self.line(&format!("store i32 1, ptr {p}, align 4"));
        let upper = (sz as u32) | ((objs & 0xff) << 16) | ((tag & 0xff) << 24);
        let p4 = self.t();
        self.line(&format!("{p4} = getelementptr inbounds i8, ptr {p}, i64 4"));
        self.line(&format!("store i32 {upper}, ptr {p4}, align 4"));
        let tail_words = (sz - 8 - 8 * (objs as u64)) / 8;
        let base_off = 8 + 8 * (objs as u64);
        if tail_words <= 4 {
            for w in 0..tail_words {
                let tp = self.t();
                let off = base_off + 8 * w;
                self.line(&format!("{tp} = getelementptr i8, ptr {p}, i64 {off}"));
                self.line(&format!("store i64 0, ptr {tp}, align 8"));
            }
        } else {
            let tp = self.t();
            self.line(&format!("{tp} = getelementptr i8, ptr {p}, i64 {base_off}"));
            self.line(&format!(
                "call void @llvm.memset.p0.i64(ptr align 8 {tp}, i8 0, i64 {}, i1 false)",
                tail_words * 8
            ));
        }
        p
    }

    fn ctor_fields(&mut self, r: &str, ys: &[Arg]) {
        for (i, a) in ys.iter().enumerate() {
            let v = self.arg_as(a, true);
            self.store_ptr(r, layout::ctor_word(i as u64), &v);
        }
    }

    fn widen_from_c_abi(&mut self, raw: &str, ty: &Ty) -> (String, bool) {
        let ct = c_abi_ty(ty);
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => {
                let z = self.t();
                self.line(&format!("{z} = zext {ct} {raw} to i64"));
                (z, false)
            }
            Ty::U64 | Ty::USize => (raw.to_owned(), false),
            Ty::Float => {
                let b = self.t();
                self.line(&format!("{b} = bitcast double {raw} to i64"));
                (b, false)
            }
            Ty::Float32 => {
                let b = self.t();
                self.line(&format!("{b} = bitcast float {raw} to i32"));
                let z = self.t();
                self.line(&format!("{z} = zext i32 {b} to i64"));
                (z, false)
            }
            _ => (raw.to_owned(), true),
        }
    }

    fn narrow_for_c_abi(&mut self, v: &str, v_is_ptr: bool, ty: &Ty) -> String {
        if is_ptr_ty(ty) {
            return self.coerce(v, v_is_ptr, true);
        }
        let vi = self.coerce(v, v_is_ptr, false);
        let ct = c_abi_ty(ty);
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 => {
                let t = self.t();
                self.line(&format!("{t} = trunc i64 {vi} to {ct}"));
                t
            }
            Ty::Float => {
                let t = self.t();
                self.line(&format!("{t} = bitcast i64 {vi} to double"));
                t
            }
            Ty::Float32 => {
                let t32 = self.t();
                self.line(&format!("{t32} = trunc i64 {vi} to i32"));
                let tf = self.t();
                self.line(&format!("{tf} = bitcast i32 {t32} to float"));
                tf
            }
            _ => vi,
        }
    }

    fn call_c_extern(
        &mut self,
        callee: &ExeName,
        sig: &CExternSig,
        vs: &[(String, bool)],
        tail: bool,
    ) -> (String, bool) {
        match &sig.kind {
            ExternEntryKind::Standard(c_sym) => {
                // Match `EmitC.lean:644`: standard C externs drop BOTH `Void` and `Erased` params.
                let mut filtered_vs = Vec::with_capacity(vs.len());
                let mut filtered_tys = Vec::with_capacity(vs.len());
                for ((v, v_is_ptr), &ty) in vs.iter().zip(&sig.params) {
                    if matches!(ty, Ty::Void | Ty::Erased) {
                        continue;
                    }
                    let want_ptr = is_ptr_ty(&ty);
                    filtered_vs.push(self.coerce(v, *v_is_ptr, want_ptr));
                    filtered_tys.push(ty);
                }

                // 1. Lower `static inline` `lean.h` functions directly in LLVM IR.
                if let Some(res) = emit_lean_h_inline(self, c_sym, &filtered_vs, sig.ret) {
                    return (res, is_ptr_ty(&sig.ret));
                }

                // 2. Fast LLVM intrinsics for libm `fabs`/`sqrt`.
                if c_sym == "fabs" && filtered_vs.len() == 1 {
                    let d = self.narrow_for_c_abi(&filtered_vs[0], false, &Ty::Float);
                    let r = self.t();
                    self.line(&format!("{r} = call double @llvm.fabs.f64(double {d})"));
                    return self.widen_from_c_abi(&r, &Ty::Float);
                }
                if c_sym == "sqrt" && filtered_vs.len() == 1 {
                    let d = self.narrow_for_c_abi(&filtered_vs[0], false, &Ty::Float);
                    let r = self.t();
                    self.line(&format!("{r} = call double @llvm.sqrt.f64(double {d})"));
                    return self.widen_from_c_abi(&r, &Ty::Float);
                }

                // 3. Direct C-ABI call to exported symbol in `libleanrt.a`, `libleancpp.a`,
                //    `libInit.a`/`libLean.a`, `libm`, or user C objects.
                let mut c_args = Vec::with_capacity(filtered_vs.len());
                let mut param_tys = Vec::with_capacity(filtered_vs.len());
                for (v, ty) in filtered_vs.iter().zip(&filtered_tys) {
                    let pty = c_abi_param_ty(ty);
                    param_tys.push(pty);
                    let cv = self.narrow_for_c_abi(v, is_ptr_ty(ty), ty);
                    c_args.push(format!("{pty} {cv}"));
                }
                let ret_decl = c_abi_ret_ty(&sig.ret);
                let decl = format!("declare {ret_decl} @{c_sym}({}) nounwind", param_tys.join(", "));
                self.m.declare_c(c_sym, &decl);
                let raw = self.t();
                self.line(&format!(
                    "{raw} = call {ret_decl} @{c_sym}({})",
                    c_args.join(", ")
                ));
                self.widen_from_c_abi(&raw, &sig.ret)
            }
            ExternEntryKind::Inline(pat) => self.eval_inline_extern(callee, pat, sig, vs),
            ExternEntryKind::Opaque => self.call_lean_fn(callee, vs, tail),
            ExternEntryKind::Adhoc => {
                panic!("failed to emit extern application: {callee}")
            }
        }
    }

    /// Lower common `@[extern c inline "..."]` patterns (`#k`, integer literals, simple binary ops).
    fn eval_inline_extern(
        &mut self,
        callee: &ExeName,
        pat: &str,
        sig: &CExternSig,
        vs: &[(String, bool)],
    ) -> (String, bool) {
        let trimmed = pat.trim();
        if let Some(rest) = trimmed.strip_prefix('#')
            && let Ok(idx) = rest.parse::<usize>()
            && idx >= 1
            && idx <= vs.len()
        {
            let (ref v, is_p) = vs[idx - 1];
            let want_ptr = is_ptr_ty(&sig.ret);
            return (self.coerce(v, is_p, want_ptr), want_ptr);
        }
        if let Ok(n) = trimmed.parse::<i64>() {
            let want_ptr = is_ptr_ty(&sig.ret);
            return (self.coerce(&n.to_string(), false, want_ptr), want_ptr);
        }
        let arg_i64 = |this: &mut Self, tok: &str| -> Option<String> {
            let t = tok.trim();
            if let Some(rest) = t.strip_prefix('#')
                && let Ok(idx) = rest.parse::<usize>()
                && idx >= 1
                && idx <= vs.len()
            {
                let (ref v, is_p) = vs[idx - 1];
                return Some(this.coerce(v, is_p, false));
            }
            if let Ok(n) = t.parse::<i64>() {
                return Some(n.to_string());
            }
            None
        };
        for (op_str, ll_op) in [
            (" + ", "add"),
            (" - ", "sub"),
            (" * ", "mul"),
            (" & ", "and"),
            (" | ", "or"),
            (" ^ ", "xor"),
        ] {
            if let Some((lhs, rhs)) = trimmed.split_once(op_str)
                && let Some(a) = arg_i64(self, lhs)
                && let Some(b) = arg_i64(self, rhs)
            {
                let r = self.t();
                self.line(&format!("{r} = {ll_op} i64 {a}, {b}"));
                let mask = match sig.ret {
                    Ty::U8 => Some(0xFFu64),
                    Ty::U16 => Some(0xFFFFu64),
                    Ty::U32 => Some(0xFFFF_FFFFu64),
                    _ => None,
                };
                let res = if let Some(m) = mask {
                    let mv = self.t();
                    self.line(&format!("{mv} = and i64 {r}, {m}"));
                    mv
                } else {
                    r
                };
                let want_ptr = is_ptr_ty(&sig.ret);
                return (self.coerce(&res, false, want_ptr), want_ptr);
            }
        }
        // Arbitrary `@[extern c inline "..."]` pattern: emit a C-ABI call to a per-module
        // generated C shim compiled alongside this module's `.llvm.o`.
        let shim_sym = format!(
            "__leap_c_inline_{}_{}",
            self.m.module_mangled,
            callee.mangle("")
        );
        if self.m.inline_c_shim_syms.insert(shim_sym.clone()) {
            self.m.inline_c_shims.push(InlineCShim {
                sym: shim_sym.clone(),
                params: sig.params.clone(),
                ret: sig.ret,
                pattern: pat.to_owned(),
            });
        }
        let mut c_args = Vec::with_capacity(vs.len());
        let mut param_tys = Vec::with_capacity(vs.len());
        for ((v, v_is_ptr), &ty) in vs.iter().zip(&sig.params) {
            if matches!(ty, Ty::Void | Ty::Erased) {
                continue;
            }
            let want_ptr = is_ptr_ty(&ty);
            let coerced = self.coerce(v, *v_is_ptr, want_ptr);
            let pty = c_abi_param_ty(&ty);
            param_tys.push(pty);
            let cv = self.narrow_for_c_abi(&coerced, want_ptr, &ty);
            c_args.push(format!("{pty} {cv}"));
        }
        let ret_decl = c_abi_ret_ty(&sig.ret);
        let decl = format!("declare {ret_decl} @{shim_sym}({}) nounwind", param_tys.join(", "));
        self.m.declare_c(&shim_sym, &decl);
        if matches!(sig.ret, Ty::Void) {
            self.line(&format!("call void @{shim_sym}({})", c_args.join(", ")));
            (box_const(0), true)
        } else {
            let raw = self.t();
            self.line(&format!(
                "{raw} = call {ret_decl} @{shim_sym}({})",
                c_args.join(", ")
            ));
            self.widen_from_c_abi(&raw, &sig.ret)
        }
    }

    /// Call a Lean-defined function: uses stock C ABI (`ccc` + `zeroext`) when `callee` lives in
    /// stock's prebuilt core archives, and fast internal `@t_*` otherwise.
    fn call_lean_fn(&mut self, name: &ExeName, vs: &[(String, bool)], tail: bool) -> (String, bool) {
        if self.m.world.is_stock_core_decl(name) {
            return self.call_stock_core_fn(name, vs);
        }
        self.call_tail_fn(name, None, vs, tail)
    }

    /// Call a function defined in stock's prebuilt `libInit.a`/`libStd.a`/`libLean.a`/`libLake.a`
    /// using stock `EmitC.lean:942-964`'s exact C ABI (dropping `Ty::Void`, `zeroext` on `i8`/`i16`,
    /// `ptr %buf` for `> 16` boxed functions).
    fn call_stock_core_fn(&mut self, name: &ExeName, vs: &[(String, bool)]) -> (String, bool) {
        let c_sym = self.m.world.c_name(name);
        let (ptys, ret) = self
            .m
            .world
            .decl_sig(name)
            .unwrap_or_else(|| (vec![Ty::Object; vs.len()], Ty::Object));
        let non_void: Vec<((String, bool), Ty)> = vs
            .iter()
            .zip(ptys.iter())
            .filter(|(_, ty)| !matches!(ty, Ty::Void))
            .map(|(v, &ty)| (v.clone(), ty))
            .collect();
        let ret_decl = c_abi_ret_ty(&ret);
        let boxed_wide = non_void.len() > 16 && name.is_boxed();
        if boxed_wide {
            let ptrs: Vec<String> = non_void
                .iter()
                .map(|((v, is_p), _)| self.coerce(v, *is_p, true))
                .collect();
            self.fill_buf_ptrs(&ptrs);
            let decl = format!("declare {ret_decl} @{c_sym}(ptr) nounwind");
            self.m.declare_c(&c_sym, &decl);
            let raw = self.t();
            self.line(&format!("{raw} = call {ret_decl} @{c_sym}(ptr %buf)"));
            self.widen_from_c_abi(&raw, &ret)
        } else {
            let mut c_args = Vec::with_capacity(non_void.len());
            let mut param_tys = Vec::with_capacity(non_void.len());
            for ((v, is_p), ty) in &non_void {
                let pty = c_abi_param_ty(ty);
                param_tys.push(pty);
                let cv = self.narrow_for_c_abi(v, *is_p, ty);
                c_args.push(format!("{pty} {cv}"));
            }
            let decl = format!("declare {ret_decl} @{c_sym}({}) nounwind", param_tys.join(", "));
            self.m.declare_c(&c_sym, &decl);
            let raw = self.t();
            self.line(&format!(
                "{raw} = call {ret_decl} @{c_sym}({})",
                c_args.join(", ")
            ));
            self.widen_from_c_abi(&raw, &ret)
        }
    }

    fn call_tail_fn(
        &mut self,
        name: &ExeName,
        worker: Option<BorrowWorkerSummary>,
        vs: &[(String, bool)],
        tail: bool,
    ) -> (String, bool) {
        let arity = vs.len();
        let sym = match worker {
            None => {
                if !self.m.defined_fns.contains(name) {
                    self.m.extern_fn_decls.insert((name.clone(), arity));
                }
                fn_sym(name)
            }
            Some(ws) => {
                if !self.m.defined_borrow_workers.contains(&(name.clone(), ws)) {
                    self.m.extern_borrow_decls.insert((name.clone(), ws, arity));
                }
                borrow_worker_sym(name, ws)
            }
        };
        let (ptys, ret) = self.m.fn_sig(name, arity);
        let shimmed = exe_tail_shimmed(arity);
        let mut args = Vec::with_capacity(arity + 1);
        for ((v, is_p), pty) in vs.iter().zip(&ptys) {
            let ll_ty = exe_fn_param_ty(arity, pty);
            let want_ptr = ll_ty == "ptr";
            let cv = self.coerce(v, *is_p, want_ptr);
            args.push(format!("{ll_ty} {cv}"));
        }
        if exe_tail_padded(args.len()) {
            args.push("i64 0".into());
        }
        let callee_cc = exe_fn_cc(arity);
        let caller_cc = exe_fn_cc(self.nparams);
        let rty = exe_fn_ret_ty(arity, &ret);
        let raw = self.t();
        if !tail && shimmed {
            self.m.shims.insert(args.len());
            self.line(&format!(
                "{raw} = call i64 @leap.exe.tshim.{}(ptr {sym}, {})",
                args.len(),
                args.join(", ")
            ));
            let want_ptr = is_ptr_ty(&ret);
            return (self.coerce(&raw, false, want_ptr), want_ptr);
        }
        self.wide_tail |= shimmed;
        let kw = if tail && callee_cc == caller_cc { "tail " } else { "" };
        self.line(&format!(
            "{raw} = {kw}call {callee_cc}{rty} {sym}({})",
            args.join(", ")
        ));
        if rty == "ptr" {
            (raw, true)
        } else if rty == "i64" {
            let want_ptr = is_ptr_ty(&ret);
            (self.coerce(&raw, false, want_ptr), want_ptr)
        } else {
            self.widen_from_c_abi(&raw, &ret)
        }
    }

    fn eval_expr(&mut self, e: &Expr, ty: &Ty, tail: bool) -> (String, bool) {
        match e {
            Expr::Ctor(info, ys) => {
                if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                    (box_const(info.cidx as u64), true)
                } else {
                    let r = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                    self.ctor_fields(&r, &ys[..info.size as usize]);
                    (r, true)
                }
            }
            Expr::Reset(n, y) => {
                // Match `EmitC.lean:591-600`: `Reset` is always emitted on a heap object.
                let o = self.rd_ptr(*y);
                self.assume_heap(&o);
                let rc = self.t();
                self.line(&format!("{rc} = load i32, ptr {o}, align 4"));
                let c = self.t();
                self.line(&format!("{c} = icmp eq i32 {rc}, 1"));
                let (excl, shared, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {c}, label %{excl}, label %{shared}"));
                self.begin(&excl);
                for i in 0..*n {
                    let f = self.load_ptr(&o, layout::ctor_word(i as u64));
                    self.dec_obj(&f);
                }
                let excl_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&shared);
                self.dec_ref(&o);
                let shared_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                (self.phi_ptr((&o, &excl_end), (&box_const(0), &shared_end)), true)
            }
            Expr::Reuse(y, info, upd, ys) => {
                let o = self.rd_ptr(*y);
                let s = self.is_scalar(&o);
                let (fresh, keep, done) = (self.l(), self.l(), self.l());
                self.line(&format!("br i1 {s}, label %{fresh}, label %{keep}"));
                self.begin(&fresh);
                let n = self.alloc_ctor(info.cidx, info.size, 8 * info.usize + info.ssize);
                let fresh_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&keep);
                if *upd {
                    self.store("i8", &o, layout::TAG, &info.cidx.to_string());
                }
                let keep_end = self.cur();
                self.line(&format!("br label %{done}"));
                self.begin(&done);
                let r = self.phi_ptr((&n, &fresh_end), (&o, &keep_end));
                self.ctor_fields(&r, &ys[..info.size as usize]);
                (r, true)
            }
            Expr::Proj(i, y) => {
                let o = self.rd_ptr(*y);
                self.assume_heap(&o);
                (self.load_ptr(&o, layout::ctor_word(*i as u64)), true)
            }
            Expr::UProj(i, y) => {
                let o = self.rd_ptr(*y);
                self.assume_heap(&o);
                (self.load("i64", &o, layout::ctor_word(*i as u64)), false)
            }
            Expr::SProj(n, off, y) => {
                let o = self.rd_ptr(*y);
                self.assume_heap(&o);
                (
                    self.load(scalar_ll_ty(ty), &o, layout::ctor_scalar(*n as u64, *off as u64)),
                    false,
                )
            }
            Expr::Fap(k, ys) => {
                if let CalleeTarget::BorrowWorker(callee, ws) = &self.callees[*k as usize] {
                    let callee = callee.clone();
                    let ws = *ws;
                    let (ptys, _) = self.m.fn_sig(&callee, ys.len());
                    let vs: Vec<(String, bool)> = ys
                        .iter()
                        .zip(ptys.iter().chain(std::iter::repeat(&Ty::Object)))
                        .map(|(a, pty)| {
                            let wp = is_ptr_ty(pty);
                            (self.arg_as(a, wp), wp)
                        })
                        .collect();
                    return self.call_tail_fn(&callee, Some(ws), &vs, tail);
                }
                let callee = self.callees[*k as usize].name().clone();
                if let Some(sig) = self.m.world.c_extern(&callee) {
                    let vs: Vec<(String, bool)> = ys
                        .iter()
                        .zip(sig.params.iter().chain(std::iter::repeat(&Ty::Object)))
                        .map(|(a, pty)| {
                            let wp = is_ptr_ty(pty);
                            (self.arg_as(a, wp), wp)
                        })
                        .collect();
                    return self.call_c_extern(&callee, &sig, &vs, tail);
                }
                if ys.is_empty() {
                    // Static `.rodata` simple ground declaration (`SimpleGroundExpr.lean` / `EmitC.lean:309`).
                    if let Some(gsym) = self.m.static_ground.get(&callee).cloned() {
                        return (gsym, true);
                    }
                    // Local closed term: lazy thread-safe `lean_*_once` fast/cold path (`EmitC.lean:633`).
                    if let Some(&cty) = self.m.local_closed_terms.get(&callee) {
                        let mang = callee.mangle("");
                        let tag = self.m.mod_tag.clone();
                        let (cold_fn, ct, ret_decl) = once_cold_fn(&cty);
                        let st = self.t();
                        self.line(&format!(
                            "{st} = load atomic i32, ptr @closed.{tag}.{mang}.once acquire, align 4"
                        ));
                        let ok = self.t();
                        self.line(&format!("{ok} = icmp eq i32 {st}, 1"));
                        let (fast, slow, done) = (self.l(), self.l(), self.l());
                        self.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
                        self.begin(&fast);
                        let vf = self.t();
                        self.line(&format!("{vf} = load {ct}, ptr @closed.{tag}.{mang}.val"));
                        let (wf, is_p) = self.widen_from_c_abi(&vf, &cty);
                        let fast_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&slow);
                        let vs_val = self.t();
                        self.line(&format!(
                            "{vs_val} = call {ret_decl} {cold_fn}(ptr @closed.{tag}.{mang}.val, ptr @closed.{tag}.{mang}.once, ptr @closed.{tag}.{mang}.init)"
                        ));
                        let (ws, _) = self.widen_from_c_abi(&vs_val, &cty);
                        let slow_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&done);
                        let res = if is_p {
                            self.phi_ptr((&wf, &fast_end), (&ws, &slow_end))
                        } else {
                            self.phi((&wf, &fast_end), (&ws, &slow_end))
                        };
                        return (res, is_p);
                    }
                    let gty = self
                        .m
                        .defined_globals
                        .get(&callee)
                        .copied()
                        .or_else(|| self.m.world.nullary_ty(&callee))
                        .unwrap_or(Ty::Object);
                    let ct = c_abi_ty(&gty);
                    let g = public_c_sym(self.m.world, &callee);
                    if !self.m.defined_globals.contains_key(&callee) {
                        self.m.extern_global_decls.insert((g.clone(), ct));
                    }
                    let raw = self.t();
                    self.line(&format!("{raw} = load {ct}, ptr {g}"));
                    return self.widen_from_c_abi(&raw, &gty);
                }
                let (ptys, _) = self.m.fn_sig(&callee, ys.len());
                let vs: Vec<(String, bool)> = ys
                    .iter()
                    .zip(ptys.iter().chain(std::iter::repeat(&Ty::Object)))
                    .map(|(a, pty)| {
                        let wp = is_ptr_ty(pty);
                        (self.arg_as(a, wp), wp)
                    })
                    .collect();
                self.call_lean_fn(&callee, &vs, tail)
            }
            Expr::Pap(k, ys) => {
                let callee = self.callees[*k as usize].name().clone();
                let arity = self.m.world.arity(&callee).unwrap_or_else(|| {
                    panic!("lean-native exe: missing arity for Pap callee '{callee}'")
                });
                if ys.is_empty() {
                    let id = self.m.intern_static_pap(&callee, arity);
                    return (format!("@pap.{}.{id}", self.m.mod_tag), true);
                }
                let csym = self.m.resolve_closure_sym(&callee, arity);
                let vs: Vec<String> = ys.iter().map(|a| self.arg_as(a, true)).collect();
                // Stock `lean_alloc_closure` (`lean.h:985-994`): `lean_alloc_object(24 + 8 * fixed)`.
                let fixed = vs.len();
                let total_bytes = layout::CLOSURE_ARGS + 8 * (fixed as u64);
                let obj = self.t();
                self.line(&format!(
                    "{obj} = call noalias noundef nonnull align 8 ptr @lean_alloc_object(i64 {total_bytes})"
                ));
                self.store("i32", &obj, 0, "1");
                self.store("i8", &obj, layout::OTHER, "0");
                self.store("i8", &obj, layout::TAG, "245");
                self.store_ptr(&obj, layout::CLOSURE_FUN, &csym);
                self.store("i16", &obj, layout::CLOSURE_ARITY, &arity.to_string());
                self.store("i16", &obj, layout::CLOSURE_FIXED, &fixed.to_string());
                for (i, v) in vs.iter().enumerate() {
                    self.store_ptr(&obj, layout::CLOSURE_ARGS + 8 * (i as u64), v);
                }
                (obj, true)
            }
            Expr::Ap(x, ys) => {
                let f = self.rd_ptr(*x);
                let vs: Vec<String> = ys.iter().map(|a| self.arg_as(a, true)).collect();
                if vs.is_empty() {
                    return (f, true);
                }
                if vs.len() <= 16 {
                    let mut args = Vec::with_capacity(1 + vs.len());
                    args.push(format!("ptr {f}"));
                    for v in &vs {
                        args.push(format!("ptr {v}"));
                    }
                    let r = self.t();
                    let kw = if tail && exe_fn_cc(self.nparams).is_empty() && vs.len() <= 5 {
                        "tail call"
                    } else {
                        "call"
                    };
                    self.line(&format!(
                        "{r} = {kw} ptr @lean_apply_{}({})",
                        vs.len(),
                        args.join(", ")
                    ));
                    (r, true)
                } else {
                    self.fill_buf_ptrs(&vs);
                    let r = self.t();
                    self.line(&format!(
                        "{r} = call ptr @lean_apply_n(ptr {f}, i32 {}, ptr %buf)",
                        vs.len()
                    ));
                    (r, true)
                }
            }
            Expr::Box(bty, x) => {
                let v = self.rd_i64(*x);
                let res = match bty {
                    Ty::U8 | Ty::U16 | Ty::U32 => self.bx(&v),
                    Ty::U64 | Ty::USize | Ty::Float => {
                        let o = self.alloc_ctor(0, 0, 8);
                        self.store("i64", &o, layout::HEADER, &v);
                        o
                    }
                    Ty::Float32 => {
                        let o = self.alloc_ctor(0, 0, 4);
                        self.store("i32", &o, layout::HEADER, &v);
                        o
                    }
                    _ => self.coerce(&v, false, true),
                };
                (res, true)
            }
            Expr::Unbox(x) => {
                let o = self.rd_ptr(*x);
                let res = match ty {
                    Ty::U8 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 255"));
                        m
                    }
                    Ty::U16 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 65535"));
                        m
                    }
                    Ty::U32 => {
                        let u = self.unbx(&o);
                        let m = self.t();
                        self.line(&format!("{m} = and i64 {u}, 4294967295"));
                        m
                    }
                    Ty::U64 | Ty::USize | Ty::Float => self.load("i64", &o, layout::HEADER),
                    Ty::Float32 => self.load("i32", &o, layout::HEADER),
                    _ => self.coerce(&o, true, false),
                };
                (res, false)
            }
            Expr::Lit(Lit::Num(n)) => {
                if ty.is_obj() {
                    if n.is_scalar() {
                        (box_const(n.to_u64_wrapping()), true)
                    } else {
                        let dec = n.big().to_string();
                        let id = self.m.intern_nat(&dec);
                        let tag = self.m.mod_tag.clone();
                        let st = self.t();
                        self.line(&format!(
                            "{st} = load atomic i32, ptr @nat.once.{tag}.{id} acquire, align 4"
                        ));
                        let ok = self.t();
                        self.line(&format!("{ok} = icmp eq i32 {st}, 1"));
                        let (fast, slow, done) = (self.l(), self.l(), self.l());
                        self.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
                        self.begin(&fast);
                        let vf = self.t();
                        self.line(&format!("{vf} = load ptr, ptr @nat.val.{tag}.{id}, align 8"));
                        self.line(&format!("br label %{done}"));
                        self.begin(&slow);
                        let vs_val = self.t();
                        self.line(&format!(
                            "{vs_val} = call ptr @lean_obj_once_cold(ptr @nat.val.{tag}.{id}, ptr @nat.once.{tag}.{id}, ptr @nat.init.{tag}.{id})"
                        ));
                        let slow_end = self.cur();
                        self.line(&format!("br label %{done}"));
                        self.begin(&done);
                        (self.phi_ptr((&vf, &fast), (&vs_val, &slow_end)), true)
                    }
                } else {
                    (n.to_u64_wrapping().to_string(), false)
                }
            }
            Expr::Lit(Lit::Str(s)) => (self.static_str_ptr(s.as_str()), true),
            Expr::IsShared(x) => {
                // Match `EmitC.lean:693`: `!lean_is_exclusive(x)` (always a heap object).
                let o = self.rd_ptr(*x);
                self.assume_heap(&o);
                let rc = self.t();
                self.line(&format!("{rc} = load i32, ptr {o}, align 4"));
                let ne1 = self.t();
                self.line(&format!("{ne1} = icmp ne i32 {rc}, 1"));
                let v = self.t();
                self.line(&format!("{v} = zext i1 {ne1} to i64"));
                (v, false)
            }
        }
    }

    fn emit_block(&mut self, b: &Block) {
        let tail_var = match &*b.term {
            Term::Ret(Arg::Var(x)) => Some(*x),
            _ => None,
        };
        let n = b.instrs.len();
        for (idx, ins) in b.instrs.iter().enumerate() {
            let is_tail_vdecl =
                idx + 1 == n && matches!(ins, Instr::VDecl(x, _, _) if tail_var == Some(*x));
            match ins {
                Instr::VDecl(x, ty, e) => {
                    // Self-tail-call loop lowering.
                    if is_tail_vdecl
                        && let Expr::Fap(k, ys) = e
                        && self.callees[*k as usize] == self.me_target
                        && ys.len() == self.nparams
                        && self.nparams > 0
                    {
                        let params = self.code.params.clone();
                        let vs: Vec<(String, bool)> = ys
                            .iter()
                            .zip(&params)
                            .map(|(a, &p)| {
                                let wp = self.var_is_ptr.get(p as usize).copied().unwrap_or(true);
                                (self.arg_as(a, wp), wp)
                            })
                            .collect();
                        for (p, (v, is_p)) in params.into_iter().zip(vs) {
                            self.st_var(p, &v, is_p);
                        }
                        self.line("br label %start");
                        return;
                    }
                    let (v, v_is_p) = self.eval_expr(e, ty, is_tail_vdecl);
                    self.st_var(*x, &v, v_is_p);
                    match e {
                        Expr::Reset(_, y) | Expr::Reuse(y, _, _, _) => {
                            if let Some(slot) = self.known_ctor_objs.get_mut(*y as usize) {
                                *slot = None;
                            }
                        }
                        _ => {}
                    }
                    if let Some(slot) = self.known_ctor_objs.get_mut(*x as usize) {
                        *slot = match e {
                            Expr::Ctor(info, _) | Expr::Reuse(_, info, _, _)
                                if info.size > 0 || info.usize > 0 || info.ssize > 0 =>
                            {
                                Some(info.size)
                            }
                            _ => None,
                        };
                    }
                }
                Instr::Set(x, i, a) => {
                    let o = self.rd_ptr(*x);
                    self.assume_heap(&o);
                    let v = self.arg_as(a, true);
                    self.store_ptr(&o, layout::ctor_word(*i as u64), &v);
                }
                Instr::SetTag(x, c) => {
                    let o = self.rd_ptr(*x);
                    self.assume_heap(&o);
                    self.store("i8", &o, layout::TAG, &c.to_string());
                }
                Instr::USet(x, i, y) => {
                    let o = self.rd_ptr(*x);
                    self.assume_heap(&o);
                    let v = self.rd_i64(*y);
                    self.store("i64", &o, layout::ctor_word(*i as u64), &v);
                }
                Instr::SSet(x, n_objs, off, y, ty) => {
                    let o = self.rd_ptr(*x);
                    self.assume_heap(&o);
                    let v = self.rd_i64(*y);
                    self.store(
                        scalar_ll_ty(ty),
                        &o,
                        layout::ctor_scalar(*n_objs as u64, *off as u64),
                        &v,
                    );
                }
                Instr::Inc(x, cnt, check) => {
                    let o = self.rd_ptr(*x);
                    if *check {
                        self.inc_n(&o, *cnt);
                    } else {
                        self.inc_ref_n(&o, *cnt);
                    }
                }
                Instr::Dec(x, cnt, check) => {
                    let o = self.rd_ptr(*x);
                    if *cnt == 1
                        && !*check
                        && let Some(objs) =
                            self.known_ctor_objs.get(*x as usize).copied().flatten()
                        && objs <= 8
                    {
                        self.dec_ref_known(&o, objs);
                    } else {
                        for _ in 0..*cnt {
                            if *check {
                                self.dec_obj(&o);
                            } else {
                                self.dec_ref(&o);
                            }
                        }
                    }
                }
                Instr::Del(x) => {
                    // Match `lean.h:611-615` (`lean_del_object`): `x` comes from `Reset`, which
                    // yields `lean_box(0)` (scalar) when the source object was shared.
                    let o = self.rd_ptr(*x);
                    let s = self.is_scalar(&o);
                    let (del, done) = (self.l(), self.l());
                    self.line(&format!("br i1 {s}, label %{done}, label %{del}, !prof !0"));
                    self.begin(&del);
                    self.line(&format!("call void @lean_free_object(ptr {o})"));
                    self.line(&format!("br label %{done}"));
                    self.begin(&done);
                }
            }
        }
        match &*b.term {
            Term::Ret(a) => {
                let ret_ty = self.ret_ty;
                let rty = if self.ret_c_abi {
                    c_abi_ty(&ret_ty)
                } else {
                    exe_fn_ret_ty(self.nparams, &ret_ty)
                };
                if rty == "ptr" {
                    let v = self.arg_as(a, true);
                    self.line(&format!("ret ptr {v}"));
                } else if rty == "i64" {
                    let v = self.arg_as(a, false);
                    self.line(&format!("ret i64 {v}"));
                } else {
                    let v = self.arg_as(a, false);
                    let rv = self.narrow_for_c_abi(&v, false, &ret_ty);
                    self.line(&format!("ret {rty} {rv}"));
                }
            }
            Term::Jmp(j, ys) => {
                let params: Vec<u32> = self.code.jps[*j as usize].params.iter().map(|p| p.x).collect();
                let vs: Vec<(String, bool)> = ys
                    .iter()
                    .zip(&params)
                    .map(|(a, &p)| {
                        let wp = self.var_is_ptr.get(p as usize).copied().unwrap_or(true);
                        (self.arg_as(a, wp), wp)
                    })
                    .collect();
                for (p, (v, is_p)) in params.into_iter().zip(vs) {
                    self.st_var(p, &v, is_p);
                }
                self.line(&format!("br label %jp{j}"));
            }
            Term::Unreachable => {
                self.line("call void @lean_internal_panic_unreachable()");
                self.line("unreachable");
            }
            Term::Case(_, x, ty, alts) => {
                let tag = if ty.is_obj() {
                    let v = self.rd_ptr(*x);
                    let sc = self.is_scalar(&v);
                    let (l_sc, l_ob, l_end) = (self.l(), self.l(), self.l());
                    self.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_ob}"));
                    self.begin(&l_sc);
                    let ts = self.unbx(&v);
                    self.line(&format!("br label %{l_end}"));
                    self.begin(&l_ob);
                    let to = self.load("i8", &v, layout::TAG);
                    self.line(&format!("br label %{l_end}"));
                    self.begin(&l_end);
                    self.phi((&ts, &l_sc), (&to, &l_ob))
                } else {
                    self.rd_i64(*x)
                };
                // Match `EmitC.lean:874-891`: an exhaustive `Case` (no explicit default arm) uses
                // its last arm as the `switch` default so 2-arm cases lower to a single compare
                // without an unreachable panic block.
                let mut default_lbl = None;
                let mut cases = Vec::new();
                let mut alt_blocks = Vec::new();
                for (cidx, heap_objs, blk) in alts {
                    let lbl = self.l();
                    if let Some(c) = cidx {
                        cases.push((*c, lbl.clone()));
                    } else {
                        default_lbl = Some(lbl.clone());
                    }
                    alt_blocks.push((lbl, *heap_objs, blk));
                }
                let mut emit_unreachable_def = false;
                let def = if let Some(d) = default_lbl {
                    d
                } else if let Some((_, last_lbl)) = cases.pop() {
                    last_lbl
                } else {
                    emit_unreachable_def = true;
                    self.l()
                };
                if cases.len() == 1 {
                    let (c, ref lbl) = cases[0];
                    let cmp = self.t();
                    self.line(&format!("{cmp} = icmp eq i64 {tag}, {c}"));
                    self.line(&format!("br i1 {cmp}, label %{lbl}, label %{def}"));
                } else {
                    let mut sw = format!("switch i64 {tag}, label %{def} [");
                    for (c, lbl) in &cases {
                        let _ = write!(sw, " i64 {c}, label %{lbl}");
                    }
                    sw.push_str(" ]");
                    self.line(&sw);
                }
                let saved_known = self.known_ctor_objs.clone();
                for (lbl, heap_objs, blk) in alt_blocks {
                    self.known_ctor_objs.clone_from(&saved_known);
                    if ty.is_obj()
                        && let Some(objs) = heap_objs
                        && let Some(slot) = self.known_ctor_objs.get_mut(*x as usize)
                    {
                        *slot = Some(objs);
                    }
                    self.begin(&lbl);
                    self.emit_block(blk);
                }
                self.known_ctor_objs = saved_known;
                if emit_unreachable_def {
                    self.begin(&def);
                    self.line("call void @lean_internal_panic_unreachable()");
                    self.line("unreachable");
                }
            }
        }
    }
}

/// Emit a public C-ABI entry `@<c_sym_name>` forwarding to internal `@t_<mangled>`,
/// following `EmitC.lean:942-964`:
/// - Drops `Ty::Void` parameters (`paramsWithoutVoid`), so zero-arg IO actions take `()` in C.
/// - Uses `ptr %_args` (`lean_object**`) strictly when `c_ps.len() > 16 && is_boxed_name(decl_name)`;
///   unboxed 17+ arg `@[export]`s receive all parameters directly via C ABI.
/// - Applies `zeroext` to `i8`/`i16` parameters and return values (required by clang callees and
///   Apple AArch64 ABI) and emits `dso_local` + `nounwind uwtable` matching stock `leanc` C mode.
/// Whether `@<c_sym_name>` has the exact same C calling convention, parameter types, and return
/// type as `@t_<mangled>`, so it can be emitted as a zero-cost LLVM symbol alias instead of a
/// forwarding wrapper function.
fn can_alias_public_c(head: &DeclHead) -> bool {
    let n = head.params.len();
    let reg_limit = if cfg!(target_arch = "aarch64") { 8 } else { 6 };
    if n == 0 || n > reg_limit {
        return false;
    }
    let params_match = head.params.iter().all(|p| {
        !matches!(
            p.ty,
            Ty::Void | Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32
        )
    });
    let ret_matches = !matches!(
        head.ret,
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::Float | Ty::Float32
    );
    params_match && ret_matches
}

fn emit_public_c_wrapper(
    body_out: &mut String,
    shims: &mut BTreeSet<usize>,
    decl_name: &ExeName,
    c_sym_name: &str,
    head: &DeclHead,
    noinline_call: bool,
) {
    let sym = fn_sym(decl_name);
    if can_alias_public_c(head) {
        let _ = writeln!(body_out, "@{c_sym_name} = dso_local alias i8, ptr {sym}");
        return;
    }
    let n = head.params.len();
    let c_ps: Vec<(usize, &Ty)> = head
        .params
        .iter()
        .enumerate()
        .filter(|(_, p)| !matches!(p.ty, Ty::Void))
        .map(|(i, p)| (i, &p.ty))
        .collect();
    let ret_decl = c_abi_ret_ty(&head.ret);
    let ret_ct = c_abi_ty(&head.ret);
    let boxed_wide = c_ps.len() > 16 && decl_name.is_boxed();
    let shimmed = exe_tail_shimmed(n);

    let mut call_args: Vec<String> = head
        .params
        .iter()
        .map(|p| {
            if exe_fn_param_ty(n, &p.ty) == "ptr" {
                format!("ptr {}", box_const(0))
            } else {
                "i64 1".to_owned()
            }
        })
        .collect();
    if boxed_wide {
        let _ = writeln!(body_out, "define dso_local {ret_decl} @{c_sym_name}(ptr %_args) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        for (ci, (pi, ty)) in c_ps.iter().enumerate() {
            let target_ty = exe_fn_param_ty(n, ty);
            let _ = writeln!(body_out, "  %ap{ci} = getelementptr {target_ty}, ptr %_args, i64 {ci}");
            let _ = writeln!(body_out, "  %a{ci} = load {target_ty}, ptr %ap{ci}, align 8");
            call_args[*pi] = format!("{target_ty} %a{ci}");
        }
    } else {
        let cparams: String = c_ps
            .iter()
            .enumerate()
            .map(|(ci, (_, ty))| format!("{} %ca{ci}", c_abi_param_ty(ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(body_out, "define dso_local {ret_decl} @{c_sym_name}({cparams}) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        for (ci, (pi, ty)) in c_ps.iter().enumerate() {
            let target_ty = exe_fn_param_ty(n, ty);
            let w = match ty {
                Ty::U8 | Ty::U16 | Ty::U32 => {
                    let _ = writeln!(body_out, "  %w{ci} = zext {} %ca{ci} to i64", c_abi_ty(ty));
                    format!("i64 %w{ci}")
                }
                Ty::U64 | Ty::USize => format!("i64 %ca{ci}"),
                Ty::Float => {
                    let _ = writeln!(body_out, "  %w{ci} = bitcast double %ca{ci} to i64");
                    format!("i64 %w{ci}")
                }
                Ty::Float32 => {
                    let _ = writeln!(body_out, "  %wb{ci} = bitcast float %ca{ci} to i32");
                    let _ = writeln!(body_out, "  %w{ci} = zext i32 %wb{ci} to i64");
                    format!("i64 %w{ci}")
                }
                _ => {
                    if target_ty == "ptr" {
                        format!("ptr %ca{ci}")
                    } else {
                        let _ = writeln!(body_out, "  %w{ci} = ptrtoint ptr %ca{ci} to i64");
                        format!("i64 %w{ci}")
                    }
                }
            };
            call_args[*pi] = w;
        }
    }
    if exe_tail_padded(n) {
        call_args.push("i64 0".into());
    }
    let cc = exe_fn_cc(n);
    let inner_rty = exe_fn_ret_ty(n, &head.ret);
    let call_attr = if noinline_call { " noinline" } else { "" };
    if shimmed {
        shims.insert(call_args.len());
        let _ = writeln!(
            body_out,
            "  %r = call i64 @leap.exe.tshim.{}(ptr {sym}, {}){call_attr}",
            call_args.len(),
            call_args.join(", ")
        );
    } else {
        let direct_ret = inner_rty == ret_ct;
        let tail_kw = if cc.is_empty() && direct_ret { "tail " } else { "" };
        let _ = writeln!(
            body_out,
            "  %r = {tail_kw}call {cc}{inner_rty} {sym}({}){call_attr}",
            call_args.join(", ")
        );
        if direct_ret {
            let _ = writeln!(body_out, "  ret {ret_ct} %r\n}}");
            return;
        }
    }
    match head.ret {
        Ty::U8 | Ty::U16 | Ty::U32 => {
            let _ = writeln!(body_out, "  %rc = trunc i64 %r to {ret_ct}\n  ret {ret_ct} %rc");
        }
        Ty::U64 | Ty::USize => body_out.push_str("  ret i64 %r\n"),
        Ty::Float => body_out.push_str("  %rc = bitcast i64 %r to double\n  ret double %rc\n"),
        Ty::Float32 => body_out.push_str(
            "  %r32 = trunc i64 %r to i32\n  %rc = bitcast i32 %r32 to float\n  ret float %rc\n",
        ),
        _ => {
            if inner_rty == "ptr" {
                body_out.push_str("  ret ptr %r\n");
            } else {
                body_out.push_str("  %rc = inttoptr i64 %r to ptr\n  ret ptr %rc\n");
            }
        }
    }
    body_out.push_str("}\n");
}

fn emit_store_c_abi(body_out: &mut String, step: usize, word_var: &str, ty: &Ty, global_ptr: &str) {
    let ct = c_abi_ty(ty);
    match ty {
        Ty::U8 | Ty::U16 | Ty::U32 => {
            let _ = writeln!(body_out, "  %st{step} = trunc i64 {word_var} to {ct}");
            let _ = writeln!(body_out, "  store {ct} %st{step}, ptr {global_ptr}");
        }
        Ty::U64 | Ty::USize => {
            let _ = writeln!(body_out, "  store i64 {word_var}, ptr {global_ptr}");
        }
        Ty::Float => {
            let _ = writeln!(body_out, "  %st{step} = bitcast i64 {word_var} to double");
            let _ = writeln!(body_out, "  store double %st{step}, ptr {global_ptr}");
        }
        Ty::Float32 => {
            let _ = writeln!(body_out, "  %st32_{step} = trunc i64 {word_var} to i32");
            let _ = writeln!(body_out, "  %st{step} = bitcast i32 %st32_{step} to float");
            let _ = writeln!(body_out, "  store float %st{step}, ptr {global_ptr}");
        }
        _ => {
            let _ = writeln!(body_out, "  store ptr {word_var}, ptr {global_ptr}, align 8");
        }
    }
}

fn emit_unbox_init_value(body_out: &mut String, step: usize, boxed_ptr: &str, ty: &Ty) -> String {
    match ty {
        Ty::U8 => {
            let _ = writeln!(body_out, "  %ui{step} = ptrtoint ptr {boxed_ptr} to i64");
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 %ui{step}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 255");
            format!("%uv{step}")
        }
        Ty::U16 => {
            let _ = writeln!(body_out, "  %ui{step} = ptrtoint ptr {boxed_ptr} to i64");
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 %ui{step}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 65535");
            format!("%uv{step}")
        }
        Ty::U32 => {
            let _ = writeln!(body_out, "  %ui{step} = ptrtoint ptr {boxed_ptr} to i64");
            let _ = writeln!(body_out, "  %ub{step} = lshr i64 %ui{step}, 1");
            let _ = writeln!(body_out, "  %uv{step} = and i64 %ub{step}, 4294967295");
            format!("%uv{step}")
        }
        Ty::U64 | Ty::USize | Ty::Float => {
            let _ = writeln!(
                body_out,
                "  %uf{step} = getelementptr i8, ptr {boxed_ptr}, i64 {}",
                layout::HEADER
            );
            let _ = writeln!(body_out, "  %uv{step} = load i64, ptr %uf{step}");
            format!("%uv{step}")
        }
        Ty::Float32 => {
            let _ = writeln!(
                body_out,
                "  %uf{step} = getelementptr i8, ptr {boxed_ptr}, i64 {}",
                layout::HEADER
            );
            let _ = writeln!(body_out, "  %u32_{step} = load i32, ptr %uf{step}");
            let _ = writeln!(body_out, "  %uv{step} = zext i32 %u32_{step} to i64");
            format!("%uv{step}")
        }
        _ => boxed_ptr.to_owned(),
    }
}

/// Emit standalone LLVM IR for one module.
pub fn emit_exe_module(info: &ExeModuleInfo<'_>, world: &ExeWorld) -> String {
    emit_exe_module_with_refs_in_closure(info, world, None, false).ll_ir
}

/// Emit standalone LLVM IR for one module along with the sorted, deduplicated public C symbol
/// names (`world.c_name`) of all external IR declarations referenced by this module (matching
/// `EmitC`'s `references` list for `abi.tsv` / `loaders.tsv` validation), plus any generated
/// C shims needed for arbitrary `@[extern c inline "..."]` patterns.
pub fn emit_exe_module_with_refs(
    info: &ExeModuleInfo<'_>,
    world: &ExeWorld,
    debug_info: bool,
) -> EmittedExeModule {
    emit_exe_module_with_refs_in_closure(info, world, None, debug_info)
}

/// Emit standalone LLVM IR for one module, restricting cross-module borrow-worker resolution
/// strictly to `allowed_mods` (this module's transitive import closure plus stock base world).
pub fn emit_exe_module_with_refs_in_closure(
    info: &ExeModuleInfo<'_>,
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    debug_info: bool,
) -> EmittedExeModule {
    let mut emitted = emit_exe_module_cgus(
        info,
        world,
        allowed_mods,
        None,
        debug_info,
        CguSplitConfig::single(),
        &[],
    );
    EmittedExeModule {
        ll_ir: emitted.cgus.pop().map(|c| c.ll_ir).unwrap_or_default(),
        ir_refs: emitted.ir_refs,
        inline_c_shims: emitted.inline_c_shims,
    }
}

/// Emit standalone LLVM IR for one module split into one or more codegen units (cold startup CGUs
/// compiled at `-O0` and balanced regular CGUs compiled at full `-O3`), together with a
/// split-independent `canonical_ll_hash`.
///
/// When `runtime_only_core_mask` is `Some(core_mask)` for a `module` file, omit `meta` declarations,
/// compiler-generated auxiliaries that transitively reference `meta` declarations or imports outside
/// `(allowed_mods, core_mask)`, and `meta_initialize` / `initialize` so the resulting object has no
/// references to pruned `meta`-only modules or core archives.
pub fn emit_exe_module_cgus(
    info: &ExeModuleInfo<'_>,
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    runtime_only_core_mask: Option<u8>,
    debug_info: bool,
    split_cfg: CguSplitConfig,
    hash_prefix: &[u8],
) -> EmittedExeCgus {
    let mut m = ModuleEmitter::new(world, info.module_name.mangle(""));
    let mod_tag = m.mod_tag.clone();
    let mut callees = Callees::default();
    let mut fdecls: Vec<(DeclHead, Code, ExeName)> = Vec::new();
    let mut ordered_decls: Vec<(ExeName, bool, Ty)> = Vec::new();
    let mut seen_names: FxHashSet<ExeName> = FxHashSet::default();
    let mut last_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
    for (i, &d) in info.decls.iter().enumerate() {
        let head = decode_head(d);
        last_idx.insert(ExeName::from_lean(head.name()), i);
    }

    let init_target_names: FxHashSet<&ExeName> = info
        .inits
        .iter()
        .filter(|e| e.init_fn.is_some())
        .map(|e| &e.decl)
        .collect();
    let mut ground_defs: Vec<(String, String)> = Vec::new();
    let mut ground_exports: Vec<(String, String)> = Vec::new();
    let mut ground_info: FxHashMap<ExeName, GroundInfo> = FxHashMap::default();
    let mut ground_aux_idx: usize = 0;

    let mut raw_decls: Vec<(DeclHead, Code, ExeName)> = Vec::new();
    let mut extern_heads: Vec<(DeclHead, ExeName)> = Vec::new();
    for (i, &d) in info.decls.iter().enumerate() {
        let head = decode_head(d);
        let fname = ExeName::from_lean(head.name());
        if last_idx.get(&fname) != Some(&i) || !seen_names.insert(fname.clone()) {
            continue;
        }
        ordered_decls.push((fname.clone(), head.params.is_empty(), head.ret));
        if head.ext.is_some() {
            extern_heads.push((head, fname));
            continue;
        }
        let code = decode_code(&head, &mut callees);
        raw_decls.push((head, code, fname));
    }

    fn collect_block_callees(blk: &Block, callees: &[ExeName], out: &mut Vec<ExeName>) {
        for ins in &blk.instrs {
            if let Instr::VDecl(_, _, expr) = ins {
                match expr {
                    Expr::Fap(k, _) | Expr::Pap(k, _) => {
                        if let Some(name) = callees.get(*k as usize) {
                            out.push(name.clone());
                        }
                    }
                    _ => {}
                }
            }
        }
        if let Term::Case(_, _, _, alts) = &*blk.term {
            for (_, _, sub) in alts {
                collect_block_callees(sub, callees, out);
            }
        }
    }

    let runtime_only = runtime_only_core_mask.is_some() && info.is_module;
    if let Some(rt_core_mask) = runtime_only_core_mask
        && info.is_module
    {
        let mut all_local_names: FxHashSet<ExeName> =
            FxHashSet::with_capacity_and_hasher(raw_decls.len() + extern_heads.len(), Default::default());
        for (_, _, fname) in &raw_decls {
            all_local_names.insert(fname.clone());
        }
        for (_, fname) in &extern_heads {
            all_local_names.insert(fname.clone());
        }
        let mut comptime_only: FxHashSet<ExeName> = info.meta_decls.clone();
        let decl_callees: Vec<Vec<ExeName>> = raw_decls
            .iter()
            .map(|(_, code, _)| {
                let mut refs = Vec::new();
                collect_block_callees(&code.body, &callees.names, &mut refs);
                for jp in &code.jps {
                    collect_block_callees(&jp.body, &callees.names, &mut refs);
                }
                refs
            })
            .collect();
        loop {
            let mut progress = false;
            for ((_, _, fname), refs) in raw_decls.iter().zip(&decl_callees) {
                if comptime_only.contains(fname) {
                    continue;
                }
                let bad = refs.iter().any(|r| {
                    if all_local_names.contains(r) {
                        comptime_only.contains(r)
                    } else {
                        !world.decl_available_at_runtime(r, allowed_mods, rt_core_mask)
                    }
                });
                if bad {
                    comptime_only.insert(fname.clone());
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        raw_decls.retain(|(_, _, fname)| !comptime_only.contains(fname));
        extern_heads.retain(|(_, fname)| !comptime_only.contains(fname));
        ordered_decls.retain(|(fname, _, _)| !comptime_only.contains(fname));
    }

    // Reconstruct or finalize this module's borrowed-argument workers using strictly `allowed_mods`
    // (its own import closure) and require `lean_rt::ownership::check == Ok(true)` on every emitted
    // worker. When `world` already recorded this module's finalized workers via `apply_delta`,
    // skip module-wide `FnExcl` + candidate discovery completely (empty for ~95% of modules).
    let mut local_workers_map: FxHashMap<ExeName, BorrowWorkerSummary> = FxHashMap::default();
    let worker_bodies: FxHashMap<ExeName, (BorrowWorkerSummary, Code, Vec<CalleeTarget>)> =
        if let Some(precomputed) = world.module_borrow_workers.get(&info.module_name) {
            if precomputed.is_empty() {
                FxHashMap::default()
            } else {
                let inputs: Vec<BorrowDeclInput<'_>> = raw_decls
                    .iter()
                    .map(|(head, code, fname)| BorrowDeclInput {
                        name: fname,
                        head,
                        code: Some(code),
                        ext_kind: None,
                    })
                    .collect();
                let bodies = rewrite_precomputed_workers(
                    &inputs,
                    &callees.names,
                    world,
                    allowed_mods,
                    precomputed,
                );
                for (wname, (ws, _, _)) in &bodies {
                    local_workers_map.insert(wname.clone(), *ws);
                    m.defined_borrow_workers.insert((wname.clone(), *ws));
                }
                bodies
            }
        } else {
            let extern_kinds: Vec<Option<ExternEntryKind>> = extern_heads
                .iter()
                .map(|(_, fname)| world.c_extern(fname).map(|s| s.kind))
                .collect();
            let mut inputs: Vec<BorrowDeclInput<'_>> =
                Vec::with_capacity(raw_decls.len() + extern_heads.len());
            for (head, code, fname) in &raw_decls {
                inputs.push(BorrowDeclInput {
                    name: fname,
                    head,
                    code: Some(code),
                    ext_kind: None,
                });
            }
            for ((head, fname), ext_kind) in extern_heads.iter().zip(extern_kinds.iter()) {
                inputs.push(BorrowDeclInput {
                    name: fname,
                    head,
                    code: None,
                    ext_kind: ext_kind.as_ref(),
                });
            }
            let analysis = analyze_module_borrow(&inputs, &callees.names, world, allowed_mods, false);
            for (wname, ws) in &analysis.workers {
                local_workers_map.insert(wname.clone(), *ws);
                m.defined_borrow_workers.insert((wname.clone(), *ws));
            }
            analysis.worker_bodies
        };

    // `Lean.IR.declMapExt` exports declarations sorted by `Name.quickLt`, not declaration order
    // (`IR/CompilerM.lean:91`), so e.g. `table` precedes `table._closed_0`. Run a fixed-point pass
    // over nullary reference-type declarations so every `SimpleGroundExpr` chain promotes regardless
    // of alphabetical order (`SimpleGroundExpr.lean` + `EmitC.lean:309-316`).
    let mut is_promoted = vec![false; raw_decls.len()];
    loop {
        let mut progress = false;
        for (idx, (head, code, fname)) in raw_decls.iter().enumerate() {
            if is_promoted[idx] || !head.params.is_empty() || !head.ret.is_obj() {
                continue;
            }
            let is_init_target = init_target_names.contains(fname);
            if is_init_target {
                continue;
            }
            if let Some(ground) = try_extract_ground(
                code,
                &callees.names,
                world,
                &m.static_ground,
                &ground_info,
            ) {
                let (sym, gi, defs) = emit_ground_ir(
                    fname,
                    ground,
                    &mut m,
                    &mut ground_aux_idx,
                );
                m.static_ground.insert(fname.clone(), sym.clone());
                ground_info.insert(fname.clone(), gi);
                ground_defs.extend(defs);
                let is_closed = info.closed_terms.contains(fname);
                if !is_closed {
                    ground_exports.push((world.c_name(fname), sym));
                }
                is_promoted[idx] = true;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }

    // Record static local callee edges for every declaration in this module (including declarations
    // promoted to `static_ground`, such as static constructors and 0-capture closures) so module
    // initialization can initialize pure non-closed nullary globals before any init hook or other
    // global that reaches them through a static ground closure or constructor.
    let mut local_deps: FxHashMap<ExeName, Vec<ExeName>> = FxHashMap::default();
    let mut local_decl_set: FxHashSet<ExeName> = FxHashSet::default();
    for (_, _, fname) in &raw_decls {
        local_decl_set.insert(fname.clone());
    }
    for (_, code, fname) in &raw_decls {
        let mut deps = Vec::new();
        collect_block_callees(&code.body, &callees.names, &mut deps);
        for jp in &code.jps {
            collect_block_callees(&jp.body, &callees.names, &mut deps);
        }
        deps.retain(|d| local_decl_set.contains(d));
        local_deps.insert(fname.clone(), deps);
    }

    for (idx, (head, code, fname)) in raw_decls.into_iter().enumerate() {
        if is_promoted[idx] {
            continue;
        }
        if head.params.is_empty() {
            let is_init_target = init_target_names.contains(&fname);
            let is_closed = info.closed_terms.contains(&fname) && !is_init_target;
            if is_closed {
                m.local_closed_terms.insert(fname.clone(), head.ret);
            } else {
                m.defined_globals.insert(fname.clone(), head.ret);
            }
        } else {
            m.defined_fns.insert(fname.clone());
            let ptys: Vec<Ty> = head.params.iter().map(|p| p.ty).collect();
            m.local_sigs.insert(fname.clone(), (ptys, head.ret));
        }
        fdecls.push((head, code, fname));
    }

    // Track `[init]` globals whose declaration itself is extern/empty so they still get an
    // exported global data symbol `@<world.c_name(decl)>`.
    for entry in &info.inits {
        if entry.init_fn.is_some() && !m.defined_globals.contains_key(&entry.decl) {
            let ty = world
                .nullary_ty(&entry.decl)
                .unwrap_or(Ty::Object);
            m.defined_globals.insert(entry.decl.clone(), ty);
        }
    }

    struct ModGlobal {
        sym_bare: String,
        is_local: bool,
        def_single: String,
        ext_decl: String,
    }
    struct ModFn {
        syms_bare: Vec<String>,
        decls: Vec<(String, String)>,
        is_local_linkage: bool,
        def_ir: String,
    }

    let mut mod_globals: Vec<ModGlobal> = Vec::new();
    let mut cold_fns: Vec<ModFn> = Vec::new();
    let mut reg_fns: Vec<ModFn> = Vec::new();
    let mut defined_c_syms: FxHashSet<String> = FxHashSet::default();

    // Emit statically initialized exported pointers for non-closed simple ground declarations
    // (`EmitC.lean:315-316`: `LEAN_EXPORT const lean_object* l_foo = (const lean_object*)&l_foo_value;`).
    for (cname, gsym) in &ground_exports {
        if defined_c_syms.insert(cname.clone()) {
            mod_globals.push(ModGlobal {
                sym_bare: cname.clone(),
                is_local: false,
                def_single: format!("@{cname} = constant ptr {gsym}, align 8\n"),
                ext_decl: format!("@{cname} = external constant ptr\n"),
            });
        }
    }

    // Emit exported global data symbols for all remaining non-closed nullary decls and `[init]` targets.
    let mut sorted_globals: Vec<(&ExeName, &Ty)> = m.defined_globals.iter().collect();
    sorted_globals.sort_by(|a, b| a.0.cmp(b.0));
    for (gname, gty) in sorted_globals {
        let cname = world.c_name(gname);
        let ct = c_abi_ty(gty);
        let align = c_abi_align(gty);
        let init_lit = if ct == "ptr" {
            "null"
        } else if matches!(gty, Ty::Float | Ty::Float32) {
            "0.0"
        } else {
            "0"
        };
        if defined_c_syms.insert(cname.clone()) {
            mod_globals.push(ModGlobal {
                sym_bare: cname.clone(),
                is_local: false,
                def_single: format!("@{cname} = global {ct} {init_lit}, align {align}\n"),
                ext_decl: format!("@{cname} = external global {ct}\n"),
            });
        }
    }

    // Emit once-cells + value slots for local closed terms (`EmitC.lean:481`).
    let mut sorted_closed: Vec<(&ExeName, &Ty)> = m.local_closed_terms.iter().collect();
    sorted_closed.sort_by(|a, b| a.0.cmp(b.0));
    for (cname, cty) in sorted_closed {
        let mang = cname.mangle("");
        let ct = c_abi_ty(cty);
        let align = c_abi_align(cty);
        let init_lit = if ct == "ptr" {
            "null"
        } else if matches!(cty, Ty::Float | Ty::Float32) {
            "0.0"
        } else {
            "0"
        };
        let once_bare = format!("closed.{mod_tag}.{mang}.once");
        let val_bare = format!("closed.{mod_tag}.{mang}.val");
        mod_globals.push(ModGlobal {
            sym_bare: once_bare.clone(),
            is_local: true,
            def_single: format!("@{once_bare} = internal global {{ i32, i32 }} zeroinitializer, align 4\n"),
            ext_decl: format!("@{once_bare} = external dso_local hidden global {{ i32, i32 }}\n"),
        });
        mod_globals.push(ModGlobal {
            sym_bare: val_bare.clone(),
            is_local: true,
            def_single: format!("@{val_bare} = internal global {ct} {init_lit}, align {align}\n"),
            ext_decl: format!("@{val_bare} = external dso_local hidden global {ct}\n"),
        });
    }

    let normal_targets: Vec<CalleeTarget> =
        callees.names.iter().cloned().map(CalleeTarget::Normal).collect();
    let mut local_orig_borrows: FxHashMap<ExeName, u64> = FxHashMap::default();
    let mut local_all_sigs: FxHashMap<ExeName, (Vec<Ty>, Ty)> = m.local_sigs.clone();
    for (head, _, fname) in &fdecls {
        if head.params.len() <= 64 {
            let mut ob = 0u64;
            for (pi, p) in head.params.iter().enumerate() {
                if p.borrow {
                    ob |= 1u64 << pi;
                }
            }
            local_orig_borrows.insert(fname.clone(), ob);
        }
    }
    for (head, fname) in &extern_heads {
        local_all_sigs.insert(
            fname.clone(),
            (head.params.iter().map(|p| p.ty).collect(), head.ret),
        );
        if head.params.len() <= 64 {
            let mut ob = 0u64;
            for (pi, p) in head.params.iter().enumerate() {
                if p.borrow {
                    ob |= 1u64 << pi;
                }
            }
            local_orig_borrows.insert(fname.clone(), ob);
        }
    }

    let emit_ir_fn = |m: &mut ModuleEmitter<'_>,
                      body_out: &mut String,
                      head: &DeclHead,
                      code: &Code,
                      me_target: CalleeTarget,
                      fn_targets: &[CalleeTarget],
                      sym: &str,
                      linkage: &str,
                      ret_c_abi: bool| -> String {
        let nparams = head.params.len();
        let var_is_ptr = compute_var_is_ptr(head, code);
        let mut f = ExeFun {
            m,
            me_target,
            callees: fn_targets,
            code,
            var_is_ptr: var_is_ptr.clone(),
            known_ctor_objs: vec![None; code.nvars as usize],
            nparams,
            ret_ty: head.ret,
            ret_c_abi,
            out: String::from("start:\n"),
            cur_block: String::from("start"),
            tmp: 0,
            label: 0,
            buf: 0,
            wide_tail: false,
        };
        f.emit_block(&code.body);
        for (j, jp) in code.jps.iter().enumerate() {
            f.known_ctor_objs.fill(None);
            f.begin(&format!("jp{j}"));
            f.emit_block(&jp.body);
        }
        let fn_body = f.out;
        let buf = f.buf;
        let wide_tail = f.wide_tail;

        let noinline = if wide_tail { "noinline " } else { "" };
        let mut params: Vec<String> = head
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| format!("{} %a{i}", exe_fn_param_ty(nparams, &p.ty)))
            .collect();
        let mut param_tys: Vec<&str> = head
            .params
            .iter()
            .map(|p| exe_fn_param_ty(nparams, &p.ty))
            .collect();
        if exe_tail_padded(nparams) {
            params.push("i64 %pad".into());
            param_tys.push("i64");
        }
        let cc = exe_fn_cc(nparams);
        let rty_decl = if ret_c_abi {
            c_abi_ret_ty(&head.ret)
        } else {
            exe_fn_ret_ty(nparams, &head.ret)
        };
        let _ = writeln!(
            body_out,
            "define {linkage}{cc}{rty_decl} {sym}({}) {noinline}nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{\nentry:",
            params.join(", ")
        );
        for v in 0..code.nvars {
            let slot_ty = if var_is_ptr[v as usize] { "ptr" } else { "i64" };
            let _ = writeln!(body_out, "  %v{v} = alloca {slot_ty}");
        }
        if buf > 0 {
            let _ = writeln!(body_out, "  %buf = alloca [{buf} x ptr]");
        }
        for (i, p) in code.params.iter().enumerate() {
            let param_ty = exe_fn_param_ty(nparams, &head.params[i].ty);
            let slot_is_p = var_is_ptr[*p as usize];
            match (param_ty == "ptr", slot_is_p) {
                (true, true) => {
                    let _ = writeln!(body_out, "  store ptr %a{i}, ptr %v{p}");
                }
                (false, false) => {
                    let _ = writeln!(body_out, "  store i64 %a{i}, ptr %v{p}");
                }
                (false, true) => {
                    let _ = writeln!(body_out, "  %ap{i} = inttoptr i64 %a{i} to ptr");
                    let _ = writeln!(body_out, "  store ptr %ap{i}, ptr %v{p}");
                }
                (true, false) => {
                    let _ = writeln!(body_out, "  %ai{i} = ptrtoint ptr %a{i} to i64");
                    let _ = writeln!(body_out, "  store i64 %ai{i}, ptr %v{p}");
                }
            }
        }
        let _ = writeln!(body_out, "  br label %start");
        body_out.push_str(&fn_body);
        body_out.push_str("}\n");
        format!(
            "declare dso_local hidden {cc}{rty_decl} {sym}({}) nounwind\n",
            param_tys.join(", ")
        )
    };

    let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
        if let Some(s) = local_all_sigs.get(n) {
            Some(s.clone())
        } else {
            world.decl_sig_in_closure(n, allowed_mods)
        }
    };
    let lookup_ob = |n: &ExeName| -> Option<u64> {
        if let Some(&ob) = local_orig_borrows.get(n) {
            Some(ob)
        } else {
            world.orig_borrow_in_closure(n, allowed_mods)
        }
    };
    let lookup_worker = |n: &ExeName| -> Option<BorrowWorkerSummary> {
        if let Some(&ws) = local_workers_map.get(n) {
            Some(ws)
        } else {
            world.borrow_worker_in_closure(n, allowed_mods)
        }
    };
    let normal_target_workers: Vec<Option<BorrowWorkerSummary>> = normal_targets
        .iter()
        .map(|t| match t {
            CalleeTarget::Normal(n) => lookup_worker(n),
            CalleeTarget::BorrowWorker(_, _) => None,
        })
        .collect();
    let module_has_worker_callee = normal_target_workers.iter().any(Option::is_some);

    // Map `decl_name -> index in reg_fns` so `@[export]` aliases attach to the same CGU as `@t_*`.
    let mut reg_fn_index: FxHashMap<ExeName, usize> = FxHashMap::default();

    for (head, code, fname) in &fdecls {
        let nparams = head.params.len();
        let is_local_closed = nparams == 0 && m.local_closed_terms.contains_key(fname);
        let sym = if is_local_closed {
            format!("@closed.{mod_tag}.{}.init", fname.mangle(""))
        } else if nparams == 0 {
            format!("@initval_{mod_tag}_{}", fname.mangle(""))
        } else {
            fn_sym(fname)
        };
        let linkage = if nparams == 0 { "internal " } else { "dso_local hidden " };

        let mut fn_ir = String::new();
        // Emit the full owned-convention `@t_<mangled>` body (redirecting eligible non-tail /
        // zero-dec calls to verified `@b_*` workers when `ownership::check == Ok(true)`), or the
        // merged `@closed.<tag>.<mangled>.init` / `@initval_<tag>_<mangled>` body for nullary decls.
        let caller_rewritten = if nparams > 0 && module_has_worker_callee {
            rewrite_caller_calls(
                &head.params,
                code,
                &normal_targets,
                Some(&normal_target_workers),
                &lookup_sig,
                &lookup_ob,
                &lookup_worker,
            )
        } else {
            None
        };
        let decl_line = if let Some((rc, rt)) = &caller_rewritten {
            emit_ir_fn(
                &mut m,
                &mut fn_ir,
                head,
                rc,
                CalleeTarget::Normal(fname.clone()),
                rt,
                &sym,
                linkage,
                is_local_closed,
            )
        } else {
            emit_ir_fn(
                &mut m,
                &mut fn_ir,
                head,
                code,
                CalleeTarget::Normal(fname.clone()),
                &normal_targets,
                &sym,
                linkage,
                is_local_closed,
            )
        };
        let sym_bare = sym.trim_start_matches('@').to_owned();
        let mut syms_bare = vec![sym_bare.clone()];
        let mut decls = vec![(sym_bare, decl_line)];

        // Public C-ABI entry `@<world.c_name(fname)>` matching `EmitC.lean:942-964`:
        // - Exact-ABI alias attaches directly to this `ModFn` so alias and aliasee share one CGU.
        // - Non-exact wrapper emits as its own `ModFn` with a `noinline` call to `@t_*`.
        let mut non_exact_wrapper: Option<ModFn> = None;
        if nparams >= 1 {
            let cname = world.c_name(fname);
            if defined_c_syms.insert(cname.clone()) {
                let c_decl = format!("declare dso_local ptr @{cname}(...) nounwind\n");
                if can_alias_public_c(head) {
                    emit_public_c_wrapper(&mut fn_ir, &mut m.shims, fname, &cname, head, false);
                    syms_bare.push(cname.clone());
                    decls.push((cname, c_decl));
                } else {
                    let mut w_ir = String::new();
                    emit_public_c_wrapper(
                        &mut w_ir,
                        &mut m.shims,
                        fname,
                        &cname,
                        head,
                        fn_ir.len() > 1536,
                    );
                    non_exact_wrapper = Some(ModFn {
                        syms_bare: vec![cname.clone()],
                        decls: vec![(cname, c_decl)],
                        is_local_linkage: false,
                        def_ir: w_ir,
                    });
                }
            }
        }

        // Straight-line 0-param closed-term initializers (no Lean IR join points or `case`
        // branches) only construct static values (even if they reference other closed terms via
        // once-cell checks) and go to the cold `-O0` CGU; 0-param initializers with Lean-level
        // control flow (loops or branches inlined into a top-level constant) stay in `-O3` CGUs.
        if is_straight_line_closed_init(nparams, code) {
            cold_fns.push(ModFn {
                syms_bare,
                decls,
                is_local_linkage: true,
                def_ir: fn_ir,
            });
        } else {
            reg_fn_index.insert(fname.clone(), reg_fns.len());
            reg_fns.push(ModFn {
                syms_bare,
                decls,
                is_local_linkage: nparams == 0,
                def_ir: fn_ir,
            });
            if let Some(w) = non_exact_wrapper {
                reg_fns.push(w);
            }
        }

        // Emit the second `dso_local hidden` `@b_<orig>_<eff>_<mangled>` worker body if finalized.
        if let Some((ws, wcode, wtargets)) = worker_bodies.get(fname) {
            let wsym = borrow_worker_sym(fname, *ws);
            let worker_params: Vec<Param> = head
                .params
                .iter()
                .enumerate()
                .map(|(pi, p)| Param {
                    x: p.x,
                    ty: p.ty,
                    borrow: p.borrow || ((ws.add_borrow & (1u64 << pi)) != 0),
                })
                .collect();
            let w_caller = if module_has_worker_callee {
                rewrite_caller_calls(
                    &worker_params,
                    wcode,
                    wtargets,
                    None,
                    &lookup_sig,
                    &lookup_ob,
                    &lookup_worker,
                )
            } else {
                None
            };
            let mut w_ir = String::new();
            let w_decl = if let Some((rc, rt)) = &w_caller {
                emit_ir_fn(
                    &mut m,
                    &mut w_ir,
                    head,
                    rc,
                    CalleeTarget::BorrowWorker(fname.clone(), *ws),
                    rt,
                    &wsym,
                    "dso_local hidden ",
                    false,
                )
            } else {
                emit_ir_fn(
                    &mut m,
                    &mut w_ir,
                    head,
                    wcode,
                    CalleeTarget::BorrowWorker(fname.clone(), *ws),
                    wtargets,
                    &wsym,
                    "dso_local hidden ",
                    false,
                )
            };
            let w_bare = wsym.trim_start_matches('@').to_owned();
            reg_fns.push(ModFn {
                syms_bare: vec![w_bare.clone()],
                decls: vec![(w_bare, w_decl)],
                is_local_linkage: false,
                def_ir: w_ir,
            });
        }
    }

    // Emit any additional `@[export]` symbols (attaching exact-ABI aliases to `@t_*`'s `ModFn`).
    for (decl_name, c_export) in &info.exports {
        if defined_c_syms.contains(c_export) {
            continue;
        }
        if let Some((head, _, _)) = fdecls.iter().find(|(_, _, n)| n == decl_name)
            && !head.params.is_empty()
        {
            defined_c_syms.insert(c_export.clone());
            let c_decl = format!("declare dso_local ptr @{c_export}(...) nounwind\n");
            if can_alias_public_c(head)
                && let Some(&ridx) = reg_fn_index.get(decl_name)
            {
                emit_public_c_wrapper(
                    &mut reg_fns[ridx].def_ir,
                    &mut m.shims,
                    decl_name,
                    c_export,
                    head,
                    false,
                );
                reg_fns[ridx].syms_bare.push(c_export.clone());
                reg_fns[ridx].decls.push((c_export.clone(), c_decl));
            } else {
                let mut w_ir = String::new();
                let large_body = reg_fn_index
                    .get(decl_name)
                    .is_some_and(|&ridx| reg_fns[ridx].def_ir.len() > 1536);
                emit_public_c_wrapper(
                    &mut w_ir,
                    &mut m.shims,
                    decl_name,
                    c_export,
                    head,
                    large_body,
                );
                reg_fns.push(ModFn {
                    syms_bare: vec![c_export.clone()],
                    decls: vec![(c_export.clone(), c_decl)],
                    is_local_linkage: false,
                    def_ir: w_ir,
                });
            }
        }
    }

    // Emit strictly module-local `@c_<tag>_<mangle>` adapters for non-boxed or extern closure targets.
    let empty_code = Code {
        params: Vec::new(),
        nvars: 0,
        jps: Vec::new(),
        body: Block {
            instrs: Vec::new(),
            term: Box::new(Term::Unreachable),
        },
    };
    for (callee, arity, is_lean_tail) in m.private_ccc_wrappers.clone() {
        let csym = private_ccc_sym(&mod_tag, &callee);
        let c_bare = csym.trim_start_matches('@').to_owned();
        let mut w_ir = String::new();
        let c_decl = if arity <= 16 {
            let ps = vec!["ptr"; arity].join(", ");
            format!("declare dso_local hidden ptr {csym}({ps}) nounwind\n")
        } else {
            format!("declare dso_local hidden ptr {csym}(ptr) nounwind\n")
        };
        if is_lean_tail {
            let sym = fn_sym(&callee);
            let (ptys, callee_ret) = m.fn_sig(&callee, arity);
            let shimmed = exe_tail_shimmed(arity);
            if arity <= 16 {
                let cparams: String = (0..arity)
                    .map(|i| format!("ptr %a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(w_ir, "define internal ptr {csym}({cparams}) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
            } else {
                let _ = writeln!(w_ir, "define internal ptr {csym}(ptr %args) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
                for i in 0..arity {
                    let _ = writeln!(w_ir, "  %p{i} = getelementptr ptr, ptr %args, i64 {i}");
                    let _ = writeln!(w_ir, "  %a{i} = load ptr, ptr %p{i}, align 8");
                }
            }
            let mut tail_args: Vec<String> = Vec::with_capacity(arity + 1);
            for (i, pty) in ptys.iter().enumerate() {
                let target_ty = exe_fn_param_ty(arity, pty);
                if target_ty == "ptr" {
                    tail_args.push(format!("ptr %a{i}"));
                } else {
                    let _ = writeln!(w_ir, "  %ai{i} = ptrtoint ptr %a{i} to i64");
                    tail_args.push(format!("i64 %ai{i}"));
                }
            }
            if exe_tail_padded(arity) {
                tail_args.push("i64 0".into());
            }
            let rty = exe_fn_ret_ty(arity, &callee_ret);
            if shimmed {
                m.shims.insert(tail_args.len());
                let _ = writeln!(
                    w_ir,
                    "  %r = call i64 @leap.exe.tshim.{}(ptr {sym}, {})",
                    tail_args.len(),
                    tail_args.join(", ")
                );
                w_ir.push_str("  %rp = inttoptr i64 %r to ptr\n  ret ptr %rp\n}\n");
            } else {
                let cc = exe_fn_cc(arity);
                let tail_kw = if cc.is_empty() && rty == "ptr" { "tail " } else { "" };
                let _ = writeln!(
                    w_ir,
                    "  %r = {tail_kw}call {cc}{rty} {sym}({})",
                    tail_args.join(", ")
                );
                match rty {
                    "ptr" => w_ir.push_str("  ret ptr %r\n}\n"),
                    "i8" | "i16" | "i32" => {
                        let _ = writeln!(w_ir, "  %rw = zext {rty} %r to i64\n  %rp = inttoptr i64 %rw to ptr\n  ret ptr %rp\n}}");
                    }
                    "float" => w_ir.push_str(
                        "  %rb = bitcast float %r to i32\n  %rw = zext i32 %rb to i64\n  %rp = inttoptr i64 %rw to ptr\n  ret ptr %rp\n}\n",
                    ),
                    "double" => w_ir.push_str("  %rw = bitcast double %r to i64\n  %rp = inttoptr i64 %rw to ptr\n  ret ptr %rp\n}\n"),
                    _ => w_ir.push_str("  %rp = inttoptr i64 %r to ptr\n  ret ptr %rp\n}\n"),
                }
            }
            reg_fns.push(ModFn {
                syms_bare: vec![c_bare.clone()],
                decls: vec![(c_bare, c_decl)],
                is_local_linkage: true,
                def_ir: w_ir,
            });
        } else if let Some(sig) = world.c_extern(&callee) {
            let mut f = ExeFun {
                m: &mut m,
                me_target: CalleeTarget::Normal(callee.clone()),
                callees: &[],
                code: &empty_code,
                var_is_ptr: Vec::new(),
                known_ctor_objs: Vec::new(),
                nparams: arity,
                ret_ty: Ty::Object,
                ret_c_abi: false,
                out: String::new(),
                cur_block: String::from("entry"),
                tmp: 0,
                label: 0,
                buf: 0,
                wide_tail: false,
            };
            let mut vs = Vec::with_capacity(arity);
            if arity <= 16 {
                let cparams: String = (0..arity)
                    .map(|i| format!("ptr %a{i}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(w_ir, "define internal ptr {csym}({cparams}) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{\nentry:");
                for i in 0..arity {
                    vs.push((format!("%a{i}"), true));
                }
            } else {
                let _ = writeln!(w_ir, "define internal ptr {csym}(ptr %args) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{\nentry:");
                for i in 0..arity {
                    let _ = writeln!(w_ir, "  %p{i} = getelementptr ptr, ptr %args, i64 {i}");
                    let _ = writeln!(w_ir, "  %a{i} = load ptr, ptr %p{i}, align 8");
                    vs.push((format!("%a{i}"), true));
                }
            }
            let (r, r_is_p) = f.call_c_extern(&callee, &sig, &vs, false);
            let rp = f.coerce(&r, r_is_p, true);
            f.line(&format!("ret ptr {rp}"));
            if f.buf > 0 {
                let _ = writeln!(w_ir, "  %buf = alloca [{} x ptr]", f.buf);
            }
            w_ir.push_str(&f.out);
            w_ir.push_str("}\n");
            reg_fns.push(ModFn {
                syms_bare: vec![c_bare.clone()],
                decls: vec![(c_bare, c_decl)],
                is_local_linkage: true,
                def_ir: w_ir,
            });
        }
    }

    let init_target_set: FxHashSet<ExeName> = info
        .inits
        .iter()
        .filter(|e| e.init_fn.is_some())
        .map(|e| e.decl.clone())
        .collect();

    // Emit exact `EmitC.lean:987-1095` module initializer(s) into a single cold `ModFn` so phase
    // guards (`@_G_*`) stay `internal`.
    let mut init_ir = String::new();
    let mut init_syms_bare: Vec<String> = Vec::new();
    let mut init_decls: Vec<(String, String)> = Vec::new();
    let mut declared_imp_inits: BTreeSet<String> = BTreeSet::new();
    let is_lean_mod = info.module_name.is_in_namespace("Lean");
    let emit_init_ok_return = |out: &mut String| {
        let _ = writeln!(out, "ret_ok:");
        let _ = writeln!(
            out,
            "  %okp = call noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32 16)"
        );
        let hdr = 1u64 | (16u64 << 32) | (1u64 << 48); // rc=1, cs_sz=16, other=1, tag=0
        let _ = writeln!(out, "  store i64 {hdr}, ptr %okp, align 8");
        let _ = writeln!(out, "  %ok0 = getelementptr i8, ptr %okp, i64 {}", layout::ctor_word(0));
        let _ = writeln!(out, "  store ptr {}, ptr %ok0, align 8", box_const(0));
        let _ = writeln!(out, "  ret ptr %okp\n}}");
    };

    let mut emit_phase_init = |phase: InitPhase, body_out: &mut String| {
        let init_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), phase);
        let bare = init_sym.trim_start_matches('@').to_owned();
        init_syms_bare.push(bare.clone());
        init_decls.push((bare, format!("declare dso_local ptr {init_sym}(i8 zeroext) nounwind\n")));
        let phase_tag = match phase {
            InitPhase::All => "all",
            InitPhase::Runtime => "rt",
            InitPhase::Comptime => "ct",
        };
        let guard_sym = format!("@_G_{phase_tag}_{}", info.module_name.mangle(""));
        let _ = writeln!(body_out, "{guard_sym} = internal global i8 0, align 1");
        let _ = writeln!(body_out, "define dso_local ptr {init_sym}(i8 zeroext %builtin) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(body_out, "entry:");
        let _ = writeln!(body_out, "  %done = load i8, ptr {guard_sym}");
        let _ = writeln!(body_out, "  %is_done = icmp ne i8 %done, 0");
        let _ = writeln!(body_out, "  br i1 %is_done, label %ret_ok, label %run");
        let _ = writeln!(body_out, "run:");
        let _ = writeln!(body_out, "  store i8 1, ptr {guard_sym}");

        // Runtime / Lean initialization (`EmitC.lean:1027-1035`).
        if phase != InitPhase::Comptime {
            if info.uses_lean_pkg && !is_lean_mod {
                let _ = writeln!(body_out, "  call void @lean_initialize()");
            } else {
                let _ = writeln!(body_out, "  call void @lean_initialize_runtime_module()");
            }
        }

        let mut step = 0usize;
        for imp in &info.imports {
            if phase != InitPhase::All && imp.is_meta != (phase == InitPhase::Comptime) {
                continue;
            }
            let imp_is_mod = world.module_is_module(&imp.module);
            let imp_phase = if !imp_is_mod || phase == InitPhase::All {
                InitPhase::All
            } else if imp.is_meta {
                InitPhase::Runtime
            } else {
                phase
            };
            let imp_fn = init_fn_sym(&imp.module, imp.pkg.as_deref(), imp_phase);
            declared_imp_inits.insert(imp_fn.clone());
            let ok_lbl = format!("imp_ok_{step}");
            let err_lbl = format!("imp_err_{step}");
            let _ = writeln!(body_out, "  %ir{step} = call ptr {imp_fn}(i8 zeroext %builtin)");
            let _ = writeln!(
                body_out,
                "  %itp{step} = getelementptr i8, ptr %ir{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %it{step} = load i8, ptr %itp{step}");
            let _ = writeln!(body_out, "  %iok{step} = icmp eq i8 %it{step}, 0");
            let _ = writeln!(body_out, "  br i1 %iok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret ptr %ir{step}");
            let _ = writeln!(body_out, "{ok_lbl}:\n  call void @lean_dec(ptr %ir{step})");
            step += 1;
        }

        let is_builtin = phase != InitPhase::Comptime;
        let emit_io_init_call = |target_fn: &ExeName, m: &mut ModuleEmitter<'_>| -> String {
            if let Some(sig) = m.world.c_extern(target_fn) {
                let c_sym = match &sig.kind {
                    ExternEntryKind::Standard(s) => s.clone(),
                    _ => m.world.c_name(target_fn),
                };
                m.declare_c(&c_sym, &format!("declare ptr @{c_sym}() nounwind"));
                format!("call ptr @{c_sym}()")
            } else if m.world.is_stock_core_decl(target_fn) {
                let c_sym = m.world.c_name(target_fn);
                m.declare_c(&c_sym, &format!("declare ptr @{c_sym}() nounwind"));
                format!("call ptr @{c_sym}()")
            } else {
                if !m.defined_fns.contains(target_fn) {
                    m.extern_fn_decls.insert((target_fn.clone(), 1));
                }
                format!("call ptr {}(ptr {})", fn_sym(target_fn), box_const(0))
            }
        };

        // Emit `[builtin_init]` / `[init]` hooks in exact source order (`info.inits`, merged from
        // `preserveOrder := true` `builtinInitAttr`/`regularInitAttr` via `declRangeExt`). Before
        // running each hook (and for any remaining pure non-closed nullary global), DFS-initialize
        // any pure non-closed nullary globals reachable from it so alphabetically-sorted
        // `declMapExt` entries (e.g. `___boxed__const__1`) are always initialized before use.
        let mut visited_pure: FxHashSet<ExeName> = FxHashSet::default();
        let mut emitted_pure: FxHashSet<ExeName> = FxHashSet::default();
        #[allow(clippy::too_many_arguments)]
        fn visit_pure_globals(
            name: &ExeName,
            phase: InitPhase,
            info: &ExeModuleInfo<'_>,
            world: &ExeWorld,
            m: &ModuleEmitter<'_>,
            mod_tag: &str,
            init_target_set: &FxHashSet<ExeName>,
            local_deps: &FxHashMap<ExeName, Vec<ExeName>>,
            visited: &mut FxHashSet<ExeName>,
            emitted: &mut FxHashSet<ExeName>,
            step: &mut usize,
            body_out: &mut String,
        ) {
            if !visited.insert(name.clone()) {
                return;
            }
            if let Some(deps) = local_deps.get(name) {
                for dep in deps {
                    visit_pure_globals(
                        dep,
                        phase,
                        info,
                        world,
                        m,
                        mod_tag,
                        init_target_set,
                        local_deps,
                        visited,
                        emitted,
                        step,
                        body_out,
                    );
                }
            }
            if phase != InitPhase::All && (phase == InitPhase::Comptime) != info.meta_decls.contains(name) {
                return;
            }
            if init_target_set.contains(name)
                || m.local_closed_terms.contains_key(name)
                || m.static_ground.contains_key(name)
            {
                return;
            }
            let Some(&ret_ty) = m.defined_globals.get(name) else {
                return;
            };
            if !emitted.insert(name.clone()) {
                return;
            }
            let val_fn = format!("@initval_{mod_tag}_{}", name.mangle(""));
            let g = public_c_sym(world, name);
            let s = *step;
            let init_rty = ll_val_ty(&ret_ty);
            let _ = writeln!(body_out, "  %zv{s} = call {init_rty} {val_fn}()");
            if ret_ty.is_obj() {
                let _ = writeln!(body_out, "  call void @lean_mark_persistent(ptr %zv{s})");
            }
            emit_store_c_abi(body_out, s, &format!("%zv{s}"), &ret_ty, &g);
            *step += 1;
        }

        let mut emitted_inits: FxHashSet<&ExeName> = FxHashSet::default();
        for entry in &info.inits {
            if entry.is_builtin && !is_builtin {
                continue;
            }
            if phase != InitPhase::All
                && (phase == InitPhase::Comptime) != info.meta_decls.contains(&entry.decl)
            {
                continue;
            }
            if !emitted_inits.insert(&entry.decl) {
                continue;
            }
            let target_fn = entry.init_fn.as_ref().unwrap_or(&entry.decl);
            visit_pure_globals(
                target_fn,
                phase,
                info,
                world,
                &m,
                &mod_tag,
                &init_target_set,
                &local_deps,
                &mut visited_pure,
                &mut emitted_pure,
                &mut step,
                body_out,
            );
            let call_expr = emit_io_init_call(target_fn, &mut m);
            let ok_lbl = format!("init_ok_{step}");
            let err_lbl = format!("init_err_{step}");
            let _ = writeln!(body_out, "  %xr{step} = {call_expr}");
            let _ = writeln!(
                body_out,
                "  %xtp{step} = getelementptr i8, ptr %xr{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(body_out, "  %xt{step} = load i8, ptr %xtp{step}");
            let _ = writeln!(body_out, "  %xok{step} = icmp eq i8 %xt{step}, 0");
            let _ = writeln!(body_out, "  br i1 %xok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(body_out, "{err_lbl}:\n  ret ptr %xr{step}");
            let _ = writeln!(body_out, "{ok_lbl}:");
            if entry.init_fn.is_some() {
                let gty = m.defined_globals.get(&entry.decl).copied().unwrap_or(Ty::Object);
                let g = public_c_sym(world, &entry.decl);
                let _ = writeln!(
                    body_out,
                    "  %xfp{step} = getelementptr i8, ptr %xr{step}, i64 {}",
                    layout::ctor_word(0)
                );
                let _ = writeln!(body_out, "  %xv{step} = load ptr, ptr %xfp{step}, align 8");
                if is_ptr_ty(&gty) {
                    if gty.is_obj() {
                        let _ = writeln!(body_out, "  call void @lean_mark_persistent(ptr %xv{step})");
                    }
                    emit_store_c_abi(body_out, step, &format!("%xv{step}"), &gty, &g);
                } else {
                    let uv = emit_unbox_init_value(body_out, step, &format!("%xv{step}"), &gty);
                    emit_store_c_abi(body_out, step, &uv, &gty, &g);
                }
            }
            let _ = writeln!(body_out, "  call void @lean_dec(ptr %xr{step})");
            step += 1;
        }

        // Initialize any remaining pure non-closed nullary globals in topological dependency order.
        for (dname, is_nullary, _) in &ordered_decls {
            if *is_nullary {
                visit_pure_globals(
                    dname,
                    phase,
                    info,
                    world,
                    &m,
                    &mod_tag,
                    &init_target_set,
                    &local_deps,
                    &mut visited_pure,
                    &mut emitted_pure,
                    &mut step,
                    body_out,
                );
            }
        }

        let _ = writeln!(body_out, "  br label %ret_ok");
        emit_init_ok_return(body_out);
    };

    if info.is_module && runtime_only {
        emit_phase_init(InitPhase::Runtime, &mut init_ir);
    } else if info.is_module {
        emit_phase_init(InitPhase::Runtime, &mut init_ir);
        emit_phase_init(InitPhase::Comptime, &mut init_ir);
        let all_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::All);
        let all_bare = all_sym.trim_start_matches('@').to_owned();
        init_syms_bare.push(all_bare.clone());
        init_decls.push((all_bare, format!("declare dso_local ptr {all_sym}(i8 zeroext) nounwind\n")));
        let rt_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::Runtime);
        let ct_sym = init_fn_sym(&info.module_name, info.pkg.as_deref(), InitPhase::Comptime);
        let guard_sym = format!("@_G_all_{}", info.module_name.mangle(""));
        let _ = writeln!(init_ir, "{guard_sym} = internal global i8 0, align 1");
        let _ = writeln!(init_ir, "define dso_local ptr {all_sym}(i8 zeroext %builtin) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(init_ir, "entry:");
        let _ = writeln!(init_ir, "  %done = load i8, ptr {guard_sym}");
        let _ = writeln!(init_ir, "  %is_done = icmp ne i8 %done, 0");
        let _ = writeln!(init_ir, "  br i1 %is_done, label %ret_ok, label %run");
        let _ = writeln!(init_ir, "run:");
        let _ = writeln!(init_ir, "  store i8 1, ptr {guard_sym}");
        let mut step = 0usize;
        for imp in &info.imports {
            let imp_fn = init_fn_sym(&imp.module, imp.pkg.as_deref(), InitPhase::All);
            declared_imp_inits.insert(imp_fn.clone());
            let ok_lbl = format!("limp_ok_{step}");
            let err_lbl = format!("limp_err_{step}");
            let _ = writeln!(init_ir, "  %lir{step} = call ptr {imp_fn}(i8 zeroext %builtin)");
            let _ = writeln!(
                init_ir,
                "  %litp{step} = getelementptr i8, ptr %lir{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(init_ir, "  %lit{step} = load i8, ptr %litp{step}");
            let _ = writeln!(init_ir, "  %liok{step} = icmp eq i8 %lit{step}, 0");
            let _ = writeln!(init_ir, "  br i1 %liok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(init_ir, "{err_lbl}:\n  ret ptr %lir{step}");
            let _ = writeln!(init_ir, "{ok_lbl}:\n  call void @lean_dec(ptr %lir{step})");
            step += 1;
        }
        for phase_fn in [&rt_sym, &ct_sym] {
            let ok_lbl = format!("lph_ok_{step}");
            let err_lbl = format!("lph_err_{step}");
            let _ = writeln!(init_ir, "  %lpr{step} = call ptr {phase_fn}(i8 zeroext %builtin)");
            let _ = writeln!(
                init_ir,
                "  %lptp{step} = getelementptr i8, ptr %lpr{step}, i64 {}",
                layout::TAG
            );
            let _ = writeln!(init_ir, "  %lpt{step} = load i8, ptr %lptp{step}");
            let _ = writeln!(init_ir, "  %lpok{step} = icmp eq i8 %lpt{step}, 0");
            let _ = writeln!(init_ir, "  br i1 %lpok{step}, label %{ok_lbl}, label %{err_lbl}");
            let _ = writeln!(init_ir, "{err_lbl}:\n  ret ptr %lpr{step}");
            let _ = writeln!(init_ir, "{ok_lbl}:\n  call void @lean_dec(ptr %lpr{step})");
            step += 1;
        }
        let _ = writeln!(init_ir, "  br label %ret_ok");
        emit_init_ok_return(&mut init_ir);
    } else {
        emit_phase_init(InitPhase::All, &mut init_ir);
    }
    cold_fns.push(ModFn {
        syms_bare: init_syms_bare,
        decls: init_decls,
        is_local_linkage: false,
        def_ir: init_ir,
    });

    // Emit C `run_main` and `int main(int argc, char **argv)` matching stock `EmitC.lean:1098-1155`.
    if let Some((arity, ret_u32)) = info.main_info {
        let mut main_ir = String::new();
        let root_init_phase = if info.is_module {
            InitPhase::Runtime
        } else {
            InitPhase::All
        };
        let root_init = init_fn_sym(&info.module_name, info.pkg.as_deref(), root_init_phase);
        let main_name = ExeName::from_strs(&["main"]);
        let main_c = public_c_sym(world, &main_name);
        if !m.defined_fns.contains(&main_name) {
            m.extern_public_c_decls.insert(main_c.clone());
        }
        // `run_main(int argc, char **argv)`
        let _ = writeln!(main_ir, "define internal ptr @run_main(i32 %argc, ptr %argv) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(main_ir, "entry:");
        if arity == 2 {
            let _ = writeln!(main_ir, "  br label %loop");
            let _ = writeln!(main_ir, "loop:");
            let _ = writeln!(main_ir, "  %i = phi i32 [ %argc, %entry ], [ %i1, %step ]");
            let _ = writeln!(
                main_ir,
                "  %acc = phi ptr [ {}, %entry ], [ %np, %step ]",
                box_const(0)
            );
            let _ = writeln!(main_ir, "  %more = icmp sgt i32 %i, 1");
            let _ = writeln!(main_ir, "  br i1 %more, label %step, label %call_main");
            let _ = writeln!(main_ir, "step:");
            let _ = writeln!(main_ir, "  %i1 = sub i32 %i, 1");
            let _ = writeln!(main_ir, "  %i64 = sext i32 %i1 to i64");
            let _ = writeln!(main_ir, "  %argp = getelementptr ptr, ptr %argv, i64 %i64");
            let _ = writeln!(main_ir, "  %cstr = load ptr, ptr %argp");
            let _ = writeln!(main_ir, "  %str = call ptr @lean_mk_string(ptr %cstr)");
            let _ = writeln!(
                main_ir,
                "  %np = call noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32 24)"
            );
            let cons_hdr = 1u64 | (24u64 << 32) | (2u64 << 48) | (1u64 << 56);
            let _ = writeln!(main_ir, "  store i64 {cons_hdr}, ptr %np, align 8");
            let _ = writeln!(main_ir, "  %f0 = getelementptr i8, ptr %np, i64 {}", layout::ctor_word(0));
            let _ = writeln!(main_ir, "  store ptr %str, ptr %f0, align 8");
            let _ = writeln!(main_ir, "  %f1 = getelementptr i8, ptr %np, i64 {}", layout::ctor_word(1));
            let _ = writeln!(main_ir, "  store ptr %acc, ptr %f1, align 8");
            let _ = writeln!(main_ir, "  br label %loop");
            let _ = writeln!(main_ir, "call_main:");
            let _ = writeln!(main_ir, "  %res = call ptr {main_c}(ptr %acc)");
            let _ = writeln!(main_ir, "  ret ptr %res\n}}");
        } else {
            let _ = writeln!(main_ir, "  %res = call ptr {main_c}()");
            let _ = writeln!(main_ir, "  ret ptr %res\n}}");
        }

        // `int main(int argc, char **argv)`
        let _ = writeln!(main_ir, "define dso_local i32 @main(i32 %argc, ptr %argv) nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{");
        let _ = writeln!(main_ir, "entry:");
        let _ = writeln!(main_ir, "  %argv1 = call ptr @lean_setup_args(i32 %argc, ptr %argv)");
        let _ = writeln!(main_ir, "  %res0 = call ptr {root_init}(i8 zeroext 1)");
        let _ = writeln!(main_ir, "  call void @lean_io_mark_end_initialization()");
        let _ = writeln!(main_ir, "  %tp0 = getelementptr i8, ptr %res0, i64 {}", layout::TAG);
        let _ = writeln!(main_ir, "  %t0 = load i8, ptr %tp0");
        let _ = writeln!(main_ir, "  %ok0 = icmp eq i8 %t0, 0");
        let _ = writeln!(main_ir, "  br i1 %ok0, label %run, label %after");
        let _ = writeln!(main_ir, "run:");
        let _ = writeln!(main_ir, "  call void @lean_dec(ptr %res0)");
        let _ = writeln!(main_ir, "  call void @lean_init_task_manager()");
        let _ = writeln!(main_ir, "  %res1 = call ptr @lean_run_main(ptr @run_main, i32 %argc, ptr %argv1)");
        let _ = writeln!(main_ir, "  br label %after");
        let _ = writeln!(main_ir, "after:");
        let _ = writeln!(main_ir, "  %res = phi ptr [ %res0, %entry ], [ %res1, %run ]");
        let _ = writeln!(main_ir, "  call void @lean_finalize_task_manager()");
        let _ = writeln!(main_ir, "  %tpf = getelementptr i8, ptr %res, i64 {}", layout::TAG);
        let _ = writeln!(main_ir, "  %tf = load i8, ptr %tpf");
        let _ = writeln!(main_ir, "  %okf = icmp eq i8 %tf, 0");
        let _ = writeln!(main_ir, "  br i1 %okf, label %exit_ok, label %exit_err");
        let _ = writeln!(main_ir, "exit_ok:");
        if ret_u32 {
            let _ = writeln!(main_ir, "  %vp = getelementptr i8, ptr %res, i64 {}", layout::ctor_word(0));
            let _ = writeln!(main_ir, "  %valp = load ptr, ptr %vp, align 8");
            let _ = writeln!(main_ir, "  %val = ptrtoint ptr %valp to i64");
            let _ = writeln!(main_ir, "  %unb = lshr i64 %val, 1");
            let _ = writeln!(main_ir, "  %code = trunc i64 %unb to i32");
            let _ = writeln!(main_ir, "  call void @lean_dec(ptr %res)");
            let _ = writeln!(main_ir, "  ret i32 %code");
        } else {
            let _ = writeln!(main_ir, "  call void @lean_dec(ptr %res)");
            let _ = writeln!(main_ir, "  ret i32 0");
        }
        let _ = writeln!(main_ir, "exit_err:");
        let _ = writeln!(main_ir, "  call void @lean_io_result_show_error(ptr %res)");
        let _ = writeln!(main_ir, "  call void @lean_dec(ptr %res)");
        let _ = writeln!(main_ir, "  ret i32 1\n}}");
        reg_fns.push(ModFn {
            syms_bare: vec!["main".to_owned(), "run_main".to_owned()],
            decls: Vec::new(),
            is_local_linkage: false,
            def_ir: main_ir,
        });
    }

    // Collect shared external declarations (prelude + imports + externs).
    let mut shared_decls = String::with_capacity(8192);
    shared_decls.push_str(&exe_prelude());
    for imp_fn in &declared_imp_inits {
        let _ = writeln!(shared_decls, "declare ptr {imp_fn}(i8 zeroext) nounwind");
    }
    for (name, arity) in &m.extern_fn_decls {
        let (ptys, ret) = m.fn_sig(name, *arity);
        let mut ps: Vec<&str> = ptys.iter().map(|t| exe_fn_param_ty(*arity, t)).collect();
        if exe_tail_padded(*arity) {
            ps.push("i64");
        }
        let cc = exe_fn_cc(*arity);
        let rty = exe_fn_ret_ty(*arity, &ret);
        let _ = writeln!(
            shared_decls,
            "declare dso_local hidden {cc}{rty} {}({}) nounwind",
            fn_sym(name),
            ps.join(", ")
        );
    }
    for (name, ws, arity) in &m.extern_borrow_decls {
        let (ptys, ret) = m.fn_sig(name, *arity);
        let mut ps: Vec<&str> = ptys.iter().map(|t| exe_fn_param_ty(*arity, t)).collect();
        if exe_tail_padded(*arity) {
            ps.push("i64");
        }
        let cc = exe_fn_cc(*arity);
        let rty = exe_fn_ret_ty(*arity, &ret);
        let _ = writeln!(
            shared_decls,
            "declare dso_local hidden {cc}{rty} {}({}) nounwind",
            borrow_worker_sym(name, *ws),
            ps.join(", ")
        );
    }
    for sym in &m.extern_public_c_decls {
        let bare = sym.strip_prefix('@').unwrap_or(sym);
        if defined_c_syms.contains(bare) || m.extern_c_decls.contains_key(bare) {
            continue;
        }
        let _ = writeln!(shared_decls, "declare ptr {sym}(...) nounwind");
    }
    for (sym, ct) in &m.extern_global_decls {
        let bare = sym.strip_prefix('@').unwrap_or(sym);
        if defined_c_syms.contains(bare) {
            continue;
        }
        let _ = writeln!(shared_decls, "{sym} = external global {ct}");
    }
    let mut sorted_c_decls: Vec<(&String, &String)> = m.extern_c_decls.iter().collect();
    sorted_c_decls.sort_by(|a, b| a.0.cmp(b.0));
    let prelude_syms: FxHashSet<&str> = [
        "mi_malloc_small",
        "mi_malloc",
        "mi_free",
        "lean_alloc_small_object_core",
        "lean_alloc_object",
        "lean_free_object",
        "lean_inc_heartbeat",
        "lean_inc_ref_huge_n",
        "lean_dec_ref_cold",
        "lean_mark_persistent",
        "lean_cstr_to_nat",
        "lean_mk_string",
        "lean_internal_panic",
        "lean_internal_panic_unreachable",
        "lean_internal_panic_out_of_memory",
        "lean_setup_args",
        "lean_initialize",
        "lean_initialize_runtime_module",
        "lean_io_mark_end_initialization",
        "lean_init_task_manager",
        "lean_run_main",
        "lean_finalize_task_manager",
        "lean_io_result_show_error",
        "lean_obj_once_cold",
        "lean_uint8_once_cold",
        "lean_uint16_once_cold",
        "lean_uint32_once_cold",
        "lean_uint64_once_cold",
        "lean_usize_once_cold",
        "lean_float32_once_cold",
        "lean_float_once_cold",
        "lean_apply_n",
        "llvm.memset.p0.i64",
        "llvm.fabs.f64",
        "llvm.sqrt.f64",
        "llvm.umul.with.overflow.i64",
    ]
    .into_iter()
    .collect();
    for (c_sym, decl) in sorted_c_decls {
        if defined_c_syms.contains(c_sym) || prelude_syms.contains(c_sym.as_str()) {
            continue;
        }
        shared_decls.push_str(decl);
        shared_decls.push('\n');
    }

    // Static persistent `lean_string_object` literals in `.rodata`
    // (`EmitC.lean:325`: m_rc = 0, m_cs_sz = 0, m_other = 0, m_tag = 249).
    for (id, s) in m.str_lits.iter().enumerate() {
        let bytes = s.as_bytes();
        let sz_with_nul = bytes.len() + 1;
        let char_len = s.chars().count();
        let mut with_nul = Vec::with_capacity(sz_with_nul);
        with_nul.extend_from_slice(bytes);
        with_nul.push(0);
        let sym_bare = format!("str.{mod_tag}.{id}");
        mod_globals.push(ModGlobal {
            sym_bare: sym_bare.clone(),
            is_local: true,
            def_single: format!(
                "@{sym_bare} = private unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, i64, [{sz_with_nul} x i8] }} {{ i32 0, i16 0, i8 0, i8 249, i64 {sz_with_nul}, i64 {sz_with_nul}, i64 {char_len}, [{sz_with_nul} x i8] c\"{}\" }}, align 8\n",
                bytes_lit(&with_nul)
            ),
            ext_decl: format!("@{sym_bare} = external dso_local hidden constant i8\n"),
        });
    }
    // Local static simple ground declarations (`SimpleGroundExpr.lean` / `EmitC.lean:309`).
    for (sym, def) in ground_defs {
        let sym_bare = sym.trim_start_matches('@').to_owned();
        mod_globals.push(ModGlobal {
            sym_bare: sym_bare.clone(),
            is_local: true,
            def_single: format!("{def}\n"),
            ext_decl: format!("@{sym_bare} = external dso_local hidden constant i8\n"),
        });
    }
    // Static big-Nat once cells + cold init thunks (`@nat.str.*` stays private next to `@nat.init.*`).
    for (id, dec) in m.nat_lits.iter().enumerate() {
        let mut with_nul = dec.as_bytes().to_vec();
        with_nul.push(0);
        let once_bare = format!("nat.once.{mod_tag}.{id}");
        let val_bare = format!("nat.val.{mod_tag}.{id}");
        let init_bare = format!("nat.init.{mod_tag}.{id}");
        mod_globals.push(ModGlobal {
            sym_bare: once_bare.clone(),
            is_local: true,
            def_single: format!("@{once_bare} = private global {{ i32, i32 }} zeroinitializer, align 4\n"),
            ext_decl: format!("@{once_bare} = external dso_local hidden global {{ i32, i32 }}\n"),
        });
        mod_globals.push(ModGlobal {
            sym_bare: val_bare.clone(),
            is_local: true,
            def_single: format!("@{val_bare} = private global ptr null, align 8\n"),
            ext_decl: format!("@{val_bare} = external dso_local hidden global ptr\n"),
        });
        let init_def = format!(
            "@nat.str.{mod_tag}.{id} = private unnamed_addr constant [{} x i8] c\"{}\"\ndefine internal ptr @{init_bare}() nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\" {{\n  %r = call ptr @lean_cstr_to_nat(ptr @nat.str.{mod_tag}.{id})\n  ret ptr %r\n}}\n",
            with_nul.len(),
            bytes_lit(&with_nul)
        );
        cold_fns.push(ModFn {
            syms_bare: vec![init_bare.clone()],
            decls: vec![(
                init_bare.clone(),
                format!("declare dso_local hidden ptr @{init_bare}() nounwind\n"),
            )],
            is_local_linkage: true,
            def_ir: init_def,
        });
    }
    // Static persistent 0-capture `lean_closure_object`s (`m_rc = 0, m_cs_sz = 24, m_tag = 245, fixed = 0`).
    for (id, (_, arity, csym)) in m.static_paps.iter().enumerate() {
        let sym_bare = format!("pap.{mod_tag}.{id}");
        mod_globals.push(ModGlobal {
            sym_bare: sym_bare.clone(),
            is_local: true,
            def_single: format!(
                "@{sym_bare} = private unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32 }} {{ i32 0, i16 24, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 0, i32 0 }}, align 8\n"
            ),
            ext_decl: format!("@{sym_bare} = external dso_local hidden constant i8\n"),
        });
    }

    // Compute a canonical, split-independent blake3 hash over all emitted IR pieces + shims.
    let mut lh = blake3::Hasher::new();
    lh.update(b"direct-llvm-ll-v2\0");
    lh.update(hash_prefix);
    lh.update(&[u8::from(debug_info)]);
    lh.update(&(shared_decls.len() as u64).to_le_bytes())
        .update(shared_decls.as_bytes());
    lh.update(&(mod_globals.len() as u64).to_le_bytes());
    for g in &mod_globals {
        lh.update(&(g.def_single.len() as u64).to_le_bytes())
            .update(g.def_single.as_bytes());
    }
    lh.update(&(cold_fns.len() as u64).to_le_bytes());
    for f in &cold_fns {
        lh.update(&(f.def_ir.len() as u64).to_le_bytes())
            .update(f.def_ir.as_bytes());
    }
    lh.update(&(reg_fns.len() as u64).to_le_bytes());
    for f in &reg_fns {
        lh.update(&(f.def_ir.len() as u64).to_le_bytes())
            .update(f.def_ir.as_bytes());
    }
    lh.update(&(m.shims.len() as u64).to_le_bytes());
    for &w in &m.shims {
        lh.update(&(w as u64).to_le_bytes());
    }
    lh.update(&(m.inline_c_shims.len() as u64).to_le_bytes());
    for s in &m.inline_c_shims {
        lh.update(&(s.sym.len() as u64).to_le_bytes())
            .update(s.sym.as_bytes());
        lh.update(&(s.pattern.len() as u64).to_le_bytes())
            .update(s.pattern.as_bytes());
    }
    let canonical_ll_hash: [u8; 32] = *lh.finalize().as_bytes();

    // Decide CGU split (modules with inline C shims stay single-CGU so `llvm-link` links once).
    let reg_bytes: usize = reg_fns.iter().map(|f| f.def_ir.len()).sum();
    let cold_bytes: usize = cold_fns.iter().map(|f| f.def_ir.len()).sum();
    let allow_split = m.inline_c_shims.is_empty();
    let n_reg = if !allow_split || reg_fns.is_empty() {
        usize::from(!reg_fns.is_empty())
    } else if split_cfg.max_reg_cgus > 1 && reg_bytes > split_cfg.reg_chunk_bytes {
        reg_bytes
            .div_ceil(split_cfg.reg_chunk_bytes)
            .clamp(2, split_cfg.max_reg_cgus)
    } else {
        1
    };
    let use_cold = allow_split
        && split_cfg.split_cold
        && !cold_fns.is_empty()
        && (cold_bytes >= split_cfg.min_cold_bytes || n_reg > 1);
    let n_cold = if !use_cold {
        0
    } else if split_cfg.max_reg_cgus > 1 && cold_bytes > split_cfg.cold_chunk_bytes {
        cold_bytes
            .div_ceil(split_cfg.cold_chunk_bytes)
            .clamp(2, split_cfg.max_reg_cgus)
    } else {
        1
    };

    let mod_name_str = info.module_name.to_string();
    let cgus = if !use_cold && n_reg <= 1 {
        let cap = shared_decls.len()
            + mod_globals.iter().map(|g| g.def_single.len()).sum::<usize>()
            + cold_bytes
            + reg_bytes
            + 1024;
        let mut out = String::with_capacity(cap);
        out.push_str(&shared_decls);
        for g in &mod_globals {
            out.push_str(&g.def_single);
        }
        for f in &cold_fns {
            out.push_str(&f.def_ir);
        }
        for f in &reg_fns {
            out.push_str(&f.def_ir);
        }
        for &w in &m.shims {
            out.push_str(&tail_shim_def(w));
        }
        if debug_info {
            out = attach_dwarf_debug_info(&out, &mod_name_str);
        }
        vec![EmittedCgu {
            ll_ir: out,
            is_cold: false,
        }]
    } else {
        // Multi-CGU emission: CGU 0 defines all module globals (`dso_local hidden` for local ones);
        // each CGU declares only the module-internal globals and functions it actually references.
        let mut mod_sym_decl: FxHashMap<&str, &str> = FxHashMap::default();
        mod_sym_decl.reserve(mod_globals.len() + cold_fns.len() + reg_fns.len());
        for g in &mod_globals {
            mod_sym_decl.insert(g.sym_bare.as_str(), g.ext_decl.as_str());
        }
        for f in cold_fns.iter().chain(&reg_fns) {
            for (sym, decl) in &f.decls {
                mod_sym_decl.insert(sym.as_str(), decl.as_str());
            }
        }

        // Cut declaration order into contiguous byte-balanced chunks so each function stays
        // alongside its adjacent `_lam`, `_spec`, `match`, wrapper, and borrow-worker helpers.
        let partition_contiguous = |items: &[ModFn], k: usize| -> Vec<Vec<usize>> {
            let lens: Vec<usize> = items.iter().map(|f| f.def_ir.len()).collect();
            partition_contiguous_lengths(&lens, k)
        };

        // Build `(is_cold, fn_refs)` list for each CGU, placing cold CGUs first so CGU 0 holds
        // module globals at `-O0` whenever `use_cold` is enabled.
        let mut cgu_specs: Vec<(bool, Vec<&ModFn>)> = Vec::with_capacity(n_cold + n_reg);
        if use_cold {
            for bin in partition_contiguous(&cold_fns, n_cold) {
                cgu_specs.push((true, bin.into_iter().map(|i| &cold_fns[i]).collect()));
            }
            if !reg_fns.is_empty() {
                for bin in partition_contiguous(&reg_fns, n_reg) {
                    cgu_specs.push((false, bin.into_iter().map(|i| &reg_fns[i]).collect()));
                }
            }
        } else {
            let mut all_reg: Vec<Vec<&ModFn>> = partition_contiguous(&reg_fns, n_reg)
                .into_iter()
                .map(|bin| bin.into_iter().map(|i| &reg_fns[i]).collect())
                .collect();
            if !cold_fns.is_empty() {
                if all_reg.is_empty() {
                    all_reg.push(cold_fns.iter().collect());
                } else {
                    all_reg[0].extend(cold_fns.iter());
                }
            }
            for bin in all_reg {
                cgu_specs.push((false, bin));
            }
        }

        let mut out_cgus = Vec::with_capacity(cgu_specs.len());
        for (cgu_idx, (is_cold, fns)) in cgu_specs.into_iter().enumerate() {
            let mut defined_here: FxHashSet<&str> = FxHashSet::default();
            if cgu_idx == 0 {
                for g in &mod_globals {
                    defined_here.insert(g.sym_bare.as_str());
                }
            }
            for f in &fns {
                for s in &f.syms_bare {
                    defined_here.insert(s.as_str());
                }
            }

            let mut globals_buf = String::new();
            if cgu_idx == 0 {
                for g in &mod_globals {
                    if g.is_local {
                        if g.def_single.contains(" = internal ") {
                            globals_buf.push_str(&g.def_single.replacen(" = internal ", " = dso_local hidden ", 1));
                        } else {
                            globals_buf.push_str(&g.def_single.replacen(" = private ", " = dso_local hidden ", 1));
                        }
                    } else {
                        globals_buf.push_str(&g.def_single);
                    }
                }
            }

            let mut fns_buf = String::with_capacity(fns.iter().map(|f| f.def_ir.len()).sum::<usize>() + 256);
            for f in &fns {
                if f.is_local_linkage {
                    fns_buf.push_str(&f.def_ir.replacen("define internal ", "define dso_local hidden ", 1));
                } else {
                    fns_buf.push_str(&f.def_ir);
                }
            }

            // Collect only the module-internal symbols actually referenced in this CGU.
            let mut needed_syms: BTreeSet<&str> = BTreeSet::new();
            scan_at_symbols(&globals_buf, &mod_sym_decl, &defined_here, &mut needed_syms);
            scan_at_symbols(&fns_buf, &mod_sym_decl, &defined_here, &mut needed_syms);

            let mut ll = String::with_capacity(shared_decls.len() + globals_buf.len() + fns_buf.len() + needed_syms.len() * 64 + 256);
            ll.push_str(&shared_decls);
            for sym in needed_syms {
                if let Some(decl) = mod_sym_decl.get(sym) {
                    ll.push_str(decl);
                }
            }
            ll.push_str(&globals_buf);
            ll.push_str(&fns_buf);
            for &w in &m.shims {
                let needle = format!("@leap.exe.tshim.{w}(");
                if fns_buf.contains(&needle) {
                    ll.push_str(&tail_shim_def(w));
                }
            }
            if debug_info {
                ll = attach_dwarf_debug_info(&ll, &mod_name_str);
            }
            out_cgus.push(EmittedCgu { ll_ir: ll, is_cold });
        }
        out_cgus
    };

    let mut ir_refs: Vec<String> = callees
        .names
        .iter()
        .filter(|n| !local_decl_set.contains(*n))
        .map(|n| world.c_name(n))
        .collect();
    ir_refs.sort();
    ir_refs.dedup();
    EmittedExeCgus {
        cgus,
        canonical_ll_hash,
        ir_refs,
        inline_c_shims: m.inline_c_shims,
    }
}

/// Scan `@<symbol>` references in LLVM IR text (skipping `c"..."` byte-string literals) and record
/// any symbol present in `mod_sym_decl` that is not defined in this CGU.
fn scan_at_symbols<'a>(
    text: &str,
    mod_sym_decl: &FxHashMap<&'a str, &'a str>,
    defined_here: &FxHashSet<&str>,
    out: &mut BTreeSet<&'a str>,
) {
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'c' && i + 1 < bytes.len() && bytes[i + 1] == b'"' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'"' {
                i += 1;
            }
            i += 1;
            continue;
        }
        if b == b'@' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len()
                && matches!(
                    bytes[end],
                    b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_' | b'.' | b'$' | b'-'
                )
            {
                end += 1;
            }
            if end > start {
                let sym = &text[start..end];
                if !defined_here.contains(sym)
                    && let Some((&k, _)) = mod_sym_decl.get_key_value(sym)
                {
                    out.insert(k);
                }
            }
            i = end;
            continue;
        }
        i += 1;
    }
}

fn c_shim_ty(ty: &Ty) -> &'static str {
    match ty {
        Ty::U8 => "uint8_t",
        Ty::U16 => "uint16_t",
        Ty::U32 => "uint32_t",
        Ty::U64 => "uint64_t",
        Ty::USize => "size_t",
        Ty::Float => "double",
        Ty::Float32 => "float",
        Ty::Void => "void",
        Ty::Object | Ty::TObject | Ty::Tagged | Ty::Struct | Ty::Union | Ty::Erased => "lean_object*",
    }
}

/// Expand `#1`, `#2`, ... placeholders matching stock `Lean.Compiler.ExternAttr.expandExternPattern`.
fn expand_extern_pattern(pattern: &str, args: &[String]) -> String {
    let bytes = pattern.as_bytes();
    let mut out = String::with_capacity(pattern.len() + 16);
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'#' {
            let ch = pattern[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        } else {
            i += 1;
            let mut n: usize = 0;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                n = n.saturating_mul(10).saturating_add((bytes[i] - b'0') as usize);
                i += 1;
            }
            if let Some(arg) = n.checked_sub(1).and_then(|idx| args.get(idx)) {
                out.push_str(arg);
            }
        }
    }
    out
}

/// Render generated C wrappers for arbitrary `@[extern c inline "..."]` patterns used by a module.
pub fn render_inline_c_shims(shims: &[InlineCShim]) -> String {
    let mut out = String::from("#include <lean/lean.h>\n");
    for shim in shims {
        let mut c_params = Vec::new();
        let mut pat_args = Vec::with_capacity(shim.params.len());
        for (idx, ty) in shim.params.iter().enumerate() {
            if matches!(ty, Ty::Void | Ty::Erased) {
                pat_args.push("lean_box(0)".to_owned());
            } else {
                let name = format!("x_{idx}");
                c_params.push(format!("{} {name}", c_shim_ty(ty)));
                pat_args.push(name);
            }
        }
        let expanded = expand_extern_pattern(&shim.pattern, &pat_args);
        let params_str = if c_params.is_empty() {
            "void".to_owned()
        } else {
            c_params.join(", ")
        };
        let ret_ty = c_shim_ty(&shim.ret);
        if matches!(shim.ret, Ty::Void) {
            let _ = writeln!(out, "LEAN_EXPORT void {}({params_str}) {{ {expanded}; }}", shim.sym);
        } else {
            let _ = writeln!(
                out,
                "LEAN_EXPORT {ret_ty} {}({params_str}) {{ return ({expanded}); }}",
                shim.sym
            );
        }
    }
    out
}

/// Attach minimal DWARF line-table metadata (`!DICompileUnit`, `!DISubprogram` per `define`, and
/// `!DILocation` on every `call`) so `-g` produces valid `.debug_info` / `.debug_line` sections.
fn attach_dwarf_debug_info(ir: &str, module_name: &str) -> String {
    let file_name = format!("{}.lean", module_name.replace('.', "/"));
    // Allocate metadata IDs above any existing `!<id> =` metadata nodes (such as `!0`/`!1`
    // branch-weight annotations emitted by `exe.rs`).
    let mut next_md: usize = 0;
    for line in ir.lines() {
        if let Some(rest) = line.strip_prefix('!')
            && let Some(num) = rest.split_once(" =")
            && let Ok(id) = num.0.parse::<usize>()
        {
            next_md = next_md.max(id + 1);
        }
    }
    let cu_md = next_md;
    let dwarf_md = next_md + 1;
    let dbg_md = next_md + 2;
    let file_md = next_md + 3;
    let subty_md = next_md + 4;
    let empty_md = next_md + 5;
    next_md += 6;

    let mut out = String::with_capacity(ir.len() + 4096);
    let mut meta = String::new();
    let _ = writeln!(meta, "!llvm.dbg.cu = !{{!{cu_md}}}");
    let _ = writeln!(meta, "!llvm.module.flags = !{{!{dwarf_md}, !{dbg_md}}}");
    let _ = writeln!(
        meta,
        "!{cu_md} = distinct !DICompileUnit(language: DW_LANG_C99, file: !{file_md}, producer: \"leap\", isOptimized: true, runtimeVersion: 0, emissionKind: LineTablesOnly)"
    );
    let _ = writeln!(meta, "!{dwarf_md} = !{{i32 7, !\"Dwarf Version\", i32 4}}");
    let _ = writeln!(meta, "!{dbg_md} = !{{i32 2, !\"Debug Info Version\", i32 3}}");
    let _ = writeln!(meta, "!{file_md} = !DIFile(filename: \"{file_name}\", directory: \".\")");
    let _ = writeln!(meta, "!{subty_md} = !DISubroutineType(types: !{empty_md})");
    let _ = writeln!(meta, "!{empty_md} = !{{}}");
    let mut cur_loc: Option<usize> = None;
    for line in ir.lines() {
        if line.starts_with("define ") && line.ends_with(" {") {
            let sym = line
                .split('@')
                .nth(1)
                .and_then(|s| s.split('(').next())
                .unwrap_or("fn");
            let sp_id = next_md;
            let loc_id = next_md + 1;
            next_md += 2;
            let _ = writeln!(
                meta,
                "!{sp_id} = distinct !DISubprogram(name: \"{sym}\", linkageName: \"{sym}\", scope: !{file_md}, file: !{file_md}, line: 1, type: !{subty_md}, scopeLine: 1, spFlags: DISPFlagDefinition, unit: !{cu_md})"
            );
            let _ = writeln!(meta, "!{loc_id} = !DILocation(line: 1, column: 1, scope: !{sp_id})");
            cur_loc = Some(loc_id);
            out.push_str(&line[..line.len() - 2]);
            let _ = writeln!(out, " !dbg !{sp_id} {{");
        } else if line == "}" {
            cur_loc = None;
            out.push_str("}\n");
        } else if let Some(loc_id) = cur_loc
            && !line.trim_start().starts_with(';')
            && (line.contains("call ") || line.contains("invoke "))
            && !line.contains("!dbg !")
        {
            let _ = writeln!(out, "{line}, !dbg !{loc_id}");
        } else {
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push('\n');
    out.push_str(&meta);
    out
}

#[derive(Clone)]
enum GroundArg {
    Tagged(u64),
    Sym { decl: Option<ExeName>, sym: String },
}

impl GroundArg {
    fn to_ll_ptr(&self) -> String {
        match self {
            GroundArg::Tagged(v) => format!("ptr inttoptr (i64 {} to ptr)", (v << 1) | 1),
            GroundArg::Sym { sym, .. } => format!("ptr {sym}"),
        }
    }
}

enum GroundVal {
    Arg(GroundArg),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    USize(u64),
    Arr(Vec<GroundArg>, usize),
}

#[derive(Clone)]
enum GroundInfo {
    String(String),
    Name(u64),
    ByteElems(Vec<u8>),
    Other,
}

enum GroundObj {
    String(String),
    Ctor {
        cidx: u8,
        objs: Vec<GroundArg>,
        usizes: Vec<u64>,
        scalars: Vec<u8>,
        name_hash: Option<u64>,
    },
    NameChain(Vec<(String, u64)>),
    Pap {
        callee: ExeName,
        arity: u16,
        fixed: Vec<GroundArg>,
    },
    Array(Vec<GroundArg>),
    ByteArray(Vec<u8>),
    Ref {
        sym: String,
        info: GroundInfo,
    },
}

fn nat_lit_u64(n: Ref<'_, lean_rt::view::Nat>) -> Option<u64> {
    if let Some(k) = n.small() {
        Some(k as u64)
    } else {
        let big = n.big();
        if big.bits() <= 64 {
            Some(big.iter_u64_digits().next().unwrap_or(0))
        } else {
            None
        }
    }
}

fn ground_arg_from_ir(arg: &Arg, vars: &FxHashMap<u32, GroundVal>) -> Option<GroundArg> {
    match arg {
        Arg::Erased => Some(GroundArg::Tagged(0)),
        Arg::Var(x) => match vars.get(x)? {
            GroundVal::Arg(a) => Some(a.clone()),
            _ => None,
        },
    }
}

fn ground_name_hash(arg: &GroundArg, info: &FxHashMap<ExeName, GroundInfo>) -> Option<u64> {
    match arg {
        GroundArg::Tagged(0) => Some(1723),
        GroundArg::Sym { decl: Some(d), .. } => match info.get(d)? {
            GroundInfo::Name(h) => Some(*h),
            _ => None,
        },
        _ => None,
    }
}

fn ground_str_arg<'a>(
    arg: &Arg,
    vars: &FxHashMap<u32, GroundVal>,
    info: &'a FxHashMap<ExeName, GroundInfo>,
) -> Option<(String, &'a str)> {
    let GroundArg::Sym {
        decl: Some(d),
        sym,
    } = ground_arg_from_ir(arg, vars)?
    else {
        return None;
    };
    match info.get(&d)? {
        GroundInfo::String(s) => Some((sym, s.as_str())),
        _ => None,
    }
}

/// Detect whether a nullary declaration body matches Lean 4.37's `SimpleGroundExpr` so it can be
/// emitted directly into `.rodata` without runtime allocation, heartbeats, or once-cell overhead.
fn try_extract_ground(
    code: &Code,
    callees: &[ExeName],
    world: &ExeWorld,
    static_ground: &FxHashMap<ExeName, String>,
    ground_info: &FxHashMap<ExeName, GroundInfo>,
) -> Option<GroundObj> {
    if !code.jps.is_empty() {
        return None;
    }
    let Term::Ret(Arg::Var(ret_v)) = *code.body.term else {
        return None;
    };
    let instrs = &code.body.instrs;
    let tail_is_only_persistent_inc = |from: usize| -> bool {
        instrs[from..]
            .iter()
            .all(|ins| matches!(ins, Instr::Inc(_, _, true)))
    };

    let mut vars: FxHashMap<u32, GroundVal> = FxHashMap::default();
    let mut i = 0usize;
    while i < instrs.len() {
        match &instrs[i] {
            Instr::Inc(_, _, true) => {
                i += 1;
            }
            Instr::VDecl(v, ty, expr) => {
                let is_final = *v == ret_v && tail_is_only_persistent_inc(i + 1);
                match expr {
                    Expr::Lit(Lit::Str(s)) => {
                        if is_final {
                            return Some(GroundObj::String(s.as_str().to_owned()));
                        }
                        return None;
                    }
                    Expr::Lit(Lit::Num(n)) => {
                        let k = nat_lit_u64(*n)?;
                        if is_final {
                            return None;
                        }
                        let val = match ty {
                            Ty::Tagged | Ty::Object | Ty::TObject if k <= MAX_SMALL_NAT => {
                                GroundVal::Arg(GroundArg::Tagged(k))
                            }
                            Ty::U8 => GroundVal::U8(k as u8),
                            Ty::U16 => GroundVal::U16(k as u16),
                            Ty::U32 => GroundVal::U32(k as u32),
                            Ty::U64 => GroundVal::U64(k),
                            Ty::USize => GroundVal::USize(k),
                            _ => return None,
                        };
                        vars.insert(*v, val);
                        i += 1;
                    }
                    Expr::Ctor(ci, args) => {
                        if ci.size == 0 && ci.usize == 0 && ci.ssize == 0 {
                            if is_final {
                                return None;
                            }
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(ci.cidx as u64)));
                            i += 1;
                            continue;
                        }
                        if *v != ret_v {
                            return None;
                        }
                        let cidx = u8::try_from(ci.cidx).ok()?;
                        if cidx > 243 || args.len() > 255 {
                            return None;
                        }
                        let mut objs = Vec::with_capacity(args.len());
                        for a in args {
                            objs.push(ground_arg_from_ir(a, &vars)?);
                        }
                        let mut usizes = vec![0u64; ci.usize as usize];
                        let aligned_ssize = ((ci.ssize as usize) + 7) & !7;
                        let mut scalars = vec![0u8; aligned_ssize];
                        let cs_sz = 8 + 8 * (objs.len() + usizes.len()) + scalars.len();
                        if cs_sz > u16::MAX as usize {
                            return None;
                        }
                        let mut j = i + 1;
                        while j < instrs.len() {
                            match &instrs[j] {
                                Instr::Inc(_, _, true) => {
                                    j += 1;
                                }
                                Instr::USet(x, idx, y) if x == v => {
                                    let uidx = (*idx as usize).checked_sub(objs.len())?;
                                    let GroundVal::USize(val) = vars.get(y)? else {
                                        return None;
                                    };
                                    *usizes.get_mut(uidx)? = *val;
                                    j += 1;
                                }
                                Instr::SSet(x, n_objs, off, y, sty) if x == v => {
                                    let base = (*n_objs as usize)
                                        .checked_sub(objs.len() + usizes.len())?;
                                    let byte_off = base * 8 + (*off as usize);
                                    match (sty, vars.get(y)?) {
                                        (Ty::U8, GroundVal::U8(b)) => {
                                            *scalars.get_mut(byte_off)? = *b;
                                        }
                                        (Ty::U16, GroundVal::U16(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 2)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        (Ty::U32, GroundVal::U32(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 4)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        (Ty::U64, GroundVal::U64(w)) => {
                                            scalars
                                                .get_mut(byte_off..byte_off + 8)?
                                                .copy_from_slice(&w.to_le_bytes());
                                        }
                                        _ => return None,
                                    }
                                    j += 1;
                                }
                                _ => return None,
                            }
                        }
                        return Some(GroundObj::Ctor {
                            cidx,
                            objs,
                            usizes,
                            scalars,
                            name_hash: None,
                        });
                    }
                    Expr::Box(_, y) => match vars.get(y)? {
                        GroundVal::U8(b) if !is_final => {
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(*b as u64)));
                            i += 1;
                        }
                        GroundVal::U16(w) if !is_final => {
                            vars.insert(*v, GroundVal::Arg(GroundArg::Tagged(*w as u64)));
                            i += 1;
                        }
                        GroundVal::U64(w) if is_final => {
                            return Some(GroundObj::Ctor {
                                cidx: 0,
                                objs: Vec::new(),
                                usizes: Vec::new(),
                                scalars: w.to_le_bytes().to_vec(),
                                name_hash: None,
                            });
                        }
                        GroundVal::USize(w) if is_final => {
                            return Some(GroundObj::Ctor {
                                cidx: 0,
                                objs: Vec::new(),
                                usizes: vec![*w],
                                scalars: Vec::new(),
                                name_hash: None,
                            });
                        }
                        _ => return None,
                    },
                    Expr::Fap(k, args) => {
                        let callee = callees.get(*k as usize)?;
                        if args.is_empty() {
                            let sym = static_ground.get(callee)?;
                            if is_final {
                                let info = ground_info
                                    .get(callee)
                                    .cloned()
                                    .unwrap_or(GroundInfo::Other);
                                return Some(GroundObj::Ref {
                                    sym: sym.clone(),
                                    info,
                                });
                            }
                            vars.insert(
                                *v,
                                GroundVal::Arg(GroundArg::Sym {
                                    decl: Some(callee.clone()),
                                    sym: sym.clone(),
                                }),
                            );
                            i += 1;
                            continue;
                        }
                        if (callee.matches_strs(&["Array", "mkEmpty"])
                            || callee.matches_strs(&["Array", "emptyWithCapacity"]))
                            && args.len() == 2
                        {
                            let GroundArg::Tagged(cap) = ground_arg_from_ir(&args[1], &vars)?
                            else {
                                return None;
                            };
                            if is_final {
                                return (cap == 0).then(|| GroundObj::Array(Vec::new()));
                            }
                            vars.insert(*v, GroundVal::Arr(Vec::new(), cap as usize));
                            i += 1;
                        } else if callee.matches_strs(&["Array", "push"]) && args.len() == 3 {
                            let Arg::Var(arr_v) = args[1] else {
                                return None;
                            };
                            let elem = ground_arg_from_ir(&args[2], &vars)?;
                            let GroundVal::Arr(prev, rem) = vars.get(&arr_v)? else {
                                return None;
                            };
                            let mut elems = prev.clone();
                            elems.push(elem);
                            let next_rem = rem.saturating_sub(1);
                            if is_final {
                                if *rem > 1 || 24 + 8 * elems.len() > u16::MAX as usize {
                                    return None;
                                }
                                return Some(GroundObj::Array(elems));
                            }
                            vars.insert(*v, GroundVal::Arr(elems, next_rem));
                            i += 1;
                        } else if callee.matches_strs(&["ByteArray", "mk"]) && is_final && args.len() == 1 {
                            let Arg::Var(arr_v) = args[0] else {
                                return None;
                            };
                            let bytes: Vec<u8> = match vars.get(&arr_v)? {
                                GroundVal::Arr(elems, 0) => {
                                    let mut out = Vec::with_capacity(elems.len());
                                    for el in elems {
                                        let GroundArg::Tagged(b) = el else {
                                            return None;
                                        };
                                        out.push(u8::try_from(*b).ok()?);
                                    }
                                    out
                                }
                                GroundVal::Arg(GroundArg::Sym {
                                    decl: Some(d), ..
                                }) => match ground_info.get(d)? {
                                    GroundInfo::ByteElems(bs) => bs.clone(),
                                    _ => return None,
                                },
                                _ => return None,
                            };
                            if 24 + bytes.len() > u16::MAX as usize {
                                return None;
                            }
                            return Some(GroundObj::ByteArray(bytes));
                        } else if callee.matches_strs(&["Lean", "Name", "str", "_override"])
                            && is_final
                            && args.len() == 2
                        {
                            let pre = ground_arg_from_ir(&args[0], &vars)?;
                            let pre_h = ground_name_hash(&pre, ground_info)?;
                            let (str_sym, s) = ground_str_arg(&args[1], &vars, ground_info)?;
                            let h = lean_rt::name::mix_hash(
                                pre_h,
                                lean_rt::name::string_hash(s.as_bytes()),
                            );
                            return Some(GroundObj::Ctor {
                                cidx: 1,
                                objs: vec![
                                    pre,
                                    GroundArg::Sym {
                                        decl: None,
                                        sym: str_sym,
                                    },
                                ],
                                usizes: Vec::new(),
                                scalars: h.to_le_bytes().to_vec(),
                                name_hash: Some(h),
                            });
                        } else if callee.matches_strs(&["Lean", "Name", "num", "_override"])
                            && is_final
                            && args.len() == 2
                        {
                            let pre = ground_arg_from_ir(&args[0], &vars)?;
                            let pre_h = ground_name_hash(&pre, ground_info)?;
                            let GroundArg::Tagged(num) = ground_arg_from_ir(&args[1], &vars)?
                            else {
                                return None;
                            };
                            let h = lean_rt::name::mix_hash(pre_h, num);
                            return Some(GroundObj::Ctor {
                                cidx: 2,
                                objs: vec![pre, GroundArg::Tagged(num)],
                                usizes: Vec::new(),
                                scalars: h.to_le_bytes().to_vec(),
                                name_hash: Some(h),
                            });
                        } else if (callee.matches_strs(&["Lean", "Name", "mkStr1"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr2"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr3"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr4"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr5"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr6"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr7"])
                            || callee.matches_strs(&["Lean", "Name", "mkStr8"]))
                            && is_final
                            && !args.is_empty()
                        {
                            let mut h = 1723u64;
                            let mut segs = Vec::with_capacity(args.len());
                            for a in args {
                                let (str_sym, s) = ground_str_arg(a, &vars, ground_info)?;
                                h = lean_rt::name::mix_hash(
                                    h,
                                    lean_rt::name::string_hash(s.as_bytes()),
                                );
                                segs.push((str_sym, h));
                            }
                            return Some(GroundObj::NameChain(segs));
                        } else {
                            return None;
                        }
                    }
                    Expr::Pap(k, args) if is_final => {
                        let callee = callees.get(*k as usize)?;
                        let arity = world.arity(callee)?;
                        if arity <= args.len()
                            || arity > u16::MAX as usize
                            || args.len() > u16::MAX as usize
                            || 24 + 8 * args.len() > u16::MAX as usize
                        {
                            return None;
                        }
                        let mut fixed = Vec::with_capacity(args.len());
                        for a in args {
                            fixed.push(ground_arg_from_ir(a, &vars)?);
                        }
                        return Some(GroundObj::Pap {
                            callee: callee.clone(),
                            arity: arity as u16,
                            fixed,
                        });
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
    }
    None
}

fn format_ground_ctor_def(
    sym: &str,
    linkage: &str,
    cidx: u8,
    objs: &[GroundArg],
    usizes: &[u64],
    scalars: &[u8],
) -> String {
    let cs_sz = 8 + 8 * (objs.len() + usizes.len()) + scalars.len();
    let other = objs.len() as u8;
    let mut ty_parts = vec!["i32".to_owned(), "i16".to_owned(), "i8".to_owned(), "i8".to_owned()];
    let mut val_parts = vec![
        "i32 0".to_owned(),
        format!("i16 {cs_sz}"),
        format!("i8 {other}"),
        format!("i8 {cidx}"),
    ];
    if !objs.is_empty() {
        let elems: Vec<String> = objs.iter().map(GroundArg::to_ll_ptr).collect();
        ty_parts.push(format!("[{} x ptr]", objs.len()));
        val_parts.push(format!("[{} x ptr] [{}]", objs.len(), elems.join(", ")));
    }
    if !usizes.is_empty() {
        let elems: Vec<String> = usizes.iter().map(|u| format!("i64 {u}")).collect();
        ty_parts.push(format!("[{} x i64]", usizes.len()));
        val_parts.push(format!("[{} x i64] [{}]", usizes.len(), elems.join(", ")));
    }
    if !scalars.is_empty() {
        let words: Vec<String> = scalars
            .chunks_exact(8)
            .map(|c| format!("i64 {}", u64::from_le_bytes(c.try_into().unwrap())))
            .collect();
        ty_parts.push(format!("[{} x i64]", words.len()));
        val_parts.push(format!("[{} x i64] [{}]", words.len(), words.join(", ")));
    }
    format!(
        "{sym} = {linkage}unnamed_addr constant {{ {} }} {{ {} }}, align 8",
        ty_parts.join(", "),
        val_parts.join(", ")
    )
}

fn emit_ground_ir(
    fname: &ExeName,
    obj: GroundObj,
    m: &mut ModuleEmitter<'_>,
    aux_idx: &mut usize,
) -> (String, GroundInfo, Vec<(String, String)>) {
    let linkage = "internal ";
    let sym = format!("@ground.{}.{}", m.mod_tag, fname.mangle(""));
    match obj {
        GroundObj::Ref { sym: target, info } => (target, info, Vec::new()),
        GroundObj::String(s) => {
            let bytes = s.as_bytes();
            let sz_with_nul = bytes.len() + 1;
            let char_len = s.chars().count();
            let mut with_nul = Vec::with_capacity(sz_with_nul);
            with_nul.extend_from_slice(bytes);
            with_nul.push(0);
            let def = format!(
                "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, i64, [{sz_with_nul} x i8] }} {{ i32 0, i16 0, i8 0, i8 249, i64 {sz_with_nul}, i64 {sz_with_nul}, i64 {char_len}, [{sz_with_nul} x i8] c\"{}\" }}, align 8",
                bytes_lit(&with_nul)
            );
            (sym.clone(), GroundInfo::String(s), vec![(sym, def)])
        }
        GroundObj::Ctor {
            cidx,
            objs,
            usizes,
            scalars,
            name_hash,
        } => {
            let def = format_ground_ctor_def(&sym, linkage, cidx, &objs, &usizes, &scalars);
            let info = match name_hash {
                Some(h) => GroundInfo::Name(h),
                None => GroundInfo::Other,
            };
            (sym.clone(), info, vec![(sym, def)])
        }
        GroundObj::NameChain(segs) => {
            let mut defs = Vec::with_capacity(segs.len());
            let mut prev = GroundArg::Tagged(0);
            let mut last_h = 1723u64;
            for (idx, (str_sym, h)) in segs.iter().enumerate() {
                last_h = *h;
                let is_last = idx + 1 == segs.len();
                let (cur_sym, cur_link) = if is_last {
                    (sym.clone(), linkage)
                } else {
                    let id = *aux_idx;
                    *aux_idx += 1;
                    (format!("@gaux.{}.{id}", m.mod_tag), "private ")
                };
                let objs = vec![
                    prev,
                    GroundArg::Sym {
                        decl: None,
                        sym: str_sym.clone(),
                    },
                ];
                defs.push((
                    cur_sym.clone(),
                    format_ground_ctor_def(&cur_sym, cur_link, 1, &objs, &[], &h.to_le_bytes()),
                ));
                prev = GroundArg::Sym {
                    decl: None,
                    sym: cur_sym,
                };
            }
            (sym, GroundInfo::Name(last_h), defs)
        }
        GroundObj::Pap {
            callee,
            arity,
            fixed,
        } => {
            let csym = m.resolve_closure_sym(&callee, arity as usize);
            let cs_sz = 24 + 8 * fixed.len();
            let num_fixed = fixed.len();
            let def = if fixed.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32 }} {{ i32 0, i16 {cs_sz}, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 0, i32 0 }}, align 8"
                )
            } else {
                let elems: Vec<String> = fixed.iter().map(GroundArg::to_ll_ptr).collect();
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, ptr, i16, i16, i32, [{num_fixed} x ptr] }} {{ i32 0, i16 {cs_sz}, i8 0, i8 245, ptr {csym}, i16 {arity}, i16 {num_fixed}, i32 0, [{num_fixed} x ptr] [{}] }}, align 8",
                    elems.join(", ")
                )
            };
            (sym.clone(), GroundInfo::Other, vec![(sym, def)])
        }
        GroundObj::Array(elems) => {
            let len = elems.len();
            let cs_sz = 24 + 8 * len;
            let byte_elems: Option<Vec<u8>> = elems
                .iter()
                .map(|e| match e {
                    GroundArg::Tagged(b) => u8::try_from(*b).ok(),
                    _ => None,
                })
                .collect();
            let def = if elems.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64 }} {{ i32 0, i16 {cs_sz}, i8 0, i8 246, i64 0, i64 0 }}, align 8"
                )
            } else {
                let ptrs: Vec<String> = elems.iter().map(GroundArg::to_ll_ptr).collect();
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, [{len} x ptr] }} {{ i32 0, i16 {cs_sz}, i8 0, i8 246, i64 {len}, i64 {len}, [{len} x ptr] [{}] }}, align 8",
                    ptrs.join(", ")
                )
            };
            let info = match byte_elems {
                Some(bs) => GroundInfo::ByteElems(bs),
                None => GroundInfo::Other,
            };
            (sym.clone(), info, vec![(sym, def)])
        }
        GroundObj::ByteArray(data) => {
            let len = data.len();
            let cs_sz = 24 + len;
            let def = if data.is_empty() {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64 }} {{ i32 0, i16 {cs_sz}, i8 1, i8 248, i64 0, i64 0 }}, align 8"
                )
            } else {
                format!(
                    "{sym} = {linkage}unnamed_addr constant {{ i32, i16, i8, i8, i64, i64, [{len} x i8] }} {{ i32 0, i16 {cs_sz}, i8 1, i8 248, i64 {len}, i64 {len}, [{len} x i8] c\"{}\" }}, align 8",
                    bytes_lit(&data)
                )
            };
            (sym.clone(), GroundInfo::Other, vec![(sym, def)])
        }
    }
}

fn exe_prelude() -> String {
    let mut s = String::from(
        r#"!0 = !{!"branch_weights", !"expected", i32 1, i32 2000}
!1 = !{!"branch_weights", i32 1, i32 4}
!2 = !{!"branch_weights", !"expected", i32 2000, i32 1}

declare noalias align 8 ptr @mi_malloc_small(i64) nounwind
declare noalias align 8 ptr @mi_malloc(i64) nounwind
declare void @mi_free(ptr) nounwind
declare noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32) nounwind
declare noalias noundef nonnull align 8 ptr @lean_alloc_object(i64) nounwind
declare void @lean_free_object(ptr) nounwind
declare void @lean_inc_heartbeat() nounwind
declare void @lean_inc_ref_huge_n(ptr, i64) cold nounwind
declare void @lean_dec_ref_cold(ptr) cold nounwind
declare void @lean_mark_persistent(ptr) nounwind
declare ptr @lean_cstr_to_nat(ptr) nounwind
declare ptr @lean_mk_string(ptr) nounwind
declare void @lean_internal_panic(ptr) cold noreturn nounwind
declare void @lean_internal_panic_unreachable() cold noreturn nounwind
declare void @lean_internal_panic_out_of_memory() cold noreturn nounwind
declare ptr @lean_setup_args(i32, ptr) nounwind
declare void @lean_initialize() nounwind
declare void @lean_initialize_runtime_module() nounwind
declare void @lean_io_mark_end_initialization() nounwind
declare void @lean_init_task_manager() nounwind
declare ptr @lean_run_main(ptr, i32, ptr) nounwind
declare void @lean_finalize_task_manager() nounwind
declare void @lean_io_result_show_error(ptr) nounwind
declare ptr @lean_obj_once_cold(ptr, ptr, ptr) cold nounwind
declare zeroext i8 @lean_uint8_once_cold(ptr, ptr, ptr) cold nounwind
declare zeroext i16 @lean_uint16_once_cold(ptr, ptr, ptr) cold nounwind
declare i32 @lean_uint32_once_cold(ptr, ptr, ptr) cold nounwind
declare i64 @lean_uint64_once_cold(ptr, ptr, ptr) cold nounwind
declare i64 @lean_usize_once_cold(ptr, ptr, ptr) cold nounwind
declare float @lean_float32_once_cold(ptr, ptr, ptr) cold nounwind
declare double @lean_float_once_cold(ptr, ptr, ptr) cold nounwind
declare ptr @lean_apply_n(ptr, i32, ptr nocapture readonly) nounwind
declare void @llvm.assume(i1) nounwind
declare void @llvm.memset.p0.i64(ptr nocapture writeonly, i8, i64, i1 immarg) nounwind
declare double @llvm.fabs.f64(double) nounwind
declare double @llvm.sqrt.f64(double) nounwind
declare { i64, i1 } @llvm.umul.with.overflow.i64(i64, i64) nounwind
"#,
    );
    for k in 1..=16 {
        let ps = vec!["ptr"; k + 1].join(", ");
        let _ = writeln!(s, "declare ptr @lean_apply_{k}({ps}) nounwind");
    }
    // Exact Lean 4.37 `lean.h:713-747` inline RC protocol:
    // - `lean_inc(o, n)` (for compile-time `n <= LEAN_RC_INC_MAX`):
    //   ST (`rc > 0`) -> `rc += n`; unstuck MT (`(u32)rc > (u32)LEAN_RC_STICKY`) -> `atomic_fetch_sub(n, relaxed)`;
    //   persistent (`0`) or sticky -> no-op.
    // - `lean_dec(o)`:
    //   `rc > 1` -> `rc -= 1`; `rc != 0` -> `lean_dec_ref_cold(o)`; persistent (`0`) -> no-op.
    let _ = write!(
        s,
        r#"
define internal void @lean_inc_ref(ptr %p, i32 %n) alwaysinline nounwind "probe-stack"="inline-asm" {{
  %rc = load i32, ptr %p, align 4
  %st = icmp sgt i32 %rc, 0
  br i1 %st, label %bump, label %not_st, !prof !2
bump:
  %rc1 = add i32 %rc, %n
  store i32 %rc1, ptr %p, align 4
  br label %done
not_st:
  %mt = icmp ugt i32 %rc, {LEAN_RC_STICKY_I32}
  br i1 %mt, label %bump_mt, label %done
bump_mt:
  %old = atomicrmw sub ptr %p, i32 %n monotonic, align 4
  br label %done
done:
  ret void
}}

define internal void @lean_inc(ptr %o, i32 %n) alwaysinline nounwind "probe-stack"="inline-asm" {{
  %i = ptrtoint ptr %o to i64
  %s = and i64 %i, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  call void @lean_inc_ref(ptr %o, i32 %n)
  br label %done
done:
  ret void
}}

define internal void @lean_dec_ref(ptr %p) alwaysinline nounwind {UWTABLE_ATTR} "probe-stack"="inline-asm" {{
  %rc = load i32, ptr %p, align 4
  %many = icmp sgt i32 %rc, 1
  br i1 %many, label %drop, label %cold, !prof !2
drop:
  %rc1 = sub i32 %rc, 1
  store i32 %rc1, ptr %p, align 4
  br label %done
cold:
  %nz = icmp ne i32 %rc, 0
  br i1 %nz, label %call_cold, label %done
call_cold:
  call void @lean_dec_ref_cold(ptr %p)
  br label %done
done:
  ret void
}}

define internal void @lean_dec(ptr %o) alwaysinline nounwind {UWTABLE_ATTR} "probe-stack"="inline-asm" {{
  %i = ptrtoint ptr %o to i64
  %s = and i64 %i, 1
  %c = icmp ne i64 %s, 0
  br i1 %c, label %done, label %obj
obj:
  call void @lean_dec_ref(ptr %o)
  br label %done
done:
  ret void
}}
"#
    );
    s
}

fn is_straight_line_closed_init(nparams: usize, code: &Code) -> bool {
    nparams == 0 && code.jps.is_empty() && matches!(*code.body.term, Term::Ret(_))
}

fn partition_contiguous_lengths(lengths: &[usize], k: usize) -> Vec<Vec<usize>> {
    if k <= 1 || lengths.len() <= 1 {
        return if lengths.is_empty() {
            Vec::new()
        } else {
            vec![(0..lengths.len()).collect()]
        };
    }
    let total: usize = lengths.iter().copied().sum();
    let min_chunk = total.div_ceil(k) / 2;
    let mut bins: Vec<Vec<usize>> = Vec::with_capacity(k);
    let mut cur: Vec<usize> = Vec::new();
    let mut cur_bytes: usize = 0;
    let mut used_bytes: usize = 0;
    for (idx, &len) in lengths.iter().enumerate() {
        if !cur.is_empty() && bins.len() + 1 < k {
            let rem_bins = k - bins.len();
            let rem_bytes = total.saturating_sub(used_bytes);
            let target = rem_bytes.div_ceil(rem_bins).max(min_chunk);
            if cur_bytes + len / 2 >= target {
                bins.push(std::mem::take(&mut cur));
                cur_bytes = 0;
            }
        }
        cur.push(idx);
        cur_bytes += len;
        used_bytes += len;
    }
    if !cur.is_empty() {
        bins.push(cur);
    }
    bins
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exe_prelude_matches_lean_4_37_rc_and_unwind_abi() {
        let ir = exe_prelude();
        // Exact Lean 4.37 sticky RC protocol: no `@lean_inc_ref_cold`, uses sticky threshold + `lean_inc_ref_huge_n`.
        assert!(!ir.contains("@lean_inc_ref_cold"));
        assert!(ir.contains("declare void @lean_inc_ref_huge_n(ptr, i64) cold nounwind"));
        assert!(ir.contains("declare void @lean_dec_ref_cold(ptr) cold nounwind\n"));
        assert!(ir.contains(&format!("icmp ugt i32 %rc, {LEAN_RC_STICKY_I32}")));
        assert!(ir.contains("atomicrmw sub ptr %p, i32 %n monotonic, align 4"));
        // Lean-generated functions and runtime helpers match stock `leanc` C mode (`nounwind uwtable` + stack probes).
        assert!(ir.contains(&format!("define internal void @lean_dec(ptr %o) alwaysinline nounwind {UWTABLE_ATTR} \"probe-stack\"=\"inline-asm\"")));
        for line in ir.lines().filter(|l| l.starts_with("define ")) {
            assert!(
                line.contains("\"probe-stack\"=\"inline-asm\""),
                "missing stack probe attribute on: {line}"
            );
        }
        assert!(ir.contains("declare ptr @lean_apply_1(ptr, ptr) nounwind\n"));
        assert!(ir.contains("declare ptr @lean_apply_16("));
        assert!(ir.contains("declare ptr @lean_apply_n(ptr, i32, ptr nocapture readonly) nounwind\n"));
        // Narrow C-ABI returns carry `zeroext`.
        assert!(ir.contains("declare zeroext i8 @lean_uint8_once_cold(ptr, ptr, ptr) cold nounwind"));
        assert!(ir.contains("declare zeroext i16 @lean_uint16_once_cold(ptr, ptr, ptr) cold nounwind"));
        assert!(ir.contains("declare noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32) nounwind"));
        assert!(ir.contains("declare noalias noundef nonnull align 8 ptr @lean_alloc_object(i64) nounwind"));
        assert!(ir.contains(r#"!0 = !{!"branch_weights", !"expected", i32 1, i32 2000}"#));
        assert!(ir.contains(r#"!2 = !{!"branch_weights", !"expected", i32 2000, i32 1}"#));
    }

    #[test]
    fn c_abi_narrow_types_use_zeroext() {
        assert_eq!(c_abi_param_ty(&Ty::U8), "i8 zeroext");
        assert_eq!(c_abi_param_ty(&Ty::U16), "i16 zeroext");
        assert_eq!(c_abi_param_ty(&Ty::U32), "i32");
        assert_eq!(c_abi_param_ty(&Ty::U64), "i64");
        assert_eq!(c_abi_param_ty(&Ty::Float32), "float");
        assert_eq!(c_abi_param_ty(&Ty::Float), "double");
        assert_eq!(c_abi_ret_ty(&Ty::U8), "zeroext i8");
        assert_eq!(c_abi_ret_ty(&Ty::U16), "zeroext i16");
        assert_eq!(c_abi_ret_ty(&Ty::U32), "i32");
        assert_eq!(c_abi_ret_ty(&Ty::Object), "ptr");
    }

    #[test]
    fn static_ground_ctor_layout_and_header() {
        let def = format_ground_ctor_def(
            "@ground.range",
            "internal ",
            0,
            &[
                GroundArg::Tagged(0),
                GroundArg::Tagged(50),
                GroundArg::Tagged(1),
            ],
            &[],
            &[],
        );
        // Header: m_rc=0, m_cs_sz=8 + 3*8 = 32, m_other=3, m_tag=0.
        assert!(def.contains("i32 0, i16 32, i8 3, i8 0"));
        assert!(def.contains("inttoptr (i64 1 to ptr)"));
        assert!(def.contains("inttoptr (i64 101 to ptr)"));
        assert!(def.contains("inttoptr (i64 3 to ptr)"));
        assert!(def.contains("align 8"));
    }

    #[test]
    fn static_ground_extracts_ctor_and_name_hash() {
        let world = ExeWorld::default();
        let mut static_ground = FxHashMap::default();
        let mut ground_info = FxHashMap::default();
        let s1 = ExeName::from_strs(&["s1"]);
        let s2 = ExeName::from_strs(&["s2"]);
        static_ground.insert(s1.clone(), "@ground.s1".to_owned());
        ground_info.insert(s1.clone(), GroundInfo::String("Lean".to_owned()));
        static_ground.insert(s2.clone(), "@ground.s2".to_owned());
        ground_info.insert(s2.clone(), GroundInfo::String("Expr".to_owned()));

        let code = Code {
            params: Vec::new(),
            nvars: 3,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(0, Ty::Object, Expr::Fap(0, vec![])),
                    Instr::VDecl(1, Ty::Object, Expr::Fap(1, vec![])),
                    Instr::VDecl(2, Ty::Object, Expr::Fap(2, vec![Arg::Var(0), Arg::Var(1)])),
                ],
                term: Box::new(Term::Ret(Arg::Var(2))),
            },
        };
        let callees = vec![s1, s2, ExeName::from_strs(&["Lean", "Name", "mkStr2"])];
        let obj = try_extract_ground(&code, &callees, &world, &static_ground, &ground_info)
            .expect("expected Name.mkStr2 ground expr");
        let GroundObj::NameChain(segs) = obj else {
            panic!("expected NameChain");
        };
        assert_eq!(segs.len(), 2);
        let h1 = lean_rt::name::mix_hash(1723, lean_rt::name::string_hash(b"Lean"));
        let h2 = lean_rt::name::mix_hash(h1, lean_rt::name::string_hash(b"Expr"));
        assert_eq!(segs[0], ("@ground.s1".to_owned(), h1));
        assert_eq!(segs[1], ("@ground.s2".to_owned(), h2));
    }

    #[test]
    fn all_emitted_module_defines_carry_probe_stack() {
        let world = ExeWorld::default();
        let info = ExeModuleInfo {
            module_name: ExeName::from_strs(&["Main"]),
            pkg: None,
            is_module: true,
            uses_lean_pkg: false,
            imports: Vec::new(),
            decls: Vec::new(),
            meta_decls: FxHashSet::default(),
            inits: Vec::new(),
            exports: Vec::new(),
            closed_terms: FxHashSet::default(),
            main_info: Some((1, false)),
            fingerprint: [0u8; 32],
        };
        let ir = emit_exe_module(&info, &world);
        assert!(ir.contains("define dso_local i32 @main("));
        assert!(ir.contains("define internal ptr @run_main("));
        assert!(ir.contains("define dso_local ptr @initialize_Main("));
        assert!(ir.contains("define dso_local ptr @runtime_initialize_Main("));
        assert!(ir.contains("define dso_local ptr @meta_initialize_Main("));
        let defs: Vec<&str> = ir.lines().filter(|l| l.starts_with("define ")).collect();
        assert!(defs.len() >= 9, "expected prelude + module defines, got {}", defs.len());
        for line in defs {
            assert!(
                line.contains("\"probe-stack\"=\"inline-asm\""),
                "missing stack probe attribute on: {line}"
            );
        }
    }

    #[test]
    fn dec_ref_known_and_split_scalar_checks_in_exe_fun() {
        let world = ExeWorld::default();
        let mut m = ModuleEmitter::new(&world, "Test".to_owned());
        let me = ExeName::from_strs(&["Test", "f"]);
        let nat_add = ExeName::from_strs(&["Nat", "add"]);
        let callees = vec![CalleeTarget::Normal(nat_add.clone())];
        let make_fun = |m: &mut ModuleEmitter<'_>, code: &Code| {
            let mut f = ExeFun {
                m,
                me_target: CalleeTarget::Normal(me.clone()),
                callees: &callees,
                code,
                var_is_ptr: vec![true; code.nvars as usize],
                known_ctor_objs: vec![None; code.nvars as usize],
                nparams: 2,
                ret_ty: Ty::Object,
                ret_c_abi: false,
                out: String::from("start:\n"),
                cur_block: String::from("start"),
                tmp: 0,
                label: 0,
                buf: 0,
                wide_tail: false,
            };
            f.emit_block(&code.body);
            f.out
        };

        // 1. Multi-arm scoping: two heap arms with different counts (2 and 3) plus a scalar arm,
        //    each decrementing the scrutinee (`Dec(0, 1, false)`).
        let code_case = Code {
            params: vec![0, 1],
            nvars: 3,
            jps: Vec::new(),
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Case(
                    Obj::<lean_rt::views::Name>::anonymous_impl(),
                    0,
                    Ty::Object,
                    vec![
                        (
                            Some(0),
                            Some(2),
                            Block {
                                instrs: vec![Instr::Dec(0, 1, false)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            Some(3),
                            Block {
                                instrs: vec![Instr::Dec(0, 1, false)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(2),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(0, 1, false)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                    ],
                )),
            },
        };
        let ir_case = make_fun(&mut m, &code_case);
        assert_eq!(ir_case.matches("call void @lean_free_object").count(), 2, "{ir_case}");
        assert_eq!(ir_case.matches("call void @lean_dec(ptr ").count(), 5, "{ir_case}");
        // Two `dec_ref_known` fallbacks plus one plain `lean_dec_ref` in the scalar arm.
        assert_eq!(ir_case.matches("call void @lean_dec_ref(ptr ").count(), 3, "{ir_case}");
        assert!(ir_case.contains(r#"call void @llvm.assume(i1 true) [ "align"(ptr "#), "{ir_case}");

        // 1b. Join-point scoping: a `Dec` in a join-point body jumped to from a heap arm must
        //     not inherit the arm's known object count and must emit plain `lean_dec_ref`.
        let code_jp = Code {
            params: vec![0, 1],
            nvars: 3,
            jps: vec![JoinPoint {
                params: Vec::new(),
                body: Block {
                    instrs: vec![Instr::Dec(0, 1, false)],
                    term: Box::new(Term::Ret(Arg::Var(1))),
                },
            }],
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Case(
                    Obj::<lean_rt::views::Name>::anonymous_impl(),
                    0,
                    Ty::Object,
                    vec![
                        (
                            Some(0),
                            Some(2),
                            Block {
                                instrs: Vec::new(),
                                term: Box::new(Term::Jmp(0, Vec::new())),
                            },
                        ),
                        (
                            None,
                            None,
                            Block {
                                instrs: Vec::new(),
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                    ],
                )),
            },
        };
        let mut f_jp = ExeFun {
            m: &mut m,
            me_target: CalleeTarget::Normal(me.clone()),
            callees: &callees,
            code: &code_jp,
            var_is_ptr: vec![true; code_jp.nvars as usize],
            known_ctor_objs: vec![None; code_jp.nvars as usize],
            nparams: 2,
            ret_ty: Ty::Object,
            ret_c_abi: false,
            out: String::from("start:\n"),
            cur_block: String::from("start"),
            tmp: 0,
            label: 0,
            buf: 0,
            wide_tail: false,
        };
        f_jp.emit_block(&code_jp.body);
        for (j, jp) in code_jp.jps.iter().enumerate() {
            f_jp.known_ctor_objs.fill(None);
            f_jp.begin(&format!("jp{j}"));
            f_jp.emit_block(&jp.body);
        }
        let jp_ir = f_jp.out.split("jp0:\n").nth(1).expect("jp0 label");
        assert_eq!(jp_ir.matches("call void @lean_free_object").count(), 0, "{jp_ir}");
        assert_eq!(jp_ir.matches("call void @lean_dec_ref(ptr ").count(), 1, "{jp_ir}");

        // 1c. Nested `Case` scoping: an inner arm that rebinds the scrutinee's count (to 4) must
        //     restore the outer arm's count (2) for sibling arms inside the outer arm.
        let code_nested = Code {
            params: vec![0, 1],
            nvars: 3,
            jps: Vec::new(),
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Case(
                    Obj::<lean_rt::views::Name>::anonymous_impl(),
                    0,
                    Ty::Object,
                    vec![
                        (
                            Some(0),
                            Some(2),
                            Block {
                                instrs: Vec::new(),
                                term: Box::new(Term::Case(
                                    Obj::<lean_rt::views::Name>::anonymous_impl(),
                                    0,
                                    Ty::Object,
                                    vec![
                                        (
                                            Some(0),
                                            Some(4),
                                            Block {
                                                instrs: vec![Instr::Dec(0, 1, false)],
                                                term: Box::new(Term::Ret(Arg::Var(1))),
                                            },
                                        ),
                                        (
                                            None,
                                            None,
                                            Block {
                                                instrs: vec![Instr::Dec(0, 1, false)],
                                                term: Box::new(Term::Ret(Arg::Var(1))),
                                            },
                                        ),
                                    ],
                                )),
                            },
                        ),
                        (
                            None,
                            None,
                            Block {
                                instrs: Vec::new(),
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                    ],
                )),
            },
        };
        let ir_nested = make_fun(&mut m, &code_nested);
        assert_eq!(ir_nested.matches("call void @lean_free_object").count(), 2, "{ir_nested}");
        // Inner arm 0 decrements 4 fields; inner default restores outer arm's 2 fields (4 + 2 = 6).
        assert_eq!(ir_nested.matches("call void @lean_dec(ptr ").count(), 6, "{ir_nested}");

        // 2. Heap Ctor followed by `Dec(y, 1, false)` uses `dec_ref_known`, while `Reset` clears it,
        //    and `check=true` or `cnt=2` never uses `dec_ref_known`.
        let code_ctor = Code {
            params: vec![0, 1],
            nvars: 4,
            jps: Vec::new(),
            body: Block {
                instrs: vec![
                    Instr::VDecl(
                        2,
                        Ty::Object,
                        Expr::Ctor(CtorInfo { cidx: 0, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(0)]),
                    ),
                    Instr::Dec(2, 1, false),
                    Instr::Dec(2, 1, true),
                    Instr::Dec(2, 2, false),
                    Instr::VDecl(3, Ty::Object, Expr::Reset(1, 2)),
                    Instr::Dec(2, 1, false),
                ],
                term: Box::new(Term::Ret(Arg::Var(1))),
            },
        };
        let ir_ctor = make_fun(&mut m, &code_ctor);
        assert_eq!(ir_ctor.matches("call void @lean_free_object").count(), 1, "{ir_ctor}");

        // 3. `lean_nat_add` splits its two non-scalar slow blocks so LLVM SimplifyCFG does not
        //    collapse the scalar checks into a `select`.
        let mut f = ExeFun {
            m: &mut m,
            me_target: CalleeTarget::Normal(me.clone()),
            callees: &callees,
            code: &code_ctor,
            var_is_ptr: vec![true; 4],
            known_ctor_objs: vec![None; 4],
            nparams: 2,
            ret_ty: Ty::Object,
            ret_c_abi: false,
            out: String::from("start:\n"),
            cur_block: String::from("start"),
            tmp: 0,
            label: 0,
            buf: 0,
            wide_tail: false,
        };
        let _ = emit_lean_h_inline(&mut f, "lean_nat_add", &["%a".to_owned(), "%b".to_owned()], Ty::Object)
            .expect("lean_nat_add inline");
        assert_eq!(f.out.matches("call ptr @lean_nat_big_add(").count(), 2, "{}", f.out);
    }

    #[test]
    fn inline_c_shim_and_dwarf_debug_info() {
        let shims = vec![
            InlineCShim {
                sym: "__leap_c_inline_Main_customOp".to_owned(),
                params: vec![Ty::U64, Ty::Erased, Ty::U32],
                ret: Ty::U64,
                pattern: "((#1 << 3) ^ (uint64_t)#3 + (uint64_t)(uintptr_t)#2)".to_owned(),
            },
            InlineCShim {
                sym: "__leap_c_inline_Main_voidOp".to_owned(),
                params: vec![Ty::Object],
                ret: Ty::Void,
                pattern: "lean_dec(#1)".to_owned(),
            },
        ];
        let c_src = render_inline_c_shims(&shims);
        assert!(c_src.contains("#include <lean/lean.h>"), "{c_src}");
        assert!(
            c_src.contains("LEAN_EXPORT uint64_t __leap_c_inline_Main_customOp(uint64_t x_0, uint32_t x_2)"),
            "{c_src}"
        );
        assert!(
            c_src.contains("((x_0 << 3) ^ (uint64_t)x_2 + (uint64_t)(uintptr_t)lean_box(0))"),
            "{c_src}"
        );
        assert!(
            c_src.contains("LEAN_EXPORT void __leap_c_inline_Main_voidOp(lean_object* x_0) { lean_dec(x_0); }"),
            "{c_src}"
        );

        let sample_ir = "define dso_local i64 @t_foo(i64 %x) nounwind {\nentry:\n  %r = call i64 @t_bar(i64 %x)\n  ret i64 %r\n}\n!0 = !{!\"branch_weights\", i32 1000, i32 1}\n!1 = !{!\"branch_weights\", i32 1, i32 1000}\n";
        let dbg_ir = attach_dwarf_debug_info(sample_ir, "Foo.Bar");
        assert!(dbg_ir.contains("define dso_local i64 @t_foo(i64 %x) nounwind !dbg !8 {"), "{dbg_ir}");
        assert!(dbg_ir.contains("!2 = distinct !DICompileUnit("), "{dbg_ir}");
        assert!(dbg_ir.contains("%r = call i64 @t_bar(i64 %x), !dbg !9"), "{dbg_ir}");
        assert!(dbg_ir.contains("!DIFile(filename: \"Foo/Bar.lean\", directory: \".\")"), "{dbg_ir}");
        assert!(dbg_ir.contains("!DISubprogram(name: \"t_foo\", linkageName: \"t_foo\""), "{dbg_ir}");
    }

    #[test]
    fn public_c_alias_and_non_exact_noinline() {
        let mk_head = |ptys: &[Ty], ret: Ty| {
            DeclHead::new(
                Ref::scalar(0).downcast().expect("anonymous Name"),
                ptys.iter()
                    .enumerate()
                    .map(|(i, &ty)| Param {
                        x: i as u32,
                        ty,
                        borrow: false,
                    })
                    .collect(),
                ret,
                None,
            )
        };
        let nm = ExeName::from_strs(&["Test", "f"]);
        let mut shims = BTreeSet::new();

        // Exact-ABI (1..=6 ptr/u64/usize params and ptr/u64/usize return) emits a symbol alias.
        let mut out = String::new();
        let h_exact = mk_head(&[Ty::Object, Ty::U64], Ty::Object);
        assert!(can_alias_public_c(&h_exact));
        emit_public_c_wrapper(&mut out, &mut shims, &nm, "l_Test_f", &h_exact, true);
        assert_eq!(out, "@l_Test_f = dso_local alias i8, ptr @t_Test_f\n");

        // Narrow scalar param/return, Void param, or wide arity (> reg_limit) emits a wrapper:
        // large bodies get `noinline` so `opt -O3` never duplicates `@t_*`, small ones stay inlineable.
        for h_non_exact in [
            mk_head(&[Ty::U8], Ty::Object),
            mk_head(&[Ty::Object], Ty::U8),
            mk_head(&[Ty::Object, Ty::Void], Ty::Object),
            mk_head(&[Ty::Float], Ty::Float),
            mk_head(&[Ty::Object; 9], Ty::Object),
        ] {
            assert!(!can_alias_public_c(&h_non_exact));
            let mut w_large = String::new();
            emit_public_c_wrapper(&mut w_large, &mut shims, &nm, "l_Test_f", &h_non_exact, true);
            assert!(w_large.contains("define dso_local "), "{w_large}");
            assert!(w_large.contains(") noinline\n"), "{w_large}");
            assert!(!w_large.contains(" alias "), "{w_large}");

            let mut w_small = String::new();
            emit_public_c_wrapper(&mut w_small, &mut shims, &nm, "l_Test_f", &h_non_exact, false);
            assert!(w_small.contains("define dso_local "), "{w_small}");
            assert!(!w_small.contains(") noinline\n"), "{w_small}");
        }
    }

    #[test]
    fn scan_at_symbols_skips_string_literals_and_defined_symbols() {
        let mut decls: FxHashMap<&str, &str> = FxHashMap::default();
        decls.insert("str.abc.0", "@str.abc.0 = external dso_local hidden constant i8\n");
        decls.insert("t_foo", "declare dso_local hidden ptr @t_foo(ptr) nounwind\n");
        decls.insert("t_bar", "declare dso_local hidden ptr @t_bar(ptr) nounwind\n");
        let mut defined: FxHashSet<&str> = FxHashSet::default();
        defined.insert("t_foo");
        let text = concat!(
            "@s = constant [16 x i8] c\"ignore@t_bar\\00\\00\\00\\00\"\n",
            "define ptr @t_foo(ptr %x) {\n",
            "  %a = call ptr @t_foo(ptr @str.abc.0)\n",
            "  ret ptr %a\n",
            "}\n"
        );
        let mut out: BTreeSet<&str> = BTreeSet::new();
        scan_at_symbols(text, &decls, &defined, &mut out);
        assert!(out.contains("str.abc.0"), "{out:?}");
        assert!(!out.contains("t_foo"), "defined locally: {out:?}");
        assert!(!out.contains("t_bar"), "inside c\"...\" literal: {out:?}");
    }

    #[test]
    fn contiguous_partition_preserves_declaration_order_and_cold_init_filter() {
        // Adjacent items (e.g. a function and its `_lam`/`_spec`/`match` helpers) stay contiguous.
        let lens = [400, 120, 80, 900, 100, 50, 500, 200];
        let bins = partition_contiguous_lengths(&lens, 3);
        assert_eq!(bins.len(), 3, "{bins:?}");
        let flat: Vec<usize> = bins.iter().flatten().copied().collect();
        assert_eq!(flat, (0..lens.len()).collect::<Vec<_>>());
        for b in &bins {
            assert!(!b.is_empty());
            for w in b.windows(2) {
                assert_eq!(w[1], w[0] + 1, "bin must be contiguous: {b:?}");
            }
        }

        // Only straight-line 0-param Lean IR initializers go to cold `-O0`; Lean-level control
        // flow (join points / loops or `Case` branches) stays in `-O3`.
        let straight = Code {
            params: Vec::new(),
            nvars: 1,
            jps: Vec::new(),
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Ret(Arg::Var(0))),
            },
        };
        let with_jp = Code {
            params: Vec::new(),
            nvars: 1,
            jps: vec![lean_rt::ir::JoinPoint {
                params: Vec::new(),
                body: Block {
                    instrs: Vec::new(),
                    term: Box::new(Term::Ret(Arg::Var(0))),
                },
            }],
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Jmp(0, Vec::new())),
            },
        };
        let with_case = Code {
            params: Vec::new(),
            nvars: 1,
            jps: Vec::new(),
            body: Block {
                instrs: Vec::new(),
                term: Box::new(Term::Case(
                    lean_rt::obj::Obj::scalar(0)
                        .downcast()
                        .expect("anonymous Name"),
                    0,
                    Ty::Object,
                    Vec::new(),
                )),
            },
        };
        assert!(is_straight_line_closed_init(0, &straight));
        assert!(!is_straight_line_closed_init(1, &straight));
        assert!(!is_straight_line_closed_init(0, &with_jp));
        assert!(!is_straight_line_closed_init(0, &with_case));

        // Split config depends solely on optimization level.
        assert!(CguSplitConfig::for_opt_level(None).split_cold);
        assert!(CguSplitConfig::for_opt_level(Some("-O3")).split_cold);
        assert!(!CguSplitConfig::for_opt_level(Some("-Os")).split_cold);
        assert!(!CguSplitConfig::for_opt_level(Some("-Oz")).split_cold);
    }

    #[test]
    fn lean_nat_add_and_sub_operate_on_tagged_scalars() {
        for sym in ["lean_nat_sub", "lean_nat_pred"] {
            let ir = test_emit_lean_h_inline_ir(sym).expect("inline IR emitted");
            assert!(ir.contains("xor i64"), "{sym}: expected tagged xor:\n{ir}");
            assert!(ir.contains("icmp ult i64"), "{sym}: expected unsigned lt:\n{ir}");
            assert!(ir.contains("sub i64"), "{sym}: expected tagged sub:\n{ir}");
            assert!(ir.contains("select i1"), "{sym}: expected saturating select:\n{ir}");
            assert!(!ir.contains("lshr"), "{sym}: unexpected unbox shift:\n{ir}");
            assert!(!ir.contains("shl"), "{sym}: unexpected rebox shift:\n{ir}");
        }
        let add_ir = test_emit_lean_h_inline_ir("lean_nat_add").expect("inline IR emitted");
        assert!(add_ir.contains("xor i64"), "lean_nat_add: expected tagged xor:\n{add_ir}");
        assert!(
            add_ir.contains("@llvm.uadd.with.overflow.i64"),
            "lean_nat_add: expected uadd.with.overflow:\n{add_ir}"
        );
        assert!(!add_ir.contains("shl"), "lean_nat_add: unexpected rebox shift:\n{add_ir}");

        // Verify both tagged formulas across small, mid-range, and boundary scalar `Nat` values.
        let vals = [
            0u64,
            1,
            2,
            3,
            7,
            (1u64 << 32) - 1,
            1u64 << 32,
            (1u64 << 62) - 1,
            1u64 << 62,
            MAX_SMALL_NAT - 2,
            MAX_SMALL_NAT - 1,
            MAX_SMALL_NAT,
        ];
        for n1 in vals {
            for n2 in vals {
                let t1 = (n1 << 1) | 1;
                let t2 = (n2 << 1) | 1;
                let even_b = t2 ^ 1;
                // Tagged saturating subtraction
                let got_sub = if t1 < even_b { 1 } else { t1.wrapping_sub(even_b) };
                let want_sub = (n1.saturating_sub(n2) << 1) | 1;
                assert_eq!(got_sub, want_sub, "sub n1={n1}, n2={n2}");
                // Tagged overflowing addition
                let (got_sum, got_ov) = t1.overflowing_add(even_b);
                let exact = (n1 as u128) + (n2 as u128);
                let want_ov = exact > MAX_SMALL_NAT as u128;
                assert_eq!(got_ov, want_ov, "add ov n1={n1}, n2={n2}");
                if !want_ov {
                    assert_eq!(got_sum, ((exact as u64) << 1) | 1, "add fit n1={n1}, n2={n2}");
                } else {
                    assert_eq!((t1 >> 1) + (t2 >> 1), exact as u64, "add big n1={n1}, n2={n2}");
                }
            }
        }
    }
}

#[cfg(test)]
pub(crate) fn test_emit_lean_h_inline_ir(c_sym: &str) -> Option<String> {
    let world = ExeWorld::default();
    let mut m = ModuleEmitter::new(&world, "Test".to_owned());
    let me = ExeName::from_strs(&["Test", "inlineProbe"]);
    let callees: Vec<CalleeTarget> = Vec::new();
    let code = Code {
        params: vec![0, 1, 2, 3],
        nvars: 4,
        jps: Vec::new(),
        body: Block {
            instrs: Vec::new(),
            term: Box::new(Term::Ret(Arg::Var(0))),
        },
    };
    let mut f = ExeFun {
        m: &mut m,
        me_target: CalleeTarget::Normal(me),
        callees: &callees,
        code: &code,
        var_is_ptr: vec![false; 4],
        known_ctor_objs: vec![None; 4],
        nparams: 4,
        ret_ty: Ty::Object,
        ret_c_abi: false,
        out: String::from("start:\n"),
        cur_block: String::from("start"),
        tmp: 0,
        label: 0,
        buf: 0,
        wide_tail: false,
    };
    let dummy_args = [
        "%a0".to_owned(),
        "%a1".to_owned(),
        "%a2".to_owned(),
        "%a3".to_owned(),
    ];
    emit_lean_h_inline(&mut f, c_sym, &dummy_args, Ty::Object).map(|_| f.out)
}
