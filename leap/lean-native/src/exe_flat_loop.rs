//! Intra-module loop-state flattening (`@fl_<mangled>`) for standalone direct-LLVM executables
//! (`#![forbid(unsafe_code)]`).
//!
//! Ordinary Lean `for` loops with 2+ `let mut` variables (or `structure`/`Prod` accumulators)
//! compile to a private self-tail-recursive loop `L(..., range, state, idx)` where `state` is a
//! tree of heap-allocated `MProd`/`Prod`/user `structure` constructors with boxed scalar leaves
//! (`Box(U64)`, `Box(Float)`, `Box(U32)`, ...), and `range` is a read-only `Std.Range` heap
//! constructor.
//!
//! For each eligible self-tail-recursive function `L` with at least one same-module caller `P`,
//! this pass:
//! 1. Verifies every `IsShared(x)` on a candidate virtual node belongs to an exact, semantically
//!    equivalent `ExpandResetReuse` reset+reuse pattern (rejecting arbitrary `IsShared` uses).
//! 2. Infers a maximal fixed-tag `FlatShape` tree for loop-carried state parameters and read-only
//!    field slots for loop-invariant borrowed `Ctor` parameters, pruning any sub-node that escapes.
//! 3. Rewrites `L` into a module-private `internal` worker `@fl_<mangled>` taking unboxed leaf
//!    parameters and returning unboxed return leaves (as an LLVM multi-value struct `{ ... }` when
//!    there are multiple leaves), collapses single-predecessor folded reset/reuse join points,
//!    cancels adjacent `Inc`/`Dec` pairs on real heap leaves before user code so exclusivity is
//!    preserved, and verifies `lean_rt::ownership::check_with_budget == Ok(true)`.
//! 4. Rewrites eligible same-module callers `P` to elide local `range`/`s0` allocations, unpack
//!    returned leaves without boxing where possible, enforces the strict 0-iteration allocation
//!    bound `added_after <= saved_before` (so no path ever allocates or counts more heartbeats than
//!    stock), and verifies `P` with `lean_rt::ownership::check_with_budget == Ok(true)`.
//!
//! Original `@t_<mangled>` and public C-ABI symbols are untouched, so cross-module ABIs, `.o`
//! world summaries, and external/closure callers are completely unaffected.
#![forbid(unsafe_code)]

use crate::exe_meta::ExeName;
use lean_rt::ir::{Arg, Block, Code, CtorInfo, DeclHead, Expr, Instr, JoinPoint, Param, Term, Ty};
use lean_rt::ownership;
use rustc_hash::{FxHashMap, FxHashSet};

const MAX_SHAPE_DEPTH: usize = 8;
const MAX_FLAT_LEAVES: usize = 12;
const MAX_TOTAL_PARAMS: usize = 20;
const MAX_FN_INSTRS: usize = 4000;
const OWNERSHIP_BUDGET: u32 = 16_384;

/// A private intra-module flattened loop worker `@fl_<mangled>`.
pub struct FlatWorker {
    pub sym: String,
    pub orig_name: ExeName,
    pub params: Vec<Param>,
    pub ret_tys: Vec<Ty>,
    pub code: Code,
    /// Callee table indices for `code`: maps each `Fap(k, _)` / `Pap(k, _)` in `code` to either
    /// an original module callee index, this flat worker (self-tail-call), or another flat worker.
    pub callee_map: Vec<FlatCalleeRef>,
}

/// How an `Expr::Fap(k, _)` / `Expr::Pap(k, _)` in a flat worker or rewritten caller resolves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlatCalleeRef {
    /// Original index into the module's `callees.names` table.
    Normal(u32),
    /// Call to `FlatPlan::workers[idx]`.
    FlatWorker(usize),
    /// Multi-value return sentinel (`r = Fap(FlatRetMulti, [leaf_0, ..., leaf_{k-1}]); Ret(r)`).
    FlatRetMulti,
}

/// Result of intra-module loop-state flattening for one module.
pub struct FlatPlan {
    pub workers: Vec<FlatWorker>,
    /// Rewritten caller bodies keyed by index in `fdecls`: `(new_code, callee_map)`.
    pub rewritten_callers: FxHashMap<usize, (Code, Vec<FlatCalleeRef>)>,
}

/// Fixed-tag representation of a virtualized constructor tree or boxed scalar.
#[derive(Clone, Debug)]
pub enum FlatShape {
    Leaf(Ty),
    BoxedScalar(Ty),
    Ctor {
        info: CtorInfo,
        obj_fields: Vec<FlatShape>,
        u_fields: u32,
        s_fields: Vec<(u32, Ty)>,
    },
}

impl PartialEq for FlatShape {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (FlatShape::Leaf(a), FlatShape::Leaf(b)) => a == b,
            (FlatShape::BoxedScalar(a), FlatShape::BoxedScalar(b)) => a == b,
            (
                FlatShape::Ctor {
                    info: i1,
                    obj_fields: o1,
                    u_fields: u1,
                    s_fields: s1,
                },
                FlatShape::Ctor {
                    info: i2,
                    obj_fields: o2,
                    u_fields: u2,
                    s_fields: s2,
                },
            ) => ctor_info_eq(i1, i2) && u1 == u2 && s1 == s2 && o1 == o2,
            _ => false,
        }
    }
}

impl Eq for FlatShape {}

impl FlatShape {
    fn is_virtual(&self) -> bool {
        !matches!(self, FlatShape::Leaf(_))
    }

    fn leaf_tys(&self, out: &mut Vec<Ty>) {
        match self {
            FlatShape::Leaf(ty) => out.push(*ty),
            FlatShape::BoxedScalar(ty) => out.push(*ty),
            FlatShape::Ctor {
                obj_fields,
                u_fields,
                s_fields,
                ..
            } => {
                for f in obj_fields {
                    f.leaf_tys(out);
                }
                for _ in 0..*u_fields {
                    out.push(Ty::USize);
                }
                for &(_, ty) in s_fields {
                    out.push(ty);
                }
            }
        }
    }

    fn leaf_count(&self) -> usize {
        match self {
            FlatShape::Leaf(_) | FlatShape::BoxedScalar(_) => 1,
            FlatShape::Ctor {
                obj_fields,
                u_fields,
                s_fields,
                ..
            } => {
                obj_fields.iter().map(FlatShape::leaf_count).sum::<usize>()
                    + *u_fields as usize
                    + s_fields.len()
            }
        }
    }

    /// Number of heap allocations required to materialize this shape (`Ctor`s + heap-boxed scalars).
    fn heap_allocs(&self) -> usize {
        match self {
            FlatShape::Leaf(_) => 0,
            FlatShape::BoxedScalar(ty) => usize::from(is_heap_boxed_scalar(*ty)),
            FlatShape::Ctor { obj_fields, .. } => {
                1 + obj_fields.iter().map(FlatShape::heap_allocs).sum::<usize>()
            }
        }
    }

    fn meet(&self, other: &FlatShape) -> FlatShape {
        match (self, other) {
            (FlatShape::BoxedScalar(a), FlatShape::BoxedScalar(b)) if a == b => {
                FlatShape::BoxedScalar(*a)
            }
            (
                FlatShape::Ctor {
                    info: i1,
                    obj_fields: o1,
                    u_fields: u1,
                    s_fields: s1,
                },
                FlatShape::Ctor {
                    info: i2,
                    obj_fields: o2,
                    u_fields: u2,
                    s_fields: s2,
                },
            ) if ctor_info_eq(i1, i2) && u1 == u2 && s1 == s2 && o1.len() == o2.len() => {
                FlatShape::Ctor {
                    info: i1.clone(),
                    obj_fields: o1.iter().zip(o2).map(|(a, b)| a.meet(b)).collect(),
                    u_fields: *u1,
                    s_fields: s1.clone(),
                }
            }
            _ => FlatShape::Leaf(Ty::Object),
        }
    }

    fn prune_path(&mut self, path: &[u32]) -> bool {
        if path.is_empty() {
            if self.is_virtual() {
                *self = FlatShape::Leaf(Ty::Object);
                return true;
            }
            return false;
        }
        if let FlatShape::Ctor { obj_fields, .. } = self
            && let Some(child) = obj_fields.get_mut(path[0] as usize)
        {
            return child.prune_path(&path[1..]);
        }
        false
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum ReadSlot {
    Obj(u32, u8),
    USize(u32),
    Scalar(u32, u32, u8),
}

impl ReadSlot {
    fn ty(self) -> Ty {
        match self {
            ReadSlot::Obj(_, code) | ReadSlot::Scalar(_, _, code) => ty_from_u8(code),
            ReadSlot::USize(_) => Ty::USize,
        }
    }
}

fn ty_to_u8(ty: Ty) -> u8 {
    match ty {
        Ty::Float => 0,
        Ty::U8 => 1,
        Ty::U16 => 2,
        Ty::U32 => 3,
        Ty::U64 => 4,
        Ty::USize => 5,
        Ty::Erased => 6,
        Ty::Object => 7,
        Ty::TObject => 8,
        Ty::Float32 => 9,
        Ty::Struct => 10,
        Ty::Union => 11,
        Ty::Tagged => 12,
        Ty::Void => 13,
    }
}

fn ty_from_u8(c: u8) -> Ty {
    match c {
        0 => Ty::Float,
        1 => Ty::U8,
        2 => Ty::U16,
        3 => Ty::U32,
        4 => Ty::U64,
        5 => Ty::USize,
        6 => Ty::Erased,
        7 => Ty::Object,
        8 => Ty::TObject,
        9 => Ty::Float32,
        10 => Ty::Struct,
        11 => Ty::Union,
        12 => Ty::Tagged,
        _ => Ty::Void,
    }
}

fn ctor_info_eq(a: &CtorInfo, b: &CtorInfo) -> bool {
    a.cidx == b.cidx && a.size == b.size && a.usize == b.usize && a.ssize == b.ssize
}

fn is_boxable_scalar(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::USize | Ty::Float | Ty::Float32
    )
}

fn is_heap_boxed_scalar(ty: Ty) -> bool {
    matches!(ty, Ty::U64 | Ty::USize | Ty::Float | Ty::Float32)
}

fn scalar_byte_width(ty: Ty) -> Option<u32> {
    match ty {
        Ty::U8 => Some(1),
        Ty::U16 => Some(2),
        Ty::U32 | Ty::Float32 => Some(4),
        Ty::U64 | Ty::USize | Ty::Float => Some(8),
        _ => None,
    }
}

fn is_counted_ty(ty: Ty) -> bool {
    ty.is_obj() && !matches!(ty, Ty::Tagged)
}

fn validate_s_fields(ssize: u32, fields: &[(u32, Ty)]) -> bool {
    let mut prev_end = 0u32;
    for &(off, ty) in fields {
        let Some(w) = scalar_byte_width(ty) else {
            return false;
        };
        let Some(end) = off.checked_add(w) else {
            return false;
        };
        if end > ssize || off < prev_end {
            return false;
        }
        prev_end = end;
    }
    true
}

fn count_block_instrs(b: &Block) -> usize {
    let mut n = b.instrs.len() + 1;
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, sub) in alts {
            n += count_block_instrs(sub);
        }
    }
    n
}

fn count_code_instrs(code: &Code) -> usize {
    let mut n = count_block_instrs(&code.body);
    for jp in &code.jps {
        n += count_block_instrs(&jp.body);
    }
    n
}

fn check_ssa_unique(head: &DeclHead, code: &Code) -> bool {
    let mut seen = FxHashSet::default();
    for p in &head.params {
        if !seen.insert(p.x) {
            return false;
        }
    }
    for jp in &code.jps {
        for p in &jp.params {
            if !seen.insert(p.x) {
                return false;
            }
        }
    }
    fn walk(b: &Block, seen: &mut FxHashSet<u32>) -> bool {
        for ins in &b.instrs {
            if let Instr::VDecl(x, _, _) = ins
                && !seen.insert(*x)
            {
                return false;
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                if !walk(sub, seen) {
                    return false;
                }
            }
        }
        true
    }
    if !walk(&code.body, &mut seen) {
        return false;
    }
    for jp in &code.jps {
        if !walk(&jp.body, &mut seen) {
            return false;
        }
    }
    true
}

fn collect_var_tys(params: &[Param], code: &Code) -> FxHashMap<u32, Ty> {
    let mut map = FxHashMap::default();
    for p in params {
        map.insert(p.x, p.ty);
    }
    for jp in &code.jps {
        for p in &jp.params {
            map.insert(p.x, p.ty);
        }
    }
    fn walk(b: &Block, map: &mut FxHashMap<u32, Ty>) {
        for ins in &b.instrs {
            if let Instr::VDecl(x, ty, _) = ins {
                map.insert(*x, *ty);
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                walk(sub, map);
            }
        }
    }
    walk(&code.body, &mut map);
    for jp in &code.jps {
        walk(&jp.body, &mut map);
    }
    map
}

/// Definition info for SSA variables, including `USet`/`SSet` fields collected for local `Ctor`s.
#[derive(Clone, Debug)]
struct LocalCtorDef {
    info: CtorInfo,
    obj_args: Vec<Arg>,
    u_vals: Vec<u32>,
    s_vals: Vec<(u32, Ty, u32)>,
}

#[derive(Clone, Debug)]
enum VarDef {
    Param,
    JpParam(u32, usize),
    Ctor(LocalCtorDef),
    Box(Ty, u32),
    Proj(u32, u32),
    UProj(u32, u32),
    SProj(u32, u32, u32, Ty),
    IsShared(u32),
    Other,
}

/// Collect definitions and local `Ctor` field initializations (`USet`/`SSet`) in `code`.
fn collect_defs(params: &[Param], code: &Code) -> FxHashMap<u32, VarDef> {
    let mut defs = FxHashMap::default();
    for p in params {
        defs.insert(p.x, VarDef::Param);
    }
    for (j, jp) in code.jps.iter().enumerate() {
        for (i, p) in jp.params.iter().enumerate() {
            defs.insert(p.x, VarDef::JpParam(j as u32, i));
        }
    }
    fn walk_block(b: &Block, defs: &mut FxHashMap<u32, VarDef>) {
        // Track local Ctors whose USet/SSet initialization window is still open in this block.
        let mut open_ctors: FxHashMap<u32, (CtorInfo, Vec<Arg>, FxHashMap<u32, u32>, FxHashMap<u32, (Ty, u32)>, bool)> =
            FxHashMap::default();
        let close_var = |x: u32,
                         open: &mut FxHashMap<u32, (CtorInfo, Vec<Arg>, FxHashMap<u32, u32>, FxHashMap<u32, (Ty, u32)>, bool)>,
                         defs: &mut FxHashMap<u32, VarDef>| {
            if let Some((info, obj_args, u_map, s_map, ok)) = open.remove(&x) {
                finalize_ctor(x, info, obj_args, u_map, s_map, ok, defs);
            }
        };
        for ins in &b.instrs {
            match ins {
                Instr::VDecl(x, ty, e) => {
                    // Close any open Ctor referenced by `e`.
                    for r in expr_reads(e) {
                        close_var(r, &mut open_ctors, defs);
                    }
                    match e {
                        Expr::Ctor(info, ys) => {
                            if info.usize == 0 && info.ssize == 0 {
                                defs.insert(
                                    *x,
                                    VarDef::Ctor(LocalCtorDef {
                                        info: info.clone(),
                                        obj_args: ys.clone(),
                                        u_vals: Vec::new(),
                                        s_vals: Vec::new(),
                                    }),
                                );
                            } else {
                                open_ctors.insert(
                                    *x,
                                    (
                                        info.clone(),
                                        ys.clone(),
                                        FxHashMap::default(),
                                        FxHashMap::default(),
                                        true,
                                    ),
                                );
                            }
                        }
                        Expr::Box(bty, u) if is_boxable_scalar(*bty) => {
                            defs.insert(*x, VarDef::Box(*bty, *u));
                        }
                        Expr::Proj(i, y) => {
                            defs.insert(*x, VarDef::Proj(*i, *y));
                        }
                        Expr::UProj(i, y) => {
                            defs.insert(*x, VarDef::UProj(*i, *y));
                        }
                        Expr::SProj(n, off, y) => {
                            defs.insert(*x, VarDef::SProj(*n, *off, *y, *ty));
                        }
                        Expr::IsShared(y) => {
                            defs.insert(*x, VarDef::IsShared(*y));
                        }
                        _ => {
                            defs.insert(*x, VarDef::Other);
                        }
                    }
                }
                Instr::USet(x, i, y) => {
                    close_var(*y, &mut open_ctors, defs);
                    if let Some((info, _, u_map, _, ok)) = open_ctors.get_mut(x) {
                        if *i >= info.size && *i < info.size + info.usize && !u_map.contains_key(i) {
                            u_map.insert(*i, *y);
                        } else {
                            *ok = false;
                        }
                    } else if matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                Instr::SSet(x, n, off, y, ty) => {
                    close_var(*y, &mut open_ctors, defs);
                    if let Some((info, _, _, s_map, ok)) = open_ctors.get_mut(x) {
                        if *n == info.size + info.usize
                            && scalar_byte_width(*ty).is_some()
                            && !s_map.contains_key(off)
                        {
                            s_map.insert(*off, (*ty, *y));
                        } else {
                            *ok = false;
                        }
                    } else if matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                Instr::Set(x, _, a) => {
                    close_var(*x, &mut open_ctors, defs);
                    if let Arg::Var(y) = a {
                        close_var(*y, &mut open_ctors, defs);
                    }
                    // Mutating a previously finalized Ctor invalidates its immutable CtorDef.
                    if matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                Instr::SetTag(x, _) => {
                    close_var(*x, &mut open_ctors, defs);
                    if matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                Instr::Inc(x, _, _) | Instr::Dec(x, _, _) | Instr::Del(x) => {
                    close_var(*x, &mut open_ctors, defs);
                }
            }
        }
        for (x, (info, obj_args, u_map, s_map, ok)) in open_ctors {
            finalize_ctor(x, info, obj_args, u_map, s_map, ok, defs);
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                walk_block(sub, defs);
            }
        }
    }
    fn finalize_ctor(
        x: u32,
        info: CtorInfo,
        obj_args: Vec<Arg>,
        u_map: FxHashMap<u32, u32>,
        s_map: FxHashMap<u32, (Ty, u32)>,
        ok: bool,
        defs: &mut FxHashMap<u32, VarDef>,
    ) {
        if !ok || u_map.len() != info.usize as usize {
            defs.insert(x, VarDef::Other);
            return;
        }
        let mut u_vals = Vec::with_capacity(info.usize as usize);
        for i in info.size..(info.size + info.usize) {
            let Some(&v) = u_map.get(&i) else {
                defs.insert(x, VarDef::Other);
                return;
            };
            u_vals.push(v);
        }
        let mut s_vals: Vec<(u32, Ty, u32)> = s_map
            .into_iter()
            .map(|(off, (ty, v))| (off, ty, v))
            .collect();
        s_vals.sort_by_key(|&(off, _, _)| off);
        let s_shape: Vec<(u32, Ty)> = s_vals.iter().map(|&(off, ty, _)| (off, ty)).collect();
        if !validate_s_fields(info.ssize, &s_shape) {
            defs.insert(x, VarDef::Other);
            return;
        }
        defs.insert(
            x,
            VarDef::Ctor(LocalCtorDef {
                info,
                obj_args,
                u_vals,
                s_vals,
            }),
        );
    }

    walk_block(&code.body, &mut defs);
    for jp in &code.jps {
        walk_block(&jp.body, &mut defs);
    }
    // Any Ctor modified by Set/SetTag/USet/SSet in another block (e.g. inside a JP) is invalidated.
    fn invalidate_mutated(b: &Block, defs: &mut FxHashMap<u32, VarDef>, local_defs: &FxHashSet<u32>) {
        let mut here = local_defs.clone();
        for ins in &b.instrs {
            match ins {
                Instr::VDecl(x, _, _) => {
                    here.insert(*x);
                }
                Instr::Set(x, _, _) | Instr::SetTag(x, _) => {
                    if matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) => {
                    if !here.contains(x) && matches!(defs.get(x), Some(VarDef::Ctor(_))) {
                        defs.insert(*x, VarDef::Other);
                    }
                }
                _ => {}
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                invalidate_mutated(sub, defs, &here);
            }
        }
    }
    let empty = FxHashSet::default();
    invalidate_mutated(&code.body, &mut defs, &empty);
    for jp in &code.jps {
        invalidate_mutated(&jp.body, &mut defs, &empty);
    }
    defs
}

fn expr_reads(e: &Expr) -> Vec<u32> {
    let mut out = Vec::new();
    match e {
        Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => {
            for a in ys {
                if let Arg::Var(v) = a {
                    out.push(*v);
                }
            }
        }
        Expr::Reuse(y, _, _, ys) | Expr::Ap(y, ys) => {
            out.push(*y);
            for a in ys {
                if let Arg::Var(v) = a {
                    out.push(*v);
                }
            }
        }
        Expr::Reset(_, y)
        | Expr::Proj(_, y)
        | Expr::UProj(_, y)
        | Expr::SProj(_, _, y)
        | Expr::Unbox(y)
        | Expr::IsShared(y)
        | Expr::Box(_, y) => out.push(*y),
        Expr::Lit(_) => {}
    }
    out
}

/// Verified `ExpandResetReuse` split for a single `is_sh = IsShared(target)`.
#[derive(Clone, Debug)]
struct ErrSplit {
    target: u32,
    is_sh: u32,
    zero_var: Option<u32>,
    reset_jp: u32,
    tok_idx: usize,
    is_sh_idx: usize,
    tok_param: u32,
    is_sh_param: u32,
    /// Layout `(size, usize, ssize)` required on `target` by all reuse splits.
    req_layout: Option<(u32, u32, u32)>,
    /// Required `cidx` on `target` when any reuse arm omits `SetTag`.
    req_same_cidx: Option<u32>,
    /// Map from `reuse_jp` result param -> `LocalCtorDef` from arm 1 of the verified reuse split.
    reuse_results: FxHashMap<u32, LocalCtorDef>,
}

impl ErrSplit {
    fn compatible_with(&self, info: &CtorInfo) -> bool {
        if let Some((sz, usz, ssz)) = self.req_layout
            && (info.size != sz || info.usize != usz || info.ssize != ssz)
        {
            return false;
        }
        if let Some(cidx) = self.req_same_cidx
            && info.cidx != cidx
        {
            return false;
        }
        true
    }
}

/// Analyze `code` and return all verified `ExpandResetReuse` splits keyed by `is_sh` variable.
fn analyze_err_splits(code: &Code, defs: &FxHashMap<u32, VarDef>) -> FxHashMap<u32, ErrSplit> {
    // Count incoming Jmps per join point.
    let mut jp_preds = vec![0usize; code.jps.len()];
    fn count_jmps(b: &Block, jp_preds: &mut [usize]) {
        match &*b.term {
            Term::Jmp(j, _) => {
                if let Some(c) = jp_preds.get_mut(*j as usize) {
                    *c += 1;
                }
            }
            Term::Case(_, _, _, alts) => {
                for (_, _, sub) in alts {
                    count_jmps(sub, jp_preds);
                }
            }
            _ => {}
        }
    }
    count_jmps(&code.body, &mut jp_preds);
    for jp in &code.jps {
        count_jmps(&jp.body, &mut jp_preds);
    }

    // Collect candidate reset splits from blocks ending in `Case(_, is_sh, Ty::U8, [0, 1])`.
    let mut candidates: Vec<ErrSplit> = Vec::new();
    fn find_reset_splits(
        b: &Block,
        code: &Code,
        defs: &FxHashMap<u32, VarDef>,
        jp_preds: &[usize],
        out: &mut Vec<ErrSplit>,
    ) {
        if let Term::Case(_, scrut, _, alts) = &*b.term
            && let Some(&VarDef::IsShared(target)) = defs.get(scrut)
            && let Some(split) = verify_reset_split(b, *scrut, target, alts, code, defs, jp_preds)
        {
            out.push(split);
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                find_reset_splits(sub, code, defs, jp_preds, out);
            }
        }
    }
    find_reset_splits(&code.body, code, defs, &jp_preds, &mut candidates);
    for jp in &code.jps {
        find_reset_splits(&jp.body, code, defs, &jp_preds, &mut candidates);
    }

    // For each candidate, verify EVERY use of `is_sh`, `tok_param`, and `is_sh_param` in `code`.
    let mut verified = FxHashMap::default();
    for mut cand in candidates {
        if verify_split_all_uses(code, defs, &mut cand) {
            verified.insert(cand.is_sh, cand);
        }
    }
    verified
}

fn verify_reset_split(
    parent_block: &Block,
    is_sh: u32,
    target: u32,
    alts: &[(Option<u32>, Option<u32>, Block)],
    code: &Code,
    defs: &FxHashMap<u32, VarDef>,
    jp_preds: &[usize],
) -> Option<ErrSplit> {
    // `is_sh = IsShared(target)` must be defined in `parent_block` with no intervening mutation
    // or drop of `target`.
    let is_sh_pos = parent_block
        .instrs
        .iter()
        .position(|i| matches!(i, Instr::VDecl(x, _, Expr::IsShared(y)) if *x == is_sh && *y == target))?;
    for ins in &parent_block.instrs[(is_sh_pos + 1)..] {
        match ins {
            Instr::Set(x, _, _)
            | Instr::SetTag(x, _)
            | Instr::USet(x, _, _)
            | Instr::SSet(x, _, _, _, _)
            | Instr::Dec(x, _, _)
            | Instr::Del(x)
                if *x == target =>
            {
                return None;
            }
            Instr::VDecl(_, _, Expr::Reset(_, y) | Expr::Reuse(y, _, _, _)) if *y == target => {
                return None;
            }
            Instr::VDecl(_, _, Expr::Fap(_, ys) | Expr::Pap(_, ys) | Expr::Ap(_, ys))
                if ys.iter().any(|a| matches!(a, Arg::Var(v) if *v == target)) =>
            {
                return None;
            }
            _ => {}
        }
    }

    if alts.len() != 2 {
        return None;
    }
    let (arm0, arm1) = match (&alts[0].0, &alts[1].0) {
        (Some(0), Some(1) | None) => (&alts[0].2, &alts[1].2),
        (Some(1), Some(0) | None) => (&alts[1].2, &alts[0].2),
        _ => return None,
    };

    // arm0 (exclusive): only Proj/UProj/SProj of `target` and `Dec(u, 1, _)` of projections of `target`.
    let mut arm0_projs = FxHashSet::default();
    for ins in &arm0.instrs {
        match ins {
            Instr::VDecl(u, _, Expr::Proj(_, y) | Expr::UProj(_, y) | Expr::SProj(_, _, y))
                if *y == target =>
            {
                arm0_projs.insert(*u);
            }
            Instr::Dec(u, 1, _) if arm0_projs.contains(u) => {}
            _ => return None,
        }
    }
    let Term::Jmp(jp0, args0) = &*arm0.term else {
        return None;
    };

    // arm1 (shared): only Proj/UProj/SProj of `target`, `Inc(u, 1, _)` on projections of `target`,
    // `Dec(target, 1, _)` once, and an optional `zero = Ctor(0, 0, 0, [])` / `Lit(0)` (when Lean
    // passes `Arg::Erased` directly to `resetjp`, no `zero` VDecl is emitted).
    let mut arm1_projs = FxHashSet::default();
    let mut saw_dec_target = false;
    let mut zero_var: Option<u32> = None;
    for ins in &arm1.instrs {
        match ins {
            Instr::VDecl(u, _, Expr::Proj(_, y) | Expr::UProj(_, y) | Expr::SProj(_, _, y))
                if *y == target =>
            {
                arm1_projs.insert(*u);
            }
            Instr::Inc(u, 1, _) => {
                let is_proj_of_target = arm1_projs.contains(u)
                    || matches!(
                        defs.get(u),
                        Some(VarDef::Proj(_, y) | VarDef::UProj(_, y) | VarDef::SProj(_, _, y, _))
                            if *y == target
                    );
                if !is_proj_of_target {
                    return None;
                }
            }
            Instr::Dec(x, 1, _) if *x == target && !saw_dec_target => {
                saw_dec_target = true;
            }
            Instr::VDecl(z, _, Expr::Ctor(ci, ys))
                if ci.cidx == 0 && ci.size == 0 && ci.usize == 0 && ci.ssize == 0 && ys.is_empty() =>
            {
                zero_var = Some(*z);
            }
            Instr::VDecl(z, _, Expr::Lit(lean_rt::ir::Lit::Num(n))) if n.is_scalar() && n.to_u64_wrapping() == 0 => {
                zero_var = Some(*z);
            }
            _ => return None,
        }
    }
    if !saw_dec_target {
        return None;
    }
    let Term::Jmp(jp1, args1) = &*arm1.term else {
        return None;
    };
    if jp0 != jp1 || jp_preds.get(*jp0 as usize).copied() != Some(2) {
        return None;
    }
    let jp = code.jps.get(*jp0 as usize)?;
    if args0.len() != jp.params.len() || args1.len() != jp.params.len() {
        return None;
    }

    let mut tok_idx = None;
    let mut is_sh_idx = None;
    for i in 0..args0.len() {
        match (args0[i], args1[i]) {
            (Arg::Var(a), Arg::Erased) if a == target && tok_idx.is_none() => {
                tok_idx = Some(i);
            }
            (Arg::Var(a), Arg::Var(b))
                if a == target && zero_var == Some(b) && tok_idx.is_none() =>
            {
                tok_idx = Some(i);
            }
            (Arg::Var(a), Arg::Var(b)) if a == is_sh && b == is_sh && is_sh_idx.is_none() => {
                is_sh_idx = Some(i);
            }
            (Arg::Var(a), Arg::Var(b)) if a == b => {}
            (Arg::Erased, Arg::Erased) => {}
            _ => return None,
        }
    }
    let tok_idx = tok_idx?;
    let is_sh_idx = is_sh_idx?;
    Some(ErrSplit {
        target,
        is_sh,
        zero_var,
        reset_jp: *jp0,
        tok_idx,
        is_sh_idx,
        tok_param: jp.params[tok_idx].x,
        is_sh_param: jp.params[is_sh_idx].x,
        req_layout: None,
        req_same_cidx: None,
        reuse_results: FxHashMap::default(),
    })
}

fn verify_split_all_uses(
    code: &Code,
    defs: &FxHashMap<u32, VarDef>,
    cand: &mut ErrSplit,
) -> bool {
    // Walk every block checking all occurrences of `cand.is_sh`, `cand.tok_param`, `cand.is_sh_param`.
    fn walk(
        b: &Block,
        code: &Code,
        defs: &FxHashMap<u32, VarDef>,
        cand: &mut ErrSplit,
        in_reset_parent_arms: bool,
    ) -> bool {
        for ins in &b.instrs {
            match ins {
                Instr::Del(x) if *x == cand.tok_param => {}
                Instr::VDecl(x, _, Expr::IsShared(y)) if *x == cand.is_sh && *y == cand.target => {}
                _ => {
                    if instr_mentions_any(ins, cand.is_sh, cand.tok_param, cand.is_sh_param) {
                        return false;
                    }
                }
            }
        }
        match &*b.term {
            Term::Case(_, scrut, _, alts) if *scrut == cand.is_sh => {
                // Only valid at the reset split itself!
                if alts.len() != 2 {
                    return false;
                }
                for (_, _, sub) in alts {
                    if !walk(sub, code, defs, cand, true) {
                        return false;
                    }
                }
                true
            }
            Term::Case(_, scrut, _, alts) if *scrut == cand.is_sh_param => {
                // Must be a verified reuse split!
                verify_reuse_split(alts, code, defs, cand)
            }
            Term::Case(_, scrut, _, alts) => {
                if *scrut == cand.is_sh || *scrut == cand.tok_param || *scrut == cand.is_sh_param {
                    return false;
                }
                for (_, _, sub) in alts {
                    if !walk(sub, code, defs, cand, false) {
                        return false;
                    }
                }
                true
            }
            Term::Jmp(j, ys) => {
                if in_reset_parent_arms && *j == cand.reset_jp {
                    return true;
                }
                for a in ys {
                    if let Arg::Var(v) = a
                        && (*v == cand.is_sh || *v == cand.tok_param || *v == cand.is_sh_param)
                    {
                        return false;
                    }
                }
                true
            }
            Term::Ret(a) => {
                !matches!(a, Arg::Var(v) if *v == cand.is_sh || *v == cand.tok_param || *v == cand.is_sh_param)
            }
            Term::Unreachable => true,
        }
    }
    if !walk(&code.body, code, defs, cand, false) {
        return false;
    }
    for jp in &code.jps {
        if !walk(&jp.body, code, defs, cand, false) {
            return false;
        }
    }
    true
}

fn instr_mentions_any(ins: &Instr, a: u32, b: u32, c: u32) -> bool {
    let hit = |v: u32| v == a || v == b || v == c;
    match ins {
        Instr::VDecl(_, _, e) => expr_reads(e).into_iter().any(hit),
        Instr::Set(x, _, arg) => hit(*x) || matches!(arg, Arg::Var(v) if hit(*v)),
        Instr::SetTag(x, _) | Instr::Inc(x, _, _) | Instr::Dec(x, _, _) | Instr::Del(x) => hit(*x),
        Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => hit(*x) || hit(*y),
    }
}

fn verify_reuse_split(
    alts: &[(Option<u32>, Option<u32>, Block)],
    code: &Code,
    defs: &FxHashMap<u32, VarDef>,
    cand: &mut ErrSplit,
) -> bool {
    if alts.len() != 2 {
        return false;
    }
    let (r_arm0, r_arm1) = match (&alts[0].0, &alts[1].0) {
        (Some(0), Some(1) | None) => (&alts[0].2, &alts[1].2),
        (Some(1), Some(0) | None) => (&alts[1].2, &alts[0].2),
        _ => return false,
    };

    // r_arm0: only Set/SetTag/USet/SSet on `cand.tok_param`.
    let mut set_obj: FxHashMap<u32, Arg> = FxHashMap::default();
    let mut set_u: FxHashMap<u32, u32> = FxHashMap::default();
    let mut set_s: FxHashMap<(u32, u32), (Ty, u32)> = FxHashMap::default();
    let mut set_tag: Option<u32> = None;
    for ins in &r_arm0.instrs {
        match ins {
            Instr::Set(x, i, a) if *x == cand.tok_param => {
                if matches!(a, Arg::Var(v) if *v == cand.tok_param || *v == cand.is_sh_param || *v == cand.is_sh) {
                    return false;
                }
                set_obj.insert(*i, *a);
            }
            Instr::SetTag(x, c) if *x == cand.tok_param => {
                set_tag = Some(*c);
            }
            Instr::USet(x, i, y) if *x == cand.tok_param => {
                set_u.insert(*i, *y);
            }
            Instr::SSet(x, n, off, y, ty) if *x == cand.tok_param => {
                set_s.insert((*n, *off), (*ty, *y));
            }
            _ => return false,
        }
    }

    // r_arm1: only `fresh = Ctor(info_new, ys)` + USet/SSet on `fresh`.
    let mut fresh_var: Option<(u32, CtorInfo, Vec<Arg>)> = None;
    let mut fresh_u: FxHashMap<u32, u32> = FxHashMap::default();
    let mut fresh_s: FxHashMap<(u32, u32), (Ty, u32)> = FxHashMap::default();
    for ins in &r_arm1.instrs {
        match ins {
            Instr::VDecl(v, _, Expr::Ctor(info, ys)) if fresh_var.is_none() => {
                if ys.len() != info.size as usize {
                    return false;
                }
                for a in ys {
                    if let Arg::Var(y) = a
                        && (*y == cand.tok_param || *y == cand.is_sh_param || *y == cand.is_sh)
                    {
                        return false;
                    }
                }
                fresh_var = Some((*v, info.clone(), ys.clone()));
            }
            Instr::USet(x, i, y) if fresh_var.as_ref().is_some_and(|(v, _, _)| v == x) => {
                fresh_u.insert(*i, *y);
            }
            Instr::SSet(x, n, off, y, ty) if fresh_var.as_ref().is_some_and(|(v, _, _)| v == x) => {
                fresh_s.insert((*n, *off), (*ty, *y));
            }
            _ => return false,
        }
    }
    let Some((fresh, info_new, ys)) = fresh_var else {
        return false;
    };

    // Terminators must match: both Jmp(same jp) or both Ret.
    let res_param = match (&*r_arm0.term, &*r_arm1.term) {
        (Term::Jmp(j0, a0), Term::Jmp(j1, a1)) if j0 == j1 && a0.len() == a1.len() => {
            let mut res_idx = None;
            for i in 0..a0.len() {
                match (a0[i], a1[i]) {
                    (Arg::Var(v0), Arg::Var(v1))
                        if v0 == cand.tok_param && v1 == fresh && res_idx.is_none() =>
                    {
                        res_idx = Some(i);
                    }
                    (Arg::Var(v0), Arg::Var(v1)) if v0 == v1 => {}
                    (Arg::Erased, Arg::Erased) => {}
                    _ => return false,
                }
            }
            let Some(res_idx) = res_idx else {
                return false;
            };
            let Some(jp) = code.jps.get(*j0 as usize) else {
                return false;
            };
            let Some(rp) = jp.params.get(res_idx) else {
                return false;
            };
            Some(rp.x)
        }
        (Term::Ret(Arg::Var(v0)), Term::Ret(Arg::Var(v1)))
            if *v0 == cand.tok_param && *v1 == fresh =>
        {
            None
        }
        _ => return false,
    };

    // Verify tag equivalence.
    if let Some(c) = set_tag {
        if c != info_new.cidx {
            return false;
        }
    } else if let Some(prev) = cand.req_same_cidx {
        if prev != info_new.cidx {
            return false;
        }
    } else {
        cand.req_same_cidx = Some(info_new.cidx);
    }

    // Verify layout consistency across reuse splits of the same reset.
    let layout = (info_new.size, info_new.usize, info_new.ssize);
    if let Some(prev) = cand.req_layout {
        if prev != layout {
            return false;
        }
    } else {
        cand.req_layout = Some(layout);
    }

    // Verify object fields: either overwritten to the exact same Arg in arm0, or unchanged Proj(i, target).
    for (i, &a1) in ys.iter().enumerate() {
        let i_u32 = i as u32;
        if let Some(&a0) = set_obj.get(&i_u32) {
            match (a0, a1) {
                (Arg::Var(v0), Arg::Var(v1)) if v0 == v1 => {}
                (Arg::Erased, Arg::Erased) => {}
                _ => return false,
            }
        } else {
            let Arg::Var(v1) = a1 else {
                return false;
            };
            if !matches!(defs.get(&v1), Some(VarDef::Proj(fi, y)) if *fi == i_u32 && *y == cand.target)
            {
                return false;
            }
        }
    }
    if set_obj.keys().any(|&i| i >= info_new.size) {
        return false;
    }

    // Verify usize fields.
    if fresh_u.len() != info_new.usize as usize {
        return false;
    }
    let mut u_vals = Vec::with_capacity(info_new.usize as usize);
    for i in info_new.size..(info_new.size + info_new.usize) {
        let Some(&y1) = fresh_u.get(&i) else {
            return false;
        };
        if let Some(&y0) = set_u.get(&i) {
            if y0 != y1 {
                return false;
            }
        } else if !matches!(defs.get(&y1), Some(VarDef::UProj(fi, t)) if *fi == i && *t == cand.target)
        {
            return false;
        }
        u_vals.push(y1);
    }
    if set_u.keys().any(|&i| i < info_new.size || i >= info_new.size + info_new.usize) {
        return false;
    }

    // Verify scalar fields.
    let expected_n = info_new.size + info_new.usize;
    for (&(n0, off0), &(ty0, y0)) in &set_s {
        if n0 != expected_n {
            return false;
        }
        let Some(&(ty1, y1)) = fresh_s.get(&(n0, off0)) else {
            return false;
        };
        if ty0 != ty1 || y0 != y1 {
            return false;
        }
    }
    let mut s_vals = Vec::with_capacity(fresh_s.len());
    for (&(n1, off1), &(ty1, y1)) in &fresh_s {
        if n1 != expected_n || scalar_byte_width(ty1).is_none() {
            return false;
        }
        if !set_s.contains_key(&(n1, off1))
            && !matches!(defs.get(&y1), Some(VarDef::SProj(sn, soff, t, sty)) if *sn == n1 && *soff == off1 && *t == cand.target && *sty == ty1)
        {
            return false;
        }
        s_vals.push((off1, ty1, y1));
    }
    s_vals.sort_by_key(|&(off, _, _)| off);
    let s_shape: Vec<(u32, Ty)> = s_vals.iter().map(|&(off, ty, _)| (off, ty)).collect();
    if !validate_s_fields(info_new.ssize, &s_shape) {
        return false;
    }

    if let Some(rp) = res_param {
        cand.reuse_results.insert(
            rp,
            LocalCtorDef {
                info: info_new,
                obj_args: ys,
                u_vals,
                s_vals,
            },
        );
    }
    true
}

/// Summary of how a loop `L` is flattened into `L._flat`.
#[derive(Clone, Debug)]
struct LoopFlatSpec {
    worker_idx: usize,
    /// Original param index -> how it is transformed in `L._flat`.
    param_kinds: Vec<FlatParamKind>,
    /// Return shape of `L` (`Leaf(ret)` if single-value, or `Ctor`/`BoxedScalar` if flat-returned).
    ret_shape: FlatShape,
    /// Flattened return leaf types of `L._flat`.
    ret_tys: Vec<Ty>,
}

#[derive(Clone, Debug)]
enum FlatParamKind {
    Keep,
    ReadOnlyCtor(Vec<ReadSlot>),
    LoopState(FlatShape),
}

impl FlatParamKind {
    fn is_flat(&self) -> bool {
        !matches!(self, FlatParamKind::Keep)
    }
}

/// Run intra-module loop-state flattening over a module's `fdecls`.
pub fn optimize_module<FSig, FOb>(
    fdecls: &[(DeclHead, Code, ExeName)],
    callees: &[ExeName],
    lookup_sig: &FSig,
    lookup_ob: &FOb,
) -> FlatPlan
where
    FSig: Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    FOb: Fn(&ExeName) -> Option<u64>,
{
    let mut plan = FlatPlan {
        workers: Vec::new(),
        rewritten_callers: FxHashMap::default(),
    };
    if fdecls.is_empty() {
        return plan;
    }

    // Map ExeName -> index in `fdecls`, and ExeName -> callee table index `k`.
    let mut decl_by_name: FxHashMap<&ExeName, usize> = FxHashMap::default();
    for (idx, (_, _, name)) in fdecls.iter().enumerate() {
        decl_by_name.insert(name, idx);
    }
    let mut callee_idx_by_name: FxHashMap<&ExeName, u32> = FxHashMap::default();
    for (k, name) in callees.iter().enumerate() {
        callee_idx_by_name.insert(name, k as u32);
    }

    // Find which local functions have at least one same-module non-self caller.
    let mut callers_of: FxHashMap<usize, Vec<usize>> = FxHashMap::default();
    for (caller_idx, (head, code, _)) in fdecls.iter().enumerate() {
        if head.params.is_empty() || count_code_instrs(code) > MAX_FN_INSTRS {
            continue;
        }
        let mut called_locals = FxHashSet::default();
        collect_fap_targets(&code.body, &mut called_locals);
        for jp in &code.jps {
            collect_fap_targets(&jp.body, &mut called_locals);
        }
        for k in called_locals {
            if let Some(cname) = callees.get(k as usize)
                && let Some(&callee_idx) = decl_by_name.get(cname)
                && callee_idx != caller_idx
            {
                callers_of.entry(callee_idx).or_default().push(caller_idx);
            }
        }
    }

    // Order candidate loops bottom-up (inner loops before outer loops) so nested `for` loops
    // flatten cleanly from the inside out.
    let mut loop_order: Vec<usize> = callers_of.keys().copied().collect();
    loop_order.sort_unstable();

    let mut specs_by_decl: FxHashMap<usize, LoopFlatSpec> = FxHashMap::default();
    let mut worker_used: Vec<bool> = Vec::new();

    // First pass: analyze and build verified flat workers for all candidate loops.
    for &decl_idx in &loop_order {
        let (ref head, ref code, ref fname) = fdecls[decl_idx];
        let Some(&self_k) = callee_idx_by_name.get(fname) else {
            continue;
        };
        let worker_idx = plan.workers.len();
        if let Some((spec, worker)) = try_flatten_loop(
            head,
            code,
            fname,
            self_k,
            worker_idx,
            callees,
            lookup_sig,
            lookup_ob,
            &plan.workers,
        ) {
            specs_by_decl.insert(decl_idx, spec);
            plan.workers.push(worker);
            worker_used.push(false);
        }
    }

    if specs_by_decl.is_empty() {
        return plan;
    }

    // Build callee_k -> LoopFlatSpec lookup for caller rewriting.
    let mut spec_by_callee_k: FxHashMap<u32, LoopFlatSpec> = FxHashMap::default();
    for (&decl_idx, spec) in &specs_by_decl {
        let fname = &fdecls[decl_idx].2;
        if let Some(&k) = callee_idx_by_name.get(fname) {
            spec_by_callee_k.insert(k, spec.clone());
        }
    }

    // Second pass: rewrite eligible same-module callers (both top-level callers and outer loops).
    let mut candidate_callers: FxHashSet<usize> = FxHashSet::default();
    for &decl_idx in specs_by_decl.keys() {
        if let Some(cs) = callers_of.get(&decl_idx) {
            candidate_callers.extend(cs.iter().copied());
        }
    }
    let mut sorted_callers: Vec<usize> = candidate_callers.into_iter().collect();
    sorted_callers.sort_unstable();

    for caller_idx in sorted_callers {
        let (ref head, ref code, _) = fdecls[caller_idx];
        if let Some((new_code, callee_map, used_workers)) = try_rewrite_caller(
            head,
            code,
            callees,
            &spec_by_callee_k,
            lookup_sig,
            lookup_ob,
            &plan.workers,
        ) {
            for wi in used_workers {
                worker_used[wi] = true;
            }
            plan.rewritten_callers
                .insert(caller_idx, (new_code, callee_map));
        }
    }

    // Also try redirecting calls to inner flattened loops inside already-built outer `FlatWorker`s!
    for wi in 0..plan.workers.len() {
        if !worker_used[wi] {
            continue;
        }
        let w_params = plan.workers[wi].params.clone();
        let w_ret = if plan.workers[wi].ret_tys.len() == 1 {
            plan.workers[wi].ret_tys[0]
        } else {
            Ty::Object
        };
        let w_code = plan.workers[wi].code.clone();
        let w_cmap = plan.workers[wi].callee_map.clone();
        // Only rewrite normal inner calls if any exist in `w_cmap`.
        let has_inner = w_cmap.iter().any(|r| {
            matches!(r, FlatCalleeRef::Normal(k) if spec_by_callee_k.get(k).is_some_and(|s| s.worker_idx != wi))
        });
        if !has_inner {
            continue;
        }
        if let Some((new_code, new_cmap, used_inner)) = try_rewrite_caller_with_cmap(
            &w_params,
            w_ret,
            &w_code,
            &w_cmap,
            callees,
            &spec_by_callee_k,
            Some(wi),
            lookup_sig,
            lookup_ob,
            &plan.workers,
        ) {
            for inner_wi in used_inner {
                worker_used[inner_wi] = true;
            }
            plan.workers[wi].code = new_code;
            plan.workers[wi].callee_map = new_cmap;
        }
    }

    // Compact out any unused flat workers so we emit zero dead `@fl_*` code.
    if worker_used.iter().any(|&u| !u) {
        let mut remap: Vec<Option<usize>> = vec![None; plan.workers.len()];
        let mut kept_workers = Vec::new();
        for (old_i, w) in plan.workers.into_iter().enumerate() {
            if worker_used[old_i] {
                let new_i = kept_workers.len();
                remap[old_i] = Some(new_i);
                kept_workers.push(w);
            }
        }
        let remap_ref = |r: &mut FlatCalleeRef| {
            if let FlatCalleeRef::FlatWorker(i) = r {
                *i = remap[*i].expect("referenced flat worker must be kept");
            }
        };
        for w in &mut kept_workers {
            for r in &mut w.callee_map {
                remap_ref(r);
            }
        }
        for (_, cmap) in plan.rewritten_callers.values_mut() {
            for r in cmap {
                remap_ref(r);
            }
        }
        plan.workers = kept_workers;
    }

    plan
}

fn collect_fap_targets(b: &Block, out: &mut FxHashSet<u32>) {
    for ins in &b.instrs {
        if let Instr::VDecl(_, _, Expr::Fap(k, _)) = ins {
            out.insert(*k);
        }
    }
    if let Term::Case(_, _, _, alts) = &*b.term {
        for (_, _, sub) in alts {
            collect_fap_targets(sub, out);
        }
    }
}

/// Find self-tail-calls and verify zero non-tail self-calls exist.
fn collect_self_tail_calls(code: &Code, self_k: u32, arity: usize) -> Option<Vec<Vec<Arg>>> {
    let mut calls = Vec::new();
    fn walk(b: &Block, self_k: u32, arity: usize, calls: &mut Vec<Vec<Arg>>) -> bool {
        let tail_var = match &*b.term {
            Term::Ret(Arg::Var(x)) => Some(*x),
            _ => None,
        };
        let n = b.instrs.len();
        for (idx, ins) in b.instrs.iter().enumerate() {
            if let Instr::VDecl(x, _, Expr::Fap(k, ys)) = ins
                && *k == self_k
            {
                if idx + 1 == n && tail_var == Some(*x) && ys.len() == arity {
                    calls.push(ys.clone());
                } else {
                    return false;
                }
            }
            if let Instr::VDecl(_, _, Expr::Pap(k, _)) = ins
                && *k == self_k
            {
                return false;
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                if !walk(sub, self_k, arity, calls) {
                    return false;
                }
            }
        }
        true
    }
    if !walk(&code.body, self_k, arity, &mut calls) {
        return None;
    }
    for jp in &code.jps {
        if !walk(&jp.body, self_k, arity, &mut calls) {
            return None;
        }
    }
    if calls.is_empty() { None } else { Some(calls) }
}

/// Collect incoming `Jmp(jp, args)` argument lists per join point.
fn collect_jp_incomings(code: &Code) -> Vec<Vec<Vec<Arg>>> {
    let mut inc = vec![Vec::new(); code.jps.len()];
    fn walk(b: &Block, inc: &mut [Vec<Vec<Arg>>]) {
        match &*b.term {
            Term::Jmp(j, ys) => {
                if let Some(v) = inc.get_mut(*j as usize) {
                    v.push(ys.clone());
                }
            }
            Term::Case(_, _, _, alts) => {
                for (_, _, sub) in alts {
                    walk(sub, inc);
                }
            }
            _ => {}
        }
    }
    walk(&code.body, &mut inc);
    for jp in &code.jps {
        walk(&jp.body, &mut inc);
    }
    inc
}

#[allow(clippy::too_many_arguments)]
fn try_flatten_loop<FSig, FOb>(
    head: &DeclHead,
    code: &Code,
    fname: &ExeName,
    self_k: u32,
    worker_idx: usize,
    callees: &[ExeName],
    lookup_sig: &FSig,
    lookup_ob: &FOb,
    existing_workers: &[FlatWorker],
) -> Option<(LoopFlatSpec, FlatWorker)>
where
    FSig: Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    FOb: Fn(&ExeName) -> Option<u64>,
{
    let nparams = head.params.len();
    if nparams == 0 || nparams > 64 || count_code_instrs(code) > MAX_FN_INSTRS {
        return None;
    }
    if !check_ssa_unique(head, code) {
        return None;
    }
    let self_calls = collect_self_tail_calls(code, self_k, nparams)?;
    let defs = collect_defs(&head.params, code);
    let err_splits = analyze_err_splits(code, &defs);
    let jp_incomings = collect_jp_incomings(code);

    // Build reuse_result lookup across all verified ErrSplits.
    let mut reuse_results: FxHashMap<u32, LocalCtorDef> = FxHashMap::default();
    let mut err_by_target: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for (&is_sh, sp) in &err_splits {
        err_by_target.entry(sp.target).or_default().push(is_sh);
        for (&rp, cdef) in &sp.reuse_results {
            reuse_results.insert(rp, cdef.clone());
        }
    }

    // 1. Discover read-only loop-invariant Ctor params (e.g. `Std.Legacy.Range`).
    let mut param_kinds: Vec<FlatParamKind> = vec![FlatParamKind::Keep; head.params.len()];
    for (pi, p) in head.params.iter().enumerate() {
        if p.borrow
            && p.ty.is_obj()
            && self_calls
                .iter()
                .all(|args| matches!(args[pi], Arg::Var(v) if v == p.x))
            && let Some(slots) = analyze_readonly_ctor_param(code, p.x, self_k, pi)
        {
            param_kinds[pi] = FlatParamKind::ReadOnlyCtor(slots);
        }
    }

    // 2. Discover loop-carried FlatShape state parameters (at most one or several owned obj params).
    for (pi, p) in head.params.iter().enumerate() {
        if p.borrow || !p.ty.is_obj() {
            continue;
        }
        if let Some(shape) = infer_state_shape(
            code,
            p.x,
            pi,
            &self_calls,
            &defs,
            &reuse_results,
            &jp_incomings,
        ) {
            param_kinds[pi] = FlatParamKind::LoopState(shape);
        }
    }

    if !param_kinds.iter().any(FlatParamKind::is_flat) {
        return None;
    }

    // 3. Prune any escaping sub-nodes of LoopState params and determine `ret_shape` (fixed point).
    let (var_shapes, ret_shape, active_err_splits) = prune_and_validate_shapes(
        code,
        head,
        self_k,
        &mut param_kinds,
        &defs,
        &err_splits,
        &err_by_target,
        &reuse_results,
    )?;

    if !param_kinds.iter().any(FlatParamKind::is_flat) {
        return None;
    }

    // Check leaf & parameter count limits.
    let mut flat_param_count = 0usize;
    for kind in &param_kinds {
        match kind {
            FlatParamKind::Keep => flat_param_count += 1,
            FlatParamKind::ReadOnlyCtor(slots) => flat_param_count += slots.len(),
            FlatParamKind::LoopState(shape) => {
                let lc = shape.leaf_count();
                if lc == 0 || lc > MAX_FLAT_LEAVES {
                    return None;
                }
                flat_param_count += lc;
            }
        }
    }
    if flat_param_count == 0
        || flat_param_count > MAX_TOTAL_PARAMS
        || ret_shape.leaf_count() == 0
        || ret_shape.leaf_count() > MAX_FLAT_LEAVES
    {
        return None;
    }

    // 4. Rewrite L -> L._flat.
    let (flat_params, mut new_code, callee_map, ret_tys) = rewrite_loop_body(
        head,
        code,
        self_k,
        worker_idx,
        callees.len(),
        &param_kinds,
        &var_shapes,
        &ret_shape,
        &defs,
        &err_splits,
        &active_err_splits,
    )?;

    // 5. Collapse single-predecessor folded reset/reuse JPs and cancel local Inc/Dec pairs.
    collapse_single_pred_jps(&mut new_code);
    cancel_local_inc_dec(&mut new_code);

    // 6. Verify L._flat with `lean_rt::ownership::check_with_budget == Ok(true)`!
    if !verify_code_ownership(
        &new_code,
        &flat_params,
        &ret_tys,
        &callee_map,
        callees,
        lookup_sig,
        lookup_ob,
        existing_workers,
        Some((worker_idx, &flat_params)),
    ) {
        return None;
    }

    let sym = format!("@fl_{}", fname.mangle(""));
    let spec = LoopFlatSpec {
        worker_idx,
        param_kinds,
        ret_shape,
        ret_tys: ret_tys.clone(),
    };
    let worker = FlatWorker {
        sym,
        orig_name: fname.clone(),
        params: flat_params,
        ret_tys,
        code: new_code,
        callee_map,
    };
    Some((spec, worker))
}

/// Check if borrowed param `p_var` is ONLY read via Proj/UProj/SProj and passed unchanged to self.
fn analyze_readonly_ctor_param(
    code: &Code,
    p_var: u32,
    self_k: u32,
    self_param_idx: usize,
) -> Option<Vec<ReadSlot>> {
    let mut slots: FxHashSet<ReadSlot> = FxHashSet::default();
    fn walk(
        b: &Block,
        p_var: u32,
        self_k: u32,
        self_param_idx: usize,
        slots: &mut FxHashSet<ReadSlot>,
    ) -> bool {
        let tail_var = match &*b.term {
            Term::Ret(Arg::Var(x)) => Some(*x),
            _ => None,
        };
        let n = b.instrs.len();
        for (idx, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::VDecl(_, ty, Expr::Proj(f, y)) if *y == p_var => {
                    if !ty.is_obj() {
                        return false;
                    }
                    slots.insert(ReadSlot::Obj(*f, ty_to_u8(*ty)));
                }
                Instr::VDecl(_, _, Expr::UProj(f, y)) if *y == p_var => {
                    slots.insert(ReadSlot::USize(*f));
                }
                Instr::VDecl(_, ty, Expr::SProj(n_o, off, y)) if *y == p_var => {
                    if scalar_byte_width(*ty).is_none() {
                        return false;
                    }
                    slots.insert(ReadSlot::Scalar(*n_o, *off, ty_to_u8(*ty)));
                }
                Instr::VDecl(x, _, Expr::Fap(k, ys))
                    if idx + 1 == n && tail_var == Some(*x) && *k == self_k =>
                {
                    for (i, a) in ys.iter().enumerate() {
                        if matches!(a, Arg::Var(v) if *v == p_var) && i != self_param_idx {
                            return false;
                        }
                    }
                }
                _ => {
                    if instr_reads_var(ins, p_var) {
                        return false;
                    }
                }
            }
        }
        match &*b.term {
            Term::Case(_, x, _, alts) => {
                if *x == p_var {
                    return false;
                }
                for (_, _, sub) in alts {
                    if !walk(sub, p_var, self_k, self_param_idx, slots) {
                        return false;
                    }
                }
                true
            }
            Term::Ret(a) => !matches!(a, Arg::Var(v) if *v == p_var),
            Term::Jmp(_, ys) => !ys.iter().any(|a| matches!(a, Arg::Var(v) if *v == p_var)),
            Term::Unreachable => true,
        }
    }
    if !walk(&code.body, p_var, self_k, self_param_idx, &mut slots) {
        return None;
    }
    for jp in &code.jps {
        if !walk(&jp.body, p_var, self_k, self_param_idx, &mut slots) {
            return None;
        }
    }
    if slots.is_empty() || slots.len() > 8 {
        return None;
    }
    let mut sorted: Vec<ReadSlot> = slots.into_iter().collect();
    sorted.sort();
    Some(sorted)
}

fn instr_reads_var(ins: &Instr, v: u32) -> bool {
    match ins {
        Instr::VDecl(_, _, e) => expr_reads(e).contains(&v),
        Instr::Set(x, _, a) => *x == v || matches!(a, Arg::Var(y) if *y == v),
        Instr::SetTag(x, _) | Instr::Inc(x, _, _) | Instr::Dec(x, _, _) | Instr::Del(x) => {
            *x == v
        }
        Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x == v || *y == v,
    }
}

/// Symbolic candidate shape during back-edge inference (allows self-path constraints like `b' = a`).
#[derive(Clone, Debug)]
enum SymShape {
    Unknown,
    SelfPath(Vec<u32>),
    Leaf,
    BoxedScalar(Ty),
    Ctor {
        info: CtorInfo,
        obj_fields: Vec<SymShape>,
        u_fields: u32,
        s_fields: Vec<(u32, Ty)>,
    },
}

fn infer_state_shape(
    code: &Code,
    s_var: u32,
    s_idx: usize,
    self_calls: &[Vec<Arg>],
    defs: &FxHashMap<u32, VarDef>,
    reuse_results: &FxHashMap<u32, LocalCtorDef>,
    jp_incomings: &[Vec<Vec<Arg>>],
) -> Option<FlatShape> {
    // Map each variable projected from `s_var` (recursively via Proj) to its path in `s_var`.
    let mut path_of: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    path_of.insert(s_var, Vec::new());
    loop {
        let mut changed = false;
        for (&v, def) in defs {
            if path_of.contains_key(&v) {
                continue;
            }
            if let VarDef::Proj(fi, parent) = def
                && let Some(p) = path_of.get(parent)
                && p.len() < MAX_SHAPE_DEPTH
            {
                let mut np = p.clone();
                np.push(*fi);
                path_of.insert(v, np);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    fn infer_var(
        v: u32,
        depth: usize,
        cur: &mut Vec<u32>,
        eqs: &mut Vec<(Vec<u32>, Vec<u32>)>,
        defs: &FxHashMap<u32, VarDef>,
        reuse_results: &FxHashMap<u32, LocalCtorDef>,
        jp_incomings: &[Vec<Vec<Arg>>],
        path_of: &FxHashMap<u32, Vec<u32>>,
        visiting: &mut FxHashSet<u32>,
    ) -> SymShape {
        if depth > MAX_SHAPE_DEPTH {
            return SymShape::Leaf;
        }
        if let Some(p) = path_of.get(&v) {
            if p != cur {
                eqs.push((cur.clone(), p.clone()));
            }
            return SymShape::SelfPath(p.clone());
        }
        if !visiting.insert(v) {
            return SymShape::Unknown;
        }
        let res = if let Some(cdef) = reuse_results.get(&v) {
            infer_ctor(cdef, depth, cur, eqs, defs, reuse_results, jp_incomings, path_of, visiting)
        } else {
            match defs.get(&v) {
                Some(VarDef::Ctor(cdef)) => infer_ctor(
                    cdef,
                    depth,
                    cur,
                    eqs,
                    defs,
                    reuse_results,
                    jp_incomings,
                    path_of,
                    visiting,
                ),
                Some(VarDef::Box(bty, _)) if is_boxable_scalar(*bty) => SymShape::BoxedScalar(*bty),
                Some(VarDef::JpParam(jp, pos)) => {
                    let mut acc = SymShape::Unknown;
                    if let Some(incs) = jp_incomings.get(*jp as usize) {
                        for args in incs {
                            let s = match args.get(*pos) {
                                Some(Arg::Var(av)) => infer_var(
                                    *av,
                                    depth,
                                    cur,
                                    eqs,
                                    defs,
                                    reuse_results,
                                    jp_incomings,
                                    path_of,
                                    visiting,
                                ),
                                _ => SymShape::Leaf,
                            };
                            acc = meet_sym(acc, s);
                        }
                    }
                    acc
                }
                _ => SymShape::Leaf,
            }
        };
        visiting.remove(&v);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn infer_ctor(
        cdef: &LocalCtorDef,
        depth: usize,
        cur: &mut Vec<u32>,
        eqs: &mut Vec<(Vec<u32>, Vec<u32>)>,
        defs: &FxHashMap<u32, VarDef>,
        reuse_results: &FxHashMap<u32, LocalCtorDef>,
        jp_incomings: &[Vec<Vec<Arg>>],
        path_of: &FxHashMap<u32, Vec<u32>>,
        visiting: &mut FxHashSet<u32>,
    ) -> SymShape {
        if cdef.info.size == 0 && cdef.info.usize == 0 && cdef.info.ssize == 0 {
            return SymShape::Leaf;
        }
        if depth >= MAX_SHAPE_DEPTH {
            return SymShape::Leaf;
        }
        let mut obj_fields = Vec::with_capacity(cdef.obj_args.len());
        for (i, a) in cdef.obj_args.iter().enumerate() {
            cur.push(i as u32);
            let fsh = match a {
                Arg::Var(y) => infer_var(
                    *y,
                    depth + 1,
                    cur,
                    eqs,
                    defs,
                    reuse_results,
                    jp_incomings,
                    path_of,
                    visiting,
                ),
                Arg::Erased => SymShape::Leaf,
            };
            cur.pop();
            obj_fields.push(fsh);
        }
        let s_fields: Vec<(u32, Ty)> = cdef.s_vals.iter().map(|&(off, ty, _)| (off, ty)).collect();
        SymShape::Ctor {
            info: cdef.info.clone(),
            obj_fields,
            u_fields: cdef.info.usize,
            s_fields,
        }
    }

    fn meet_sym(a: SymShape, b: SymShape) -> SymShape {
        match (a, b) {
            (SymShape::Unknown, x) | (x, SymShape::Unknown) => x,
            (SymShape::SelfPath(_), x) | (x, SymShape::SelfPath(_)) => x,
            (SymShape::BoxedScalar(t1), SymShape::BoxedScalar(t2)) if t1 == t2 => {
                SymShape::BoxedScalar(t1)
            }
            (
                SymShape::Ctor {
                    info: i1,
                    obj_fields: o1,
                    u_fields: u1,
                    s_fields: s1,
                },
                SymShape::Ctor {
                    info: i2,
                    obj_fields: o2,
                    u_fields: u2,
                    s_fields: s2,
                },
            ) if ctor_info_eq(&i1, &i2) && u1 == u2 && s1 == s2 && o1.len() == o2.len() => {
                SymShape::Ctor {
                    info: i1,
                    obj_fields: o1.into_iter().zip(o2).map(|(x, y)| meet_sym(x, y)).collect(),
                    u_fields: u1,
                    s_fields: s1,
                }
            }
            _ => SymShape::Leaf,
        }
    }

    let mut combined = SymShape::Unknown;
    let mut visiting = FxHashSet::default();
    let mut path_equivalences: Vec<(Vec<u32>, Vec<u32>)> = Vec::new();
    let mut cur_path = Vec::new();
    for args in self_calls {
        let Arg::Var(v) = args[s_idx] else {
            return None;
        };
        let s = infer_var(
            v,
            0,
            &mut cur_path,
            &mut path_equivalences,
            defs,
            reuse_results,
            jp_incomings,
            &path_of,
            &mut visiting,
        );
        combined = meet_sym(combined, s);
    }

    fn sym_get_path<'a>(s: &'a SymShape, path: &[u32]) -> Option<&'a SymShape> {
        let mut cur = s;
        for &idx in path {
            match cur {
                SymShape::Ctor { obj_fields, .. } => cur = obj_fields.get(idx as usize)?,
                _ => return None,
            }
        }
        Some(cur)
    }

    fn sym_set_path(s: &mut SymShape, path: &[u32], val: SymShape) {
        if path.is_empty() {
            *s = val;
            return;
        }
        if let SymShape::Ctor { obj_fields, .. } = s
            && let Some(child) = obj_fields.get_mut(path[0] as usize)
        {
            sym_set_path(child, &path[1..], val);
        }
    }

    fn sym_eq(a: &SymShape, b: &SymShape) -> bool {
        match (a, b) {
            (SymShape::Unknown, SymShape::Unknown) | (SymShape::Leaf, SymShape::Leaf) => true,
            (SymShape::SelfPath(p1), SymShape::SelfPath(p2)) => p1 == p2,
            (SymShape::BoxedScalar(t1), SymShape::BoxedScalar(t2)) => t1 == t2,
            (
                SymShape::Ctor {
                    info: i1,
                    obj_fields: o1,
                    u_fields: u1,
                    s_fields: s1,
                },
                SymShape::Ctor {
                    info: i2,
                    obj_fields: o2,
                    u_fields: u2,
                    s_fields: s2,
                },
            ) => {
                ctor_info_eq(i1, i2)
                    && u1 == u2
                    && s1 == s2
                    && o1.len() == o2.len()
                    && o1.iter().zip(o2).all(|(x, y)| sym_eq(x, y))
            }
            _ => false,
        }
    }

    // Solve SelfPath equivalences (e.g. `b' = a`) on `SymShape` BEFORE finalizing `SelfPath` to
    // `Leaf`, so a field that only ever copies another `BoxedScalar(U64)` field inherits its shape!
    // If one path is a prefix of the other (e.g. `xs := x :: xs` gives `([1], [])`), the type is
    // recursive and has no finite flat product shape, so collapse both paths to `SymShape::Leaf`.
    fn sym_depth(s: &SymShape) -> usize {
        match s {
            SymShape::Ctor { obj_fields, .. } => {
                1 + obj_fields.iter().map(sym_depth).max().unwrap_or(0)
            }
            _ => 0,
        }
    }
    for (dst, src) in &path_equivalences {
        if dst.starts_with(src) || src.starts_with(dst) {
            sym_set_path(&mut combined, dst, SymShape::Leaf);
            sym_set_path(&mut combined, src, SymShape::Leaf);
        }
    }
    for _round in 0..(MAX_SHAPE_DEPTH * 8) {
        let mut changed = false;
        for (dst, src) in &path_equivalences {
            if dst.starts_with(src) || src.starts_with(dst) {
                continue;
            }
            let upd = match (sym_get_path(&combined, dst), sym_get_path(&combined, src)) {
                (Some(sd), Some(ss)) => {
                    let mut m = meet_sym(sd.clone(), ss.clone());
                    let max_rem = MAX_SHAPE_DEPTH.saturating_sub(dst.len().max(src.len()));
                    if sym_depth(&m) > max_rem {
                        m = SymShape::Leaf;
                    }
                    let cd = !sym_eq(&m, sd);
                    let cs = !sym_eq(&m, ss);
                    Some((m, cd, cs))
                }
                _ => None,
            };
            if let Some((m, cd, cs)) = upd {
                if cd {
                    sym_set_path(&mut combined, dst, m.clone());
                    changed = true;
                }
                if cs {
                    sym_set_path(&mut combined, src, m);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    fn finalize_sym(s: SymShape) -> FlatShape {
        match s {
            SymShape::BoxedScalar(ty) => FlatShape::BoxedScalar(ty),
            SymShape::Ctor {
                info,
                obj_fields,
                u_fields,
                s_fields,
            } => FlatShape::Ctor {
                info,
                obj_fields: obj_fields.into_iter().map(finalize_sym).collect(),
                u_fields,
                s_fields,
            },
            SymShape::Unknown | SymShape::SelfPath(_) | SymShape::Leaf => {
                FlatShape::Leaf(Ty::Object)
            }
        }
    }

    let shape = finalize_sym(combined);
    if !shape.is_virtual() {
        return None;
    }

    // Also avoid flattening a bare top-level BoxedScalar if it has no heap allocation (U8/U16/U32
    // alone without an enclosing Ctor would only save shift ops, which isn't worth a worker unless
    // it's heap-boxed or inside a Ctor).
    if let FlatShape::BoxedScalar(ty) = shape
        && !is_heap_boxed_scalar(ty)
    {
        return None;
    }

    let _ = code;
    shape.is_virtual().then_some(shape)
}

/// Propagate shapes through `L`, pruning any sub-node of `LoopState` that escapes or violates a
/// shape constraint, until fixed point. Returns `(var_shapes, ret_shape, active_err_splits)`.
#[allow(clippy::too_many_arguments)]
fn prune_and_validate_shapes(
    code: &Code,
    head: &DeclHead,
    self_k: u32,
    param_kinds: &mut [FlatParamKind],
    defs: &FxHashMap<u32, VarDef>,
    err_splits: &FxHashMap<u32, ErrSplit>,
    err_by_target: &FxHashMap<u32, Vec<u32>>,
    reuse_results: &FxHashMap<u32, LocalCtorDef>,
) -> Option<(FxHashMap<u32, FlatShape>, FlatShape, FxHashSet<u32>)> {
    for _iter in 0..64 {
        // Track which variable belongs to which `(param_idx, path)` so violations can prune cleanly.
        let mut var_shapes: FxHashMap<u32, FlatShape> = FxHashMap::default();
        let mut var_origin: FxHashMap<u32, (usize, Vec<u32>)> = FxHashMap::default();
        let mut active_err_splits: FxHashSet<u32> = FxHashSet::default();
        let mut jp_param_shapes: Vec<Vec<Option<FlatShape>>> = code
            .jps
            .iter()
            .map(|jp| vec![None; jp.params.len()])
            .collect();

        for (pi, kind) in param_kinds.iter().enumerate() {
            if let FlatParamKind::LoopState(sh) = kind {
                var_shapes.insert(head.params[pi].x, sh.clone());
                var_origin.insert(head.params[pi].x, (pi, Vec::new()));
            }
        }

        // Fixed-point forward shape propagation over `body` and reachable `jps`.
        let mut pruned = false;
        let mut ret_shapes: Vec<(u32, FlatShape)> = Vec::new();
        let mut saw_non_var_ret = false;

        // First compute `var_shapes` and `active_err_splits` by forward fixed point.
        loop {
            let mut changed = false;
            let mut visited_jps = FxHashSet::default();
            let mut queue = Vec::new();
            propagate_block_shapes(
                &code.body,
                code,
                self_k,
                param_kinds,
                defs,
                err_splits,
                reuse_results,
                &mut var_shapes,
                &mut var_origin,
                &mut active_err_splits,
                &mut jp_param_shapes,
                &mut queue,
                &mut changed,
            );
            while let Some(j) = queue.pop() {
                if !visited_jps.insert(j) {
                    continue;
                }
                for (pos, p) in code.jps[j as usize].params.iter().enumerate() {
                    if let Some(ref sh) = jp_param_shapes[j as usize][pos]
                        && var_shapes.get(&p.x) != Some(sh)
                    {
                        var_shapes.insert(p.x, sh.clone());
                        changed = true;
                    }
                }
                propagate_block_shapes(
                    &code.jps[j as usize].body,
                    code,
                    self_k,
                    param_kinds,
                    defs,
                    err_splits,
                    reuse_results,
                    &mut var_shapes,
                    &mut var_origin,
                    &mut active_err_splits,
                    &mut jp_param_shapes,
                    &mut queue,
                    &mut changed,
                );
            }
            // Propagate any already-known virtual return shape (e.g. normal loop exit `return b`)
            // backward into other non-self exits (e.g. `break` returning a reuse-split result).
            let mut cur_rets = Vec::new();
            let mut cur_non_var = false;
            let reach = compute_reachable_jps(code, &active_err_splits, err_splits);
            collect_non_self_rets(
                &code.body,
                self_k,
                &var_shapes,
                &active_err_splits,
                err_splits,
                &mut cur_rets,
                &mut cur_non_var,
            );
            for &j in &reach {
                collect_non_self_rets(
                    &code.jps[j as usize].body,
                    self_k,
                    &var_shapes,
                    &active_err_splits,
                    err_splits,
                    &mut cur_rets,
                    &mut cur_non_var,
                );
            }
            if !cur_non_var {
                let mut seeded: Option<FlatShape> = None;
                for (_, sh) in &cur_rets {
                    if sh.is_virtual() {
                        seeded = Some(match seeded {
                            None => sh.clone(),
                            Some(prev) => prev.meet(sh),
                        });
                    }
                }
                if seeded.is_none() && head.ret.is_obj() {
                    // Lean `while` loops (`repeatM_erased`) reset the loop-state parameter before
                    // testing the loop condition, so every exit returns a `reuse_jp` reconstruction
                    // rather than the raw parameter. When there is a unique `LoopState` parameter,
                    // seed exit shape propagation from it.
                    let mut state_shapes = param_kinds.iter().filter_map(|k| match k {
                        FlatParamKind::LoopState(sh) if sh.is_virtual() => Some(sh),
                        _ => None,
                    });
                    if let (Some(only), None) = (state_shapes.next(), state_shapes.next()) {
                        seeded = Some(only.clone());
                    }
                }
                if let Some(ref target_sh) = seeded
                    && target_sh.is_virtual()
                {
                    for &(rv, _) in &cur_rets {
                        if !var_shapes.contains_key(&rv) {
                            assign_expected_shape(
                                rv,
                                target_sh,
                                defs,
                                reuse_results,
                                &mut var_shapes,
                                &mut jp_param_shapes,
                                &mut changed,
                            );
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // Collect all non-self-tail returns in reachable blocks.
        let reachable_jps = compute_reachable_jps(code, &active_err_splits, err_splits);
        collect_non_self_rets(
            &code.body,
            self_k,
            &var_shapes,
            &active_err_splits,
            err_splits,
            &mut ret_shapes,
            &mut saw_non_var_ret,
        );
        for &j in &reachable_jps {
            collect_non_self_rets(
                &code.jps[j as usize].body,
                self_k,
                &var_shapes,
                &active_err_splits,
                err_splits,
                &mut ret_shapes,
                &mut saw_non_var_ret,
            );
        }

        // Compute unified `ret_shape` across all exits.
        let ret_shape = if saw_non_var_ret || ret_shapes.is_empty() {
            FlatShape::Leaf(head.ret)
        } else {
            let mut acc = ret_shapes[0].1.clone();
            for (_, sh) in &ret_shapes[1..] {
                acc = acc.meet(sh);
            }
            if acc.is_virtual() {
                acc
            } else {
                FlatShape::Leaf(head.ret)
            }
        };

        // Check every live instruction & terminator for disallowed uses / shape mismatches.
        let mut bad_vars: FxHashSet<u32> = FxHashSet::default();
        check_block_uses(
            &code.body,
            code,
            self_k,
            param_kinds,
            &var_shapes,
            &ret_shape,
            &active_err_splits,
            err_splits,
            err_by_target,
            &jp_param_shapes,
            &mut bad_vars,
        );
        for &j in &reachable_jps {
            check_block_uses(
                &code.jps[j as usize].body,
                code,
                self_k,
                param_kinds,
                &var_shapes,
                &ret_shape,
                &active_err_splits,
                err_splits,
                err_by_target,
                &jp_param_shapes,
                &mut bad_vars,
            );
        }
        // Check that any returned virtual variable matches `ret_shape` exactly.
        for &(rv, ref rsh) in &ret_shapes {
            if rsh.is_virtual() && rsh != &ret_shape {
                bad_vars.insert(rv);
            }
        }

        if bad_vars.is_empty() {
            // Final sanity: ensure every virtual Ctor/BoxedScalar variable's shape matches all
            // uses, every active ErrSplit is compatible with its target's CtorInfo, AND every
            // reuse result of an active ErrSplit inside `L` is itself virtual (so folding
            // `IsShared = 1` never introduces a non-virtual heap allocation inside `L._flat`).
            let mut all_ok = true;
            for &is_sh in &active_err_splits {
                let sp = &err_splits[&is_sh];
                match var_shapes.get(&sp.target) {
                    Some(FlatShape::Ctor { info, .. }) if sp.compatible_with(info) => {
                        for &rp in sp.reuse_results.keys() {
                            if !var_shapes.get(&rp).is_some_and(FlatShape::is_virtual) {
                                bad_vars.insert(sp.target);
                                all_ok = false;
                            }
                        }
                    }
                    _ => {
                        bad_vars.insert(sp.target);
                        all_ok = false;
                    }
                }
            }
            if all_ok {
                return Some((var_shapes, ret_shape, active_err_splits));
            }
        }

        // Prune offending paths in `param_kinds`!
        for bv in bad_vars {
            if let Some((pi, path)) = var_origin.get(&bv) {
                if let FlatParamKind::LoopState(ref mut sh) = param_kinds[*pi]
                    && sh.prune_path(path)
                {
                    pruned = true;
                }
            } else {
                // Violation on a constructed/JP virtual variable: prune all LoopState params'
                // matching sub-trees conservatively by dropping virtual shapes on the offending param.
                for kind in param_kinds.iter_mut() {
                    if let FlatParamKind::LoopState(_) = kind {
                        *kind = FlatParamKind::Keep;
                        pruned = true;
                    }
                }
            }
        }
        // Clean up any LoopState that shrank to Leaf.
        for kind in param_kinds.iter_mut() {
            if let FlatParamKind::LoopState(sh) = kind
                && !sh.is_virtual()
            {
                *kind = FlatParamKind::Keep;
            }
        }
        if !pruned {
            return None;
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn propagate_block_shapes(
    b: &Block,
    code: &Code,
    self_k: u32,
    param_kinds: &[FlatParamKind],
    defs: &FxHashMap<u32, VarDef>,
    err_splits: &FxHashMap<u32, ErrSplit>,
    reuse_results: &FxHashMap<u32, LocalCtorDef>,
    var_shapes: &mut FxHashMap<u32, FlatShape>,
    var_origin: &mut FxHashMap<u32, (usize, Vec<u32>)>,
    active_err_splits: &mut FxHashSet<u32>,
    jp_param_shapes: &mut [Vec<Option<FlatShape>>],
    queue: &mut Vec<u32>,
    changed: &mut bool,
) {
    let mut active_is_sh_params: FxHashSet<u32> = FxHashSet::default();
    for &is_sh in active_err_splits.iter() {
        active_is_sh_params.insert(err_splits[&is_sh].is_sh_param);
    }

    for ins in &b.instrs {
        let Instr::VDecl(x, ty, e) = ins else {
            continue;
        };
        match e {
            Expr::Proj(i, y) => {
                if let Some(FlatShape::Ctor { obj_fields, .. }) = var_shapes.get(y).cloned()
                    && let Some(fsh) = obj_fields.get(*i as usize)
                    && fsh.is_virtual()
                {
                    if var_shapes.get(x) != Some(fsh) {
                        var_shapes.insert(*x, fsh.clone());
                        *changed = true;
                    }
                    if let Some((pi, path)) = var_origin.get(y).cloned() {
                        let mut np = path;
                        np.push(*i);
                        var_origin.entry(*x).or_insert((pi, np));
                    }
                }
            }
            Expr::Box(bty, _) if is_boxable_scalar(*bty) => {
                // BoxedScalar only becomes virtual if consumed into a virtual Ctor/JP/self-call;
                // infer greedily here — unused/escaping ones are pruned below if needed, OR even
                // cleaner: mark BoxedScalar only when needed by a consumer (we check below!).
                let _ = (x, ty);
            }
            Expr::Ctor(_, _) => {
                // Handled when matching expected LoopState / JP / reuse shapes.
            }
            Expr::IsShared(y) => {
                if let Some(FlatShape::Ctor { info, .. }) = var_shapes.get(y)
                    && let Some(sp) = err_splits.get(x)
                    && sp.compatible_with(info)
                    && active_err_splits.insert(*x)
                {
                    active_is_sh_params.insert(sp.is_sh_param);
                    *changed = true;
                }
            }
            _ => {}
        }
    }

    // Check self-tail-call back-edges: propagate expected `LoopState` shapes backward into the
    // locally constructed Ctor/Box/reuse trees that feed `args[s_idx]`!
    let tail_var = match &*b.term {
        Term::Ret(Arg::Var(x)) => Some(*x),
        _ => None,
    };
    if let Some(Instr::VDecl(x, _, Expr::Fap(k, ys))) = b.instrs.last()
        && tail_var == Some(*x)
        && *k == self_k
    {
        for (pi, kind) in param_kinds.iter().enumerate() {
            if let FlatParamKind::LoopState(expected) = kind
                && let Some(Arg::Var(av)) = ys.get(pi)
            {
                assign_expected_shape(
                    *av,
                    expected,
                    defs,
                    reuse_results,
                    var_shapes,
                    jp_param_shapes,
                    changed,
                );
            }
        }
    }

    match &*b.term {
        Term::Case(_, scrut, _, alts) if active_err_splits.contains(scrut) => {
            // Reset split folded to arm 1!
            if let Some((_, _, arm1)) = find_arm1(alts) {
                propagate_block_shapes(
                    arm1,
                    code,
                    self_k,
                    param_kinds,
                    defs,
                    err_splits,
                    reuse_results,
                    var_shapes,
                    var_origin,
                    active_err_splits,
                    jp_param_shapes,
                    queue,
                    changed,
                );
            }
        }
        Term::Case(_, scrut, _, alts) if active_is_sh_params.contains(scrut) => {
            // Reuse split folded to arm 1!
            if let Some((_, _, arm1)) = find_arm1(alts) {
                propagate_block_shapes(
                    arm1,
                    code,
                    self_k,
                    param_kinds,
                    defs,
                    err_splits,
                    reuse_results,
                    var_shapes,
                    var_origin,
                    active_err_splits,
                    jp_param_shapes,
                    queue,
                    changed,
                );
            }
        }
        Term::Case(_, _, _, alts) => {
            for (_, _, sub) in alts {
                propagate_block_shapes(
                    sub,
                    code,
                    self_k,
                    param_kinds,
                    defs,
                    err_splits,
                    reuse_results,
                    var_shapes,
                    var_origin,
                    active_err_splits,
                    jp_param_shapes,
                    queue,
                    changed,
                );
            }
        }
        Term::Jmp(j, ys) => {
            queue.push(*j);
            let jp = &code.jps[*j as usize];
            for (pos, (p, a)) in jp.params.iter().zip(ys).enumerate() {
                if let Some(expected) = jp_param_shapes[*j as usize][pos].clone() {
                    if let Arg::Var(av) = a {
                        assign_expected_shape(
                            *av,
                            &expected,
                            defs,
                            reuse_results,
                            var_shapes,
                            jp_param_shapes,
                            changed,
                        );
                    }
                } else if let Arg::Var(av) = a
                    && let Some(sh) = var_shapes.get(av).cloned()
                    && sh.is_virtual()
                {
                    jp_param_shapes[*j as usize][pos] = Some(sh.clone());
                    var_shapes.insert(p.x, sh);
                    *changed = true;
                }
            }
        }
        Term::Ret(_) | Term::Unreachable => {}
    }
}

/// Propagate an expected `FlatShape` backward into a variable defined by `Ctor`, `Box`, `reuse_jp`,
/// or a join-point parameter so the entire producer chain is marked virtual.
fn assign_expected_shape(
    v: u32,
    expected: &FlatShape,
    defs: &FxHashMap<u32, VarDef>,
    reuse_results: &FxHashMap<u32, LocalCtorDef>,
    var_shapes: &mut FxHashMap<u32, FlatShape>,
    jp_param_shapes: &mut [Vec<Option<FlatShape>>],
    changed: &mut bool,
) {
    if !expected.is_virtual() {
        return;
    }
    if let Some(cur) = var_shapes.get(&v) {
        if cur == expected {
            return;
        }
        // Keep existing shape if already set; consistency checker will detect any mismatch.
        return;
    }
    match expected {
        FlatShape::BoxedScalar(bty) => {
            if matches!(defs.get(&v), Some(VarDef::Box(t, _)) if t == bty) {
                var_shapes.insert(v, expected.clone());
                *changed = true;
            } else if let Some(VarDef::JpParam(jp, pos)) = defs.get(&v) {
                var_shapes.insert(v, expected.clone());
                jp_param_shapes[*jp as usize][*pos] = Some(expected.clone());
                *changed = true;
            }
        }
        FlatShape::Ctor {
            info,
            obj_fields,
            u_fields,
            s_fields,
        } => {
            if let Some(cdef) = reuse_results.get(&v) {
                let c_s: Vec<(u32, Ty)> = cdef.s_vals.iter().map(|&(o, t, _)| (o, t)).collect();
                if ctor_info_eq(&cdef.info, info)
                    && cdef.info.usize == *u_fields
                    && c_s == *s_fields
                    && cdef.obj_args.len() == obj_fields.len()
                {
                    var_shapes.insert(v, expected.clone());
                    if let Some(VarDef::JpParam(jp, pos)) = defs.get(&v) {
                        jp_param_shapes[*jp as usize][*pos] = Some(expected.clone());
                    }
                    *changed = true;
                    for (a, fsh) in cdef.obj_args.iter().zip(obj_fields) {
                        if let Arg::Var(fv) = a {
                            assign_expected_shape(
                                *fv,
                                fsh,
                                defs,
                                reuse_results,
                                var_shapes,
                                jp_param_shapes,
                                changed,
                            );
                        }
                    }
                }
            } else if let Some(VarDef::Ctor(cdef)) = defs.get(&v) {
                let c_s: Vec<(u32, Ty)> = cdef.s_vals.iter().map(|&(o, t, _)| (o, t)).collect();
                if ctor_info_eq(&cdef.info, info)
                    && cdef.info.usize == *u_fields
                    && c_s == *s_fields
                    && cdef.obj_args.len() == obj_fields.len()
                {
                    var_shapes.insert(v, expected.clone());
                    *changed = true;
                    for (a, fsh) in cdef.obj_args.iter().zip(obj_fields) {
                        if let Arg::Var(fv) = a {
                            assign_expected_shape(
                                *fv,
                                fsh,
                                defs,
                                reuse_results,
                                var_shapes,
                                jp_param_shapes,
                                changed,
                            );
                        }
                    }
                }
            } else if let Some(VarDef::JpParam(jp, pos)) = defs.get(&v) {
                var_shapes.insert(v, expected.clone());
                jp_param_shapes[*jp as usize][*pos] = Some(expected.clone());
                *changed = true;
            }
        }
        FlatShape::Leaf(_) => {}
    }
}

fn find_arm1(alts: &[(Option<u32>, Option<u32>, Block)]) -> Option<&(Option<u32>, Option<u32>, Block)> {
    if alts.len() != 2 {
        return None;
    }
    match (&alts[0].0, &alts[1].0) {
        (Some(0), Some(1) | None) => Some(&alts[1]),
        (Some(1), Some(0) | None) => Some(&alts[0]),
        _ => None,
    }
}

fn compute_reachable_jps(
    code: &Code,
    active_err_splits: &FxHashSet<u32>,
    err_splits: &FxHashMap<u32, ErrSplit>,
) -> Vec<u32> {
    let active_is_sh_params: FxHashSet<u32> = active_err_splits
        .iter()
        .map(|k| err_splits[k].is_sh_param)
        .collect();
    fn collect_jmps(
        b: &Block,
        active_err_splits: &FxHashSet<u32>,
        active_is_sh_params: &FxHashSet<u32>,
        out: &mut Vec<u32>,
    ) {
        match &*b.term {
            Term::Case(_, scrut, _, alts)
                if active_err_splits.contains(scrut) || active_is_sh_params.contains(scrut) =>
            {
                if let Some((_, _, arm1)) = find_arm1(alts) {
                    collect_jmps(arm1, active_err_splits, active_is_sh_params, out);
                }
            }
            Term::Case(_, _, _, alts) => {
                for (_, _, sub) in alts {
                    collect_jmps(sub, active_err_splits, active_is_sh_params, out);
                }
            }
            Term::Jmp(j, _) => out.push(*j),
            _ => {}
        }
    }
    // Topological (reverse post-order) DFS from `code.body` so every dominating JP precedes
    // any JP it jumps to!
    let mut visited = FxHashSet::default();
    let mut postorder = Vec::new();
    fn dfs(
        j: u32,
        code: &Code,
        active_err_splits: &FxHashSet<u32>,
        active_is_sh_params: &FxHashSet<u32>,
        visited: &mut FxHashSet<u32>,
        postorder: &mut Vec<u32>,
    ) {
        if !visited.insert(j) {
            return;
        }
        let mut succs = Vec::new();
        collect_jmps(
            &code.jps[j as usize].body,
            active_err_splits,
            active_is_sh_params,
            &mut succs,
        );
        for s in succs {
            dfs(s, code, active_err_splits, active_is_sh_params, visited, postorder);
        }
        postorder.push(j);
    }
    let mut roots = Vec::new();
    collect_jmps(&code.body, active_err_splits, &active_is_sh_params, &mut roots);
    for r in roots {
        dfs(r, code, active_err_splits, &active_is_sh_params, &mut visited, &mut postorder);
    }
    postorder.reverse();
    postorder
}

fn collect_non_self_rets(
    b: &Block,
    self_k: u32,
    var_shapes: &FxHashMap<u32, FlatShape>,
    active_err_splits: &FxHashSet<u32>,
    err_splits: &FxHashMap<u32, ErrSplit>,
    ret_shapes: &mut Vec<(u32, FlatShape)>,
    saw_non_var_ret: &mut bool,
) {
    let active_is_sh_params: FxHashSet<u32> = active_err_splits
        .iter()
        .map(|k| err_splits[k].is_sh_param)
        .collect();
    match &*b.term {
        Term::Ret(Arg::Var(r)) => {
            if matches!(b.instrs.last(), Some(Instr::VDecl(x, _, Expr::Fap(k, _))) if x == r && *k == self_k)
            {
                return;
            }
            let sh = var_shapes
                .get(r)
                .cloned()
                .unwrap_or(FlatShape::Leaf(Ty::Object));
            ret_shapes.push((*r, sh));
        }
        Term::Ret(Arg::Erased) => {
            *saw_non_var_ret = true;
        }
        Term::Case(_, scrut, _, alts)
            if active_err_splits.contains(scrut) || active_is_sh_params.contains(scrut) =>
        {
            if let Some((_, _, arm1)) = find_arm1(alts) {
                collect_non_self_rets(
                    arm1,
                    self_k,
                    var_shapes,
                    active_err_splits,
                    err_splits,
                    ret_shapes,
                    saw_non_var_ret,
                );
            }
        }
        Term::Case(_, _, _, alts) => {
            for (_, _, sub) in alts {
                collect_non_self_rets(
                    sub,
                    self_k,
                    var_shapes,
                    active_err_splits,
                    err_splits,
                    ret_shapes,
                    saw_non_var_ret,
                );
            }
        }
        Term::Jmp(_, _) | Term::Unreachable => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_block_uses(
    b: &Block,
    code: &Code,
    self_k: u32,
    param_kinds: &[FlatParamKind],
    var_shapes: &FxHashMap<u32, FlatShape>,
    ret_shape: &FlatShape,
    active_err_splits: &FxHashSet<u32>,
    err_splits: &FxHashMap<u32, ErrSplit>,
    err_by_target: &FxHashMap<u32, Vec<u32>>,
    jp_param_shapes: &[Vec<Option<FlatShape>>],
    bad_vars: &mut FxHashSet<u32>,
) {
    let active_is_sh_params: FxHashSet<u32> = active_err_splits
        .iter()
        .map(|k| err_splits[k].is_sh_param)
        .collect();
    let tail_var = match &*b.term {
        Term::Ret(Arg::Var(x)) => Some(*x),
        _ => None,
    };
    let n = b.instrs.len();
    for (idx, ins) in b.instrs.iter().enumerate() {
        let is_self_tail = idx + 1 == n
            && matches!(ins, Instr::VDecl(x, _, Expr::Fap(k, _)) if tail_var == Some(*x) && *k == self_k);
        match ins {
            Instr::VDecl(x, ty, e) => match e {
                Expr::Proj(i, y) => {
                    if let Some(sh) = var_shapes.get(y) {
                        match sh {
                            FlatShape::Ctor { info, .. } if *i < info.size => {}
                            _ => {
                                bad_vars.insert(*y);
                            }
                        }
                    }
                }
                Expr::UProj(i, y) => {
                    if let Some(sh) = var_shapes.get(y) {
                        match sh {
                            FlatShape::Ctor { info, .. }
                                if *i >= info.size && *i < info.size + info.usize => {}
                            _ => {
                                bad_vars.insert(*y);
                            }
                        }
                    }
                }
                Expr::SProj(n_o, off, y) => {
                    if let Some(sh) = var_shapes.get(y) {
                        match sh {
                            FlatShape::Ctor {
                                info, s_fields, ..
                            } if *n_o == info.size + info.usize
                                && s_fields.contains(&(*off, *ty)) => {}
                            _ => {
                                bad_vars.insert(*y);
                            }
                        }
                    }
                }
                Expr::Unbox(y) => {
                    if let Some(sh) = var_shapes.get(y) {
                        match sh {
                            FlatShape::BoxedScalar(bty) if bty == ty => {}
                            _ => {
                                bad_vars.insert(*y);
                            }
                        }
                    }
                }
                Expr::IsShared(y) => {
                    if let Some(sh) = var_shapes.get(y) {
                        if !active_err_splits.contains(x)
                            || !matches!(sh, FlatShape::Ctor { info, .. } if err_splits.get(x).is_some_and(|sp| sp.compatible_with(info)))
                        {
                            bad_vars.insert(*y);
                        }
                    }
                }
                Expr::Ctor(_, ys) => {
                    if let Some(FlatShape::Ctor { obj_fields, .. }) = var_shapes.get(x) {
                        for (a, fsh) in ys.iter().zip(obj_fields) {
                            if let Arg::Var(v) = a {
                                let actual = var_shapes
                                    .get(v)
                                    .cloned()
                                    .unwrap_or(FlatShape::Leaf(Ty::Object));
                                if &actual != fsh {
                                    if actual.is_virtual() {
                                        bad_vars.insert(*v);
                                    }
                                    bad_vars.insert(*x);
                                }
                            } else if fsh.is_virtual() {
                                bad_vars.insert(*x);
                            }
                        }
                    } else {
                        for a in ys {
                            if let Arg::Var(v) = a
                                && var_shapes.get(v).is_some_and(FlatShape::is_virtual)
                            {
                                bad_vars.insert(*v);
                            }
                        }
                    }
                }
                Expr::Fap(_, ys) if is_self_tail => {
                    for (pi, a) in ys.iter().enumerate() {
                        let expected = match &param_kinds[pi] {
                            FlatParamKind::LoopState(sh) => Some(sh),
                            _ => None,
                        };
                        match (a, expected) {
                            (Arg::Var(v), Some(exp)) => {
                                if var_shapes.get(v) != Some(exp) {
                                    bad_vars.insert(*v);
                                    bad_vars.insert(code.params[pi]);
                                }
                            }
                            (Arg::Var(v), None) => {
                                if var_shapes.get(v).is_some_and(FlatShape::is_virtual) {
                                    bad_vars.insert(*v);
                                }
                            }
                            (Arg::Erased, Some(_)) => {
                                bad_vars.insert(code.params[pi]);
                            }
                            (Arg::Erased, None) => {}
                        }
                    }
                }
                _ => {
                    for v in expr_reads(e) {
                        if var_shapes.get(&v).is_some_and(FlatShape::is_virtual) {
                            bad_vars.insert(v);
                        }
                    }
                }
            },
            Instr::Inc(x, _, _) | Instr::Dec(x, _, _) => {
                // Allowed on any virtual Ctor or BoxedScalar!
                let _ = x;
            }
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                // Allowed on virtual Ctor being initialized; disallow virtual scalar `y`.
                if var_shapes.get(y).is_some_and(FlatShape::is_virtual) {
                    bad_vars.insert(*y);
                }
                if var_shapes.get(x).is_some_and(|sh| !matches!(sh, FlatShape::Ctor { .. })) {
                    bad_vars.insert(*x);
                }
            }
            Instr::Set(x, _, a) => {
                if var_shapes.get(x).is_some_and(FlatShape::is_virtual) {
                    bad_vars.insert(*x);
                }
                if let Arg::Var(v) = a
                    && var_shapes.get(v).is_some_and(FlatShape::is_virtual)
                {
                    bad_vars.insert(*v);
                }
            }
            Instr::SetTag(x, _) => {
                if var_shapes.get(x).is_some_and(FlatShape::is_virtual) {
                    bad_vars.insert(*x);
                }
            }
            Instr::Del(x) => {
                // Allowed for folded ErrSplit tokens; disallow on virtual variables directly.
                if var_shapes.get(x).is_some_and(FlatShape::is_virtual) {
                    bad_vars.insert(*x);
                }
            }
        }
    }

    // Also check if a virtual variable has an un-folded IsShared split!
    let _ = err_by_target;

    match &*b.term {
        Term::Case(_, scrut, _, alts)
            if active_err_splits.contains(scrut) || active_is_sh_params.contains(scrut) =>
        {
            if let Some((_, _, arm1)) = find_arm1(alts) {
                check_block_uses(
                    arm1,
                    code,
                    self_k,
                    param_kinds,
                    var_shapes,
                    ret_shape,
                    active_err_splits,
                    err_splits,
                    err_by_target,
                    jp_param_shapes,
                    bad_vars,
                );
            }
        }
        Term::Case(_, scrut, _, alts) => {
            if var_shapes.get(scrut).is_some_and(FlatShape::is_virtual) {
                bad_vars.insert(*scrut);
            }
            for (_, _, sub) in alts {
                check_block_uses(
                    sub,
                    code,
                    self_k,
                    param_kinds,
                    var_shapes,
                    ret_shape,
                    active_err_splits,
                    err_splits,
                    err_by_target,
                    jp_param_shapes,
                    bad_vars,
                );
            }
        }
        Term::Jmp(j, ys) => {
            let jp = &code.jps[*j as usize];
            for (pos, (p, a)) in jp.params.iter().zip(ys).enumerate() {
                let expected = jp_param_shapes[*j as usize][pos].as_ref();
                match (a, expected) {
                    (Arg::Var(v), Some(exp)) => {
                        if var_shapes.get(v) != Some(exp) {
                            if var_shapes.get(v).is_some_and(FlatShape::is_virtual) {
                                bad_vars.insert(*v);
                            }
                            bad_vars.insert(p.x);
                        }
                    }
                    (Arg::Var(v), None) => {
                        if var_shapes.get(v).is_some_and(FlatShape::is_virtual) {
                            bad_vars.insert(*v);
                        }
                    }
                    (Arg::Erased, Some(_)) => {
                        bad_vars.insert(p.x);
                    }
                    (Arg::Erased, None) => {}
                }
            }
        }
        Term::Ret(Arg::Var(r)) => {
            if !matches!(b.instrs.last(), Some(Instr::VDecl(x, _, Expr::Fap(k, _))) if x == r && *k == self_k)
            {
                let actual = var_shapes
                    .get(r)
                    .cloned()
                    .unwrap_or(FlatShape::Leaf(Ty::Object));
                if ret_shape.is_virtual() {
                    if &actual != ret_shape {
                        bad_vars.insert(*r);
                    }
                } else if actual.is_virtual() {
                    bad_vars.insert(*r);
                }
            }
        }
        Term::Ret(Arg::Erased) | Term::Unreachable => {}
    }
}

/// Concrete virtual representation of a virtualized variable during rewriting.
#[derive(Clone, Debug)]
enum VirtualVal {
    UnboxedScalar(Ty, u32),
    Ctor {
        info: CtorInfo,
        obj_fields: Vec<VirtualNode>,
        u_fields: Vec<u32>,
        s_fields: Vec<(u32, Ty, u32)>,
    },
    ReadOnlyCtor(FxHashMap<ReadSlot, u32>),
}

#[derive(Clone, Debug)]
enum VirtualNode {
    Arg(Arg, Ty),
    Nested(Box<VirtualVal>),
}

impl VirtualVal {
    fn from_shape_leaves(shape: &FlatShape, leaves: &[u32], cursor: &mut usize) -> VirtualNode {
        match shape {
            FlatShape::Leaf(ty) => {
                let v = leaves[*cursor];
                *cursor += 1;
                VirtualNode::Arg(Arg::Var(v), *ty)
            }
            FlatShape::BoxedScalar(ty) => {
                let v = leaves[*cursor];
                *cursor += 1;
                VirtualNode::Nested(Box::new(VirtualVal::UnboxedScalar(*ty, v)))
            }
            FlatShape::Ctor {
                info,
                obj_fields,
                u_fields,
                s_fields,
            } => {
                let objs = obj_fields
                    .iter()
                    .map(|f| Self::from_shape_leaves(f, leaves, cursor))
                    .collect();
                let mut us = Vec::with_capacity(*u_fields as usize);
                for _ in 0..*u_fields {
                    us.push(leaves[*cursor]);
                    *cursor += 1;
                }
                let mut ss = Vec::with_capacity(s_fields.len());
                for &(off, ty) in s_fields {
                    ss.push((off, ty, leaves[*cursor]));
                    *cursor += 1;
                }
                VirtualNode::Nested(Box::new(VirtualVal::Ctor {
                    info: info.clone(),
                    obj_fields: objs,
                    u_fields: us,
                    s_fields: ss,
                }))
            }
        }
    }

    fn push_leaves(&self, out: &mut Vec<Arg>) {
        match self {
            VirtualVal::UnboxedScalar(_, v) => out.push(Arg::Var(*v)),
            VirtualVal::Ctor {
                obj_fields,
                u_fields,
                s_fields,
                ..
            } => {
                for f in obj_fields {
                    match f {
                        VirtualNode::Arg(a, _) => out.push(*a),
                        VirtualNode::Nested(sub) => sub.push_leaves(out),
                    }
                }
                for &u in u_fields {
                    out.push(Arg::Var(u));
                }
                for &(_, _, s) in s_fields {
                    out.push(Arg::Var(s));
                }
            }
            VirtualVal::ReadOnlyCtor(_) => {}
        }
    }

    fn push_counted_leaves(&self, out: &mut Vec<u32>) {
        match self {
            VirtualVal::UnboxedScalar(_, _) | VirtualVal::ReadOnlyCtor(_) => {}
            VirtualVal::Ctor { obj_fields, .. } => {
                for f in obj_fields {
                    match f {
                        VirtualNode::Arg(Arg::Var(v), ty) if is_counted_ty(*ty) => out.push(*v),
                        VirtualNode::Arg(_, _) => {}
                        VirtualNode::Nested(sub) => sub.push_counted_leaves(out),
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
fn rewrite_loop_body(
    head: &DeclHead,
    code: &Code,
    self_k: u32,
    worker_idx: usize,
    orig_callee_count: usize,
    param_kinds: &[FlatParamKind],
    var_shapes: &FxHashMap<u32, FlatShape>,
    ret_shape: &FlatShape,
    defs: &FxHashMap<u32, VarDef>,
    err_splits: &FxHashMap<u32, ErrSplit>,
    active_err_splits: &FxHashSet<u32>,
) -> Option<(Vec<Param>, Code, Vec<FlatCalleeRef>, Vec<Ty>)> {
    let mut next_var = code.nvars;
    let mut alloc_var = || {
        let v = next_var;
        next_var += 1;
        v
    };

    let mut flat_params: Vec<Param> = Vec::new();
    let mut vmap: FxHashMap<u32, VirtualVal> = FxHashMap::default();
    let mut alias: FxHashMap<u32, u32> = FxHashMap::default();
    let mut ro_slots_order: Vec<Option<Vec<ReadSlot>>> = vec![None; param_kinds.len()];

    for (pi, kind) in param_kinds.iter().enumerate() {
        let p = &head.params[pi];
        match kind {
            FlatParamKind::Keep => {
                flat_params.push(p.clone());
            }
            FlatParamKind::ReadOnlyCtor(slots) => {
                let mut slot_map = FxHashMap::default();
                for &slot in slots {
                    let nv = alloc_var();
                    flat_params.push(Param {
                        x: nv,
                        borrow: true,
                        ty: slot.ty(),
                    });
                    slot_map.insert(slot, nv);
                }
                vmap.insert(p.x, VirtualVal::ReadOnlyCtor(slot_map));
                ro_slots_order[pi] = Some(slots.clone());
            }
            FlatParamKind::LoopState(sh) => {
                let mut ltys = Vec::new();
                sh.leaf_tys(&mut ltys);
                let mut lvars = Vec::with_capacity(ltys.len());
                for ty in ltys {
                    let nv = alloc_var();
                    flat_params.push(Param {
                        x: nv,
                        borrow: false,
                        ty,
                    });
                    lvars.push(nv);
                }
                let mut cur = 0;
                let VirtualNode::Nested(vv) = VirtualVal::from_shape_leaves(sh, &lvars, &mut cur)
                else {
                    return None;
                };
                vmap.insert(p.x, *vv);
            }
        }
    }

    // Build callee map: original callees + self flat worker + optional FlatRetMulti sentinel.
    let mut callee_map: Vec<FlatCalleeRef> = (0..orig_callee_count as u32)
        .map(FlatCalleeRef::Normal)
        .collect();
    let flat_self_k = callee_map.len() as u32;
    callee_map.push(FlatCalleeRef::FlatWorker(worker_idx));
    let mut ret_tys = Vec::new();
    ret_shape.leaf_tys(&mut ret_tys);
    let ret_multi_k = if ret_tys.len() > 1 {
        let k = callee_map.len() as u32;
        callee_map.push(FlatCalleeRef::FlatRetMulti);
        Some(k)
    } else {
        None
    };

    // Identify folded reset_jps and their dropped `(tok_idx, is_sh_idx)` params + active tokens.
    let mut dropped_jp_params: FxHashMap<u32, FxHashSet<usize>> = FxHashMap::default();
    let mut active_tok_params: FxHashSet<u32> = FxHashSet::default();
    let mut active_is_sh_params: FxHashSet<u32> = FxHashSet::default();
    let mut active_zero_vars: FxHashSet<u32> = FxHashSet::default();
    for &is_sh in active_err_splits {
        let sp = &err_splits[&is_sh];
        let set = dropped_jp_params.entry(sp.reset_jp).or_default();
        set.insert(sp.tok_idx);
        set.insert(sp.is_sh_idx);
        active_tok_params.insert(sp.tok_param);
        active_is_sh_params.insert(sp.is_sh_param);
        if let Some(zv) = sp.zero_var {
            active_zero_vars.insert(zv);
        }
    }

    // Expand join point parameter lists for JPs that carry virtual `FlatShape` params or drop
    // folded `(tok, is_sh)` params.
    let mut new_jp_params: Vec<Vec<Param>> = Vec::with_capacity(code.jps.len());
    for (j, jp) in code.jps.iter().enumerate() {
        let dropped = dropped_jp_params.get(&(j as u32));
        let mut ps = Vec::new();
        for (pos, p) in jp.params.iter().enumerate() {
            if dropped.is_some_and(|d| d.contains(&pos)) {
                continue;
            }
            if let Some(sh) = var_shapes.get(&p.x)
                && sh.is_virtual()
            {
                let mut ltys = Vec::new();
                sh.leaf_tys(&mut ltys);
                let mut lvars = Vec::with_capacity(ltys.len());
                for ty in ltys {
                    let nv = alloc_var();
                    ps.push(Param {
                        x: nv,
                        borrow: p.borrow,
                        ty,
                    });
                    lvars.push(nv);
                }
                let mut cur = 0;
                let VirtualNode::Nested(vv) = VirtualVal::from_shape_leaves(sh, &lvars, &mut cur)
                else {
                    return None;
                };
                vmap.insert(p.x, *vv);
            } else {
                ps.push(p.clone());
            }
        }
        new_jp_params.push(ps);
    }

    // Pre-collect `Ctor` local defs so we can bind virtual `Ctor`s including their USet/SSet fields.
    let var_tys = collect_var_tys(&head.params, code);

    struct Ctx<'a> {
        self_k: u32,
        flat_self_k: u32,
        ret_multi_k: Option<u32>,
        param_kinds: &'a [FlatParamKind],
        ro_slots_order: &'a [Option<Vec<ReadSlot>>],
        var_shapes: &'a FxHashMap<u32, FlatShape>,
        ret_shape: &'a FlatShape,
        defs: &'a FxHashMap<u32, VarDef>,
        var_tys: &'a FxHashMap<u32, Ty>,
        active_err_splits: &'a FxHashSet<u32>,
        active_tok_params: &'a FxHashSet<u32>,
        active_is_sh_params: &'a FxHashSet<u32>,
        active_zero_vars: &'a FxHashSet<u32>,
        dropped_jp_params: &'a FxHashMap<u32, FxHashSet<usize>>,
        vmap: &'a mut FxHashMap<u32, VirtualVal>,
        alias: &'a mut FxHashMap<u32, u32>,
        next_var: &'a mut u32,
    }

    impl Ctx<'_> {
        fn resolve_var(&self, mut v: u32) -> u32 {
            for _ in 0..64 {
                if let Some(&to) = self.alias.get(&v) {
                    v = to;
                } else {
                    break;
                }
            }
            v
        }

        fn resolve_arg(&self, a: Arg) -> Arg {
            match a {
                Arg::Var(v) => Arg::Var(self.resolve_var(v)),
                Arg::Erased => Arg::Erased,
            }
        }

        fn alloc(&mut self) -> u32 {
            let v = *self.next_var;
            *self.next_var += 1;
            v
        }

        fn rewrite_block(&mut self, b: &Block, code: &Code) -> Option<Block> {
            let mut instrs = Vec::with_capacity(b.instrs.len());
            let tail_var = match &*b.term {
                Term::Ret(Arg::Var(x)) => Some(*x),
                _ => None,
            };
            let n = b.instrs.len();
            for (idx, ins) in b.instrs.iter().enumerate() {
                let is_self_tail = idx + 1 == n
                    && matches!(ins, Instr::VDecl(x, _, Expr::Fap(k, _)) if tail_var == Some(*x) && *k == self.self_k);
                match ins {
                    Instr::VDecl(x, ty, e) => {
                        if is_self_tail && let Expr::Fap(_, ys) = e {
                            let mut flat_args = Vec::new();
                            for (pi, a) in ys.iter().enumerate() {
                                match &self.param_kinds[pi] {
                                    FlatParamKind::Keep => {
                                        flat_args.push(self.resolve_arg(*a));
                                    }
                                    FlatParamKind::ReadOnlyCtor(_) => {
                                        let Arg::Var(rv) = a else { return None };
                                        let rv = self.resolve_var(*rv);
                                        let VirtualVal::ReadOnlyCtor(smap) = self.vmap.get(&rv)?
                                        else {
                                            return None;
                                        };
                                        for &slot in self.ro_slots_order[pi].as_ref()? {
                                            flat_args.push(Arg::Var(*smap.get(&slot)?));
                                        }
                                    }
                                    FlatParamKind::LoopState(_) => {
                                        let Arg::Var(sv) = a else { return None };
                                        let sv = self.resolve_var(*sv);
                                        let vv = self.vmap.get(&sv)?;
                                        vv.push_leaves(&mut flat_args);
                                    }
                                }
                            }
                            instrs.push(Instr::VDecl(
                                *x,
                                *ty,
                                Expr::Fap(self.flat_self_k, flat_args),
                            ));
                            continue;
                        }

                        // Virtualized Ctor definition?
                        if let Expr::Ctor(_, _) = e
                            && self.var_shapes.get(x).is_some_and(|s| matches!(s, FlatShape::Ctor { .. }))
                        {
                            let Some(VarDef::Ctor(cdef)) = self.defs.get(x) else {
                                return None;
                            };
                            let mut obj_nodes = Vec::with_capacity(cdef.obj_args.len());
                            for a in &cdef.obj_args {
                                match a {
                                    Arg::Var(av) => {
                                        let rav = self.resolve_var(*av);
                                        if let Some(sub) = self.vmap.get(&rav).cloned() {
                                            obj_nodes.push(VirtualNode::Nested(Box::new(sub)));
                                        } else {
                                            let aty =
                                                self.var_tys.get(av).copied().unwrap_or(Ty::Object);
                                            obj_nodes.push(VirtualNode::Arg(Arg::Var(rav), aty));
                                        }
                                    }
                                    Arg::Erased => {
                                        obj_nodes.push(VirtualNode::Arg(Arg::Erased, Ty::Erased));
                                    }
                                }
                            }
                            let u_fields = cdef
                                .u_vals
                                .iter()
                                .map(|&u| self.resolve_var(u))
                                .collect();
                            let s_fields = cdef
                                .s_vals
                                .iter()
                                .map(|&(off, sty, sv)| (off, sty, self.resolve_var(sv)))
                                .collect();
                            self.vmap.insert(
                                *x,
                                VirtualVal::Ctor {
                                    info: cdef.info.clone(),
                                    obj_fields: obj_nodes,
                                    u_fields,
                                    s_fields,
                                },
                            );
                            continue;
                        }

                        // Virtualized BoxedScalar definition?
                        if let Expr::Box(bty, u) = e
                            && matches!(self.var_shapes.get(x), Some(FlatShape::BoxedScalar(t)) if t == bty)
                        {
                            let ru = self.resolve_var(*u);
                            self.vmap.insert(*x, VirtualVal::UnboxedScalar(*bty, ru));
                            continue;
                        }

                        // Virtualized IsShared or folded `lean_box(0)` reset token?
                        if (matches!(e, Expr::IsShared(_)) && self.active_err_splits.contains(x))
                            || self.active_zero_vars.contains(x)
                        {
                            continue;
                        }

                        // Proj/UProj/SProj/Unbox on a virtual variable?
                        match e {
                            Expr::Proj(i, y) => {
                                let ry = self.resolve_var(*y);
                                if let Some(vv) = self.vmap.get(&ry).cloned() {
                                    match vv {
                                        VirtualVal::ReadOnlyCtor(smap) => {
                                            let slot = ReadSlot::Obj(*i, ty_to_u8(*ty));
                                            self.alias.insert(*x, *smap.get(&slot)?);
                                            continue;
                                        }
                                        VirtualVal::Ctor { obj_fields, .. } => {
                                            match obj_fields.get(*i as usize)? {
                                                VirtualNode::Arg(Arg::Var(v), _) => {
                                                    self.alias.insert(*x, *v);
                                                }
                                                VirtualNode::Arg(Arg::Erased, _) => {
                                                    instrs.push(Instr::VDecl(
                                                        *x,
                                                        *ty,
                                                        Expr::Ctor(
                                                            CtorInfo {
                                                                cidx: 0,
                                                                size: 0,
                                                                usize: 0,
                                                                ssize: 0,
                                                            },
                                                            Vec::new(),
                                                        ),
                                                    ));
                                                }
                                                VirtualNode::Nested(sub) => {
                                                    self.vmap.insert(*x, (**sub).clone());
                                                }
                                            }
                                            continue;
                                        }
                                        VirtualVal::UnboxedScalar(_, _) => return None,
                                    }
                                }
                            }
                            Expr::UProj(i, y) => {
                                let ry = self.resolve_var(*y);
                                if let Some(vv) = self.vmap.get(&ry).cloned() {
                                    match vv {
                                        VirtualVal::ReadOnlyCtor(smap) => {
                                            self.alias.insert(*x, *smap.get(&ReadSlot::USize(*i))?);
                                            continue;
                                        }
                                        VirtualVal::Ctor { info, u_fields, .. } => {
                                            let idx = (*i).checked_sub(info.size)? as usize;
                                            self.alias.insert(*x, *u_fields.get(idx)?);
                                            continue;
                                        }
                                        VirtualVal::UnboxedScalar(_, _) => return None,
                                    }
                                }
                            }
                            Expr::SProj(n_o, off, y) => {
                                let ry = self.resolve_var(*y);
                                if let Some(vv) = self.vmap.get(&ry).cloned() {
                                    match vv {
                                        VirtualVal::ReadOnlyCtor(smap) => {
                                            let slot =
                                                ReadSlot::Scalar(*n_o, *off, ty_to_u8(*ty));
                                            self.alias.insert(*x, *smap.get(&slot)?);
                                            continue;
                                        }
                                        VirtualVal::Ctor { s_fields, .. } => {
                                            let &(_, _, sv) = s_fields
                                                .iter()
                                                .find(|&&(o, st, _)| o == *off && st == *ty)?;
                                            self.alias.insert(*x, sv);
                                            continue;
                                        }
                                        VirtualVal::UnboxedScalar(_, _) => return None,
                                    }
                                }
                            }
                            Expr::Unbox(y) => {
                                let ry = self.resolve_var(*y);
                                if let Some(VirtualVal::UnboxedScalar(bty, uv)) = self.vmap.get(&ry)
                                {
                                    if bty != ty {
                                        return None;
                                    }
                                    self.alias.insert(*x, *uv);
                                    continue;
                                }
                            }
                            _ => {}
                        }

                        // Normal instruction: rewrite operand aliases.
                        instrs.push(Instr::VDecl(*x, *ty, rewrite_expr_aliases(e, self.alias)));
                    }
                    Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _)
                        if self.var_shapes.get(x).is_some_and(FlatShape::is_virtual) =>
                    {
                        // Already folded into `vmap[x]`.
                    }
                    Instr::Inc(x, cnt, check) => {
                        let rx = self.resolve_var(*x);
                        if let Some(vv) = self.vmap.get(&rx) {
                            let mut leaves = Vec::new();
                            vv.push_counted_leaves(&mut leaves);
                            for lv in leaves {
                                instrs.push(Instr::Inc(lv, *cnt, true));
                            }
                        } else {
                            instrs.push(Instr::Inc(rx, *cnt, *check));
                        }
                    }
                    Instr::Dec(x, cnt, check) => {
                        let rx = self.resolve_var(*x);
                        if let Some(vv) = self.vmap.get(&rx) {
                            let mut leaves = Vec::new();
                            vv.push_counted_leaves(&mut leaves);
                            for lv in leaves {
                                instrs.push(Instr::Dec(lv, *cnt, true));
                            }
                        } else {
                            instrs.push(Instr::Dec(rx, *cnt, *check));
                        }
                    }
                    Instr::Del(x) => {
                        let rx = self.resolve_var(*x);
                        if !self.active_tok_params.contains(&rx) {
                            instrs.push(Instr::Del(rx));
                        }
                    }
                    Instr::Set(x, i, a) => {
                        instrs.push(Instr::Set(self.resolve_var(*x), *i, self.resolve_arg(*a)));
                    }
                    Instr::SetTag(x, c) => {
                        instrs.push(Instr::SetTag(self.resolve_var(*x), *c));
                    }
                    Instr::USet(x, i, y) => {
                        instrs.push(Instr::USet(
                            self.resolve_var(*x),
                            *i,
                            self.resolve_var(*y),
                        ));
                    }
                    Instr::SSet(x, n_o, off, y, ty) => {
                        instrs.push(Instr::SSet(
                            self.resolve_var(*x),
                            *n_o,
                            *off,
                            self.resolve_var(*y),
                            *ty,
                        ));
                    }
                }
            }

            let term = match &*b.term {
                Term::Case(_, scrut, _, alts)
                    if self.active_err_splits.contains(scrut)
                        || self.active_is_sh_params.contains(scrut) =>
                {
                    let (_, _, arm1) = find_arm1(alts)?;
                    let sub = self.rewrite_block(arm1, code)?;
                    instrs.extend(sub.instrs);
                    *sub.term
                }
                Term::Case(n, scrut, ty, alts) => {
                    let r_scrut = self.resolve_var(*scrut);
                    let mut new_alts = Vec::with_capacity(alts.len());
                    for (cidx, hobjs, sub) in alts {
                        // SSA variable IDs are globally unique, so do NOT discard `vmap`/`alias`
                        // entries defined in a Case arm that dominates a join point!
                        let nb = self.rewrite_block(sub, code)?;
                        new_alts.push((*cidx, *hobjs, nb));
                    }
                    Term::Case(n.clone(), r_scrut, *ty, new_alts)
                }
                Term::Jmp(j, ys) => {
                    let dropped = self.dropped_jp_params.get(j);
                    let jp = &code.jps[*j as usize];
                    let mut new_args = Vec::new();
                    for (pos, (p, a)) in jp.params.iter().zip(ys).enumerate() {
                        if dropped.is_some_and(|d| d.contains(&pos)) {
                            continue;
                        }
                        if self.var_shapes.get(&p.x).is_some_and(FlatShape::is_virtual) {
                            let Arg::Var(av) = a else { return None };
                            let rav = self.resolve_var(*av);
                            let vv = self.vmap.get(&rav)?;
                            vv.push_leaves(&mut new_args);
                        } else {
                            new_args.push(self.resolve_arg(*a));
                        }
                    }
                    Term::Jmp(*j, new_args)
                }
                Term::Ret(Arg::Var(r)) => {
                    if matches!(b.instrs.last(), Some(Instr::VDecl(x, _, Expr::Fap(k, _))) if x == r && *k == self.self_k)
                    {
                        Term::Ret(Arg::Var(*r))
                    } else if self.ret_shape.is_virtual() {
                        let rr = self.resolve_var(*r);
                        let vv = self.vmap.get(&rr)?;
                        let mut leaves = Vec::new();
                        vv.push_leaves(&mut leaves);
                        if let Some(rm_k) = self.ret_multi_k {
                            let rv = self.alloc();
                            instrs.push(Instr::VDecl(rv, Ty::Object, Expr::Fap(rm_k, leaves)));
                            Term::Ret(Arg::Var(rv))
                        } else {
                            Term::Ret(*leaves.first()?)
                        }
                    } else {
                        Term::Ret(Arg::Var(self.resolve_var(*r)))
                    }
                }
                Term::Ret(Arg::Erased) => Term::Ret(Arg::Erased),
                Term::Unreachable => Term::Unreachable,
            };

            Some(Block {
                instrs,
                term: Box::new(term),
            })
        }
    }

    let mut ctx = Ctx {
        self_k,
        flat_self_k,
        ret_multi_k,
        param_kinds,
        ro_slots_order: &ro_slots_order,
        var_shapes,
        ret_shape,
        defs,
        var_tys: &var_tys,
        active_err_splits,
        active_tok_params: &active_tok_params,
        active_is_sh_params: &active_is_sh_params,
        active_zero_vars: &active_zero_vars,
        dropped_jp_params: &dropped_jp_params,
        vmap: &mut vmap,
        alias: &mut alias,
        next_var: &mut next_var,
    };

    let new_body = ctx.rewrite_block(&code.body, code)?;
    let reachable_order = compute_reachable_jps(code, active_err_splits, err_splits);
    let mut new_jp_bodies: Vec<Option<Block>> = vec![None; code.jps.len()];
    for &j in &reachable_order {
        let b = ctx.rewrite_block(&code.jps[j as usize].body, code)?;
        new_jp_bodies[j as usize] = Some(b);
    }
    let mut new_jps = Vec::with_capacity(code.jps.len());
    for (j, body_opt) in new_jp_bodies.into_iter().enumerate() {
        let body = body_opt.unwrap_or_else(|| Block {
            instrs: Vec::new(),
            term: Box::new(Term::Unreachable),
        });
        new_jps.push(JoinPoint {
            params: new_jp_params[j].clone(),
            body,
        });
    }

    let new_param_vars: Vec<u32> = flat_params.iter().map(|p| p.x).collect();
    let new_code = Code {
        body: new_body,
        jps: new_jps,
        nvars: next_var,
        params: new_param_vars,
    };
    Some((flat_params, new_code, callee_map, ret_tys))
}

fn rewrite_expr_aliases(e: &Expr, alias: &FxHashMap<u32, u32>) -> Expr {
    let rv = |mut v: u32| -> u32 {
        for _ in 0..64 {
            if let Some(&to) = alias.get(&v) {
                v = to;
            } else {
                break;
            }
        }
        v
    };
    let ra = |a: &Arg| -> Arg {
        match a {
            Arg::Var(v) => Arg::Var(rv(*v)),
            Arg::Erased => Arg::Erased,
        }
    };
    match e {
        Expr::Ctor(ci, ys) => Expr::Ctor(ci.clone(), ys.iter().map(ra).collect()),
        Expr::Reset(n, y) => Expr::Reset(*n, rv(*y)),
        Expr::Reuse(y, ci, u, ys) => Expr::Reuse(rv(*y), ci.clone(), *u, ys.iter().map(ra).collect()),
        Expr::Proj(i, y) => Expr::Proj(*i, rv(*y)),
        Expr::UProj(i, y) => Expr::UProj(*i, rv(*y)),
        Expr::SProj(n, o, y) => Expr::SProj(*n, *o, rv(*y)),
        Expr::Fap(k, ys) => Expr::Fap(*k, ys.iter().map(ra).collect()),
        Expr::Pap(k, ys) => Expr::Pap(*k, ys.iter().map(ra).collect()),
        Expr::Ap(x, ys) => Expr::Ap(rv(*x), ys.iter().map(ra).collect()),
        Expr::Box(t, y) => Expr::Box(*t, rv(*y)),
        Expr::Unbox(y) => Expr::Unbox(rv(*y)),
        Expr::Lit(l) => Expr::Lit(*l),
        Expr::IsShared(y) => Expr::IsShared(rv(*y)),
    }
}

/// Inline join points with exactly 1 incoming `Jmp` and 0 parameters (e.g. folded `resetjp` chains!)
/// so straight-line `Inc`/`Dec` pairs become adjacent in the same basic block.
fn collapse_single_pred_jps(code: &mut Code) {
    for _round in 0..16 {
        let mut counts = vec![0usize; code.jps.len()];
        fn count_jmps(b: &Block, counts: &mut [usize]) {
            match &*b.term {
                Term::Jmp(j, _) => {
                    if let Some(c) = counts.get_mut(*j as usize) {
                        *c += 1;
                    }
                }
                Term::Case(_, _, _, alts) => {
                    for (_, _, sub) in alts {
                        count_jmps(sub, counts);
                    }
                }
                _ => {}
            }
        }
        count_jmps(&code.body, &mut counts);
        for jp in &code.jps {
            count_jmps(&jp.body, &mut counts);
        }

        // Inline any JP with count == 1 and 0 params (guaranteed acyclic because single-predecessor
        // in Lean IR where JPs are lexically scoped and cannot recurse!).
        let to_inline: FxHashSet<u32> = code
            .jps
            .iter()
            .enumerate()
            .filter(|(j, jp)| counts[*j] == 1 && jp.params.is_empty())
            .map(|(j, _)| j as u32)
            .collect();
        if to_inline.is_empty() {
            break;
        }
        // Check none of `to_inline` jumps to itself directly.
        let mut taken: FxHashMap<u32, Block> = FxHashMap::default();
        for &j in &to_inline {
            let dummy = Block {
                instrs: Vec::new(),
                term: Box::new(Term::Unreachable),
            };
            let blk = std::mem::replace(&mut code.jps[j as usize].body, dummy);
            taken.insert(j, blk);
        }

        fn inline_in_block(b: &mut Block, taken: &mut FxHashMap<u32, Block>) -> bool {
            let mut did = false;
            loop {
                match &mut *b.term {
                    Term::Jmp(j, ys) if ys.is_empty() && taken.contains_key(j) => {
                        let target = taken.remove(j).unwrap();
                        b.instrs.extend(target.instrs);
                        b.term = target.term;
                        did = true;
                    }
                    Term::Case(_, _, _, alts) => {
                        for (_, _, sub) in alts {
                            did |= inline_in_block(sub, taken);
                        }
                        break;
                    }
                    _ => break,
                }
            }
            did
        }

        let mut progress = inline_in_block(&mut code.body, &mut taken);
        for jp in &mut code.jps {
            progress |= inline_in_block(&mut jp.body, &mut taken);
        }
        // Put back any blocks that weren't inlined (e.g. mutual dead cycle).
        for (j, blk) in taken {
            code.jps[j as usize].body = blk;
        }
        if !progress {
            break;
        }
    }
}

/// Cancel `Inc(v, n, _)` + `Dec(v, m, _)` within a basic block using a strict 2-phase window:
/// - Phase 1 (before any `Dec`): allows `Inc`s and pure read-only non-RC ops (`Proj`/`UProj`/`SProj`/
///   `Unbox`/`Box`/`Lit`).
/// - Phase 2 (once any `Dec` is seen): allows ONLY `Dec`s (no `Inc`s and no reads, preventing any
///   use-after-free even if two distinct SSA variables alias the same runtime object).
fn cancel_local_inc_dec(code: &mut Code) {
    fn clean_block(b: &mut Block) {
        let mut i = 0;
        while i < b.instrs.len() {
            let Instr::Inc(v, inc_cnt, _) = b.instrs[i] else {
                i += 1;
                continue;
            };
            if inc_cnt == 0 {
                i += 1;
                continue;
            }
            let mut found_dec = None;
            let mut saw_other_dec = false;
            for j in (i + 1)..b.instrs.len() {
                match &b.instrs[j] {
                    Instr::Dec(dv, dec_cnt, _) if *dv == v && *dec_cnt > 0 => {
                        found_dec = Some((j, *dec_cnt));
                        break;
                    }
                    Instr::Dec(dv, _, _) if *dv != v => {
                        saw_other_dec = true;
                    }
                    Instr::Inc(_, _, _) if !saw_other_dec => {}
                    Instr::VDecl(
                        _,
                        _,
                        Expr::Proj(_, _)
                        | Expr::UProj(_, _)
                        | Expr::SProj(_, _, _)
                        | Expr::Unbox(_)
                        | Expr::Box(_, _)
                        | Expr::Lit(_),
                    ) if !saw_other_dec => {}
                    _ => break,
                }
            }
            if let Some((j, dec_cnt)) = found_dec {
                let c = inc_cnt.min(dec_cnt);
                if inc_cnt == c {
                    b.instrs[i] = Instr::Inc(v, 0, true);
                } else if let Instr::Inc(_, ref mut ic, _) = b.instrs[i] {
                    *ic -= c;
                }
                if dec_cnt == c {
                    b.instrs[j] = Instr::Dec(v, 0, true);
                } else if let Instr::Dec(_, ref mut dc, _) = b.instrs[j] {
                    *dc -= c;
                }
            }
            i += 1;
        }
        b.instrs
            .retain(|ins| !matches!(ins, Instr::Inc(_, 0, _) | Instr::Dec(_, 0, _)));
        if let Term::Case(_, _, _, alts) = &mut *b.term {
            for (_, _, sub) in alts {
                clean_block(sub);
            }
        }
    }
    clean_block(&mut code.body);
    for jp in &mut code.jps {
        clean_block(&mut jp.body);
    }
}

/// Verify rewritten `code` with `lean_rt::ownership::check_with_budget == Ok(true)`.
#[allow(clippy::too_many_arguments)]
fn verify_code_ownership<FSig, FOb>(
    code: &Code,
    params: &[Param],
    ret_tys: &[Ty],
    callee_map: &[FlatCalleeRef],
    callees: &[ExeName],
    lookup_sig: &FSig,
    lookup_ob: &FOb,
    existing_workers: &[FlatWorker],
    self_worker: Option<(usize, &[Param])>,
) -> bool
where
    FSig: Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    FOb: Fn(&ExeName) -> Option<u64>,
{
    // If `code` has multi-value `FlatWorker` calls (`tok = Fap(fw, args); leaf_i = Proj(i, tok)`),
    // synthesize a temporary copy for ownership::check where `tok` has type `Ty::Erased` (not
    // counted) and each `leaf_i = Proj(i, tok)` is replaced by `leaf_i = Fap(owned_sentinel, [Erased])`
    // so `ownership::check_with_budget` checks every owned leaf consumption exactly!
    let mut check_code = code.clone();
    let owned_leaf_sentinel_k = callee_map.len() as u32;
    let has_multi_calls = rewrite_multi_calls_for_ownership_check(
        &mut check_code,
        callee_map,
        existing_workers,
        owned_leaf_sentinel_k,
    );

    // Pre-resolve every callee's exact `Vec<Param>` contract; decline if ANY called function has
    // an unknown contract (same strict rule as `exe_borrow.rs`).
    let mut resolved_params: Vec<Option<Vec<Param>>> = Vec::with_capacity(callee_map.len() + 1);
    let mut resolved_names: Vec<String> = Vec::with_capacity(callee_map.len() + 1);
    for &cref in callee_map {
        match cref {
            FlatCalleeRef::Normal(k) => {
                let Some(cname) = callees.get(k as usize) else {
                    return false;
                };
                resolved_names.push(cname.to_string());
                if let (Some((ptys, _)), Some(ob)) = (lookup_sig(cname), lookup_ob(cname)) {
                    let ps = ptys
                        .iter()
                        .enumerate()
                        .map(|(i, &ty)| Param {
                            x: i as u32,
                            borrow: i < 64 && ((ob >> i) & 1) != 0,
                            ty,
                        })
                        .collect();
                    resolved_params.push(Some(ps));
                } else {
                    resolved_params.push(None);
                }
            }
            FlatCalleeRef::FlatWorker(wi) => {
                if let Some((swi, sps)) = self_worker
                    && swi == wi
                {
                    resolved_names.push(format!("@fl_self_{wi}"));
                    resolved_params.push(Some(sps.to_vec()));
                } else if let Some(w) = existing_workers.get(wi) {
                    resolved_names.push(w.sym.clone());
                    resolved_params.push(Some(w.params.clone()));
                } else {
                    return false;
                }
            }
            FlatCalleeRef::FlatRetMulti => {
                resolved_names.push("@fl_ret_multi".to_owned());
                let ps = ret_tys
                    .iter()
                    .enumerate()
                    .map(|(i, &ty)| Param {
                        x: i as u32,
                        borrow: false,
                        ty,
                    })
                    .collect();
                resolved_params.push(Some(ps));
            }
        }
    }
    if has_multi_calls {
        resolved_names.push("@fl_owned_leaf".to_owned());
        resolved_params.push(Some(vec![Param {
            x: 0,
            borrow: true,
            ty: Ty::Erased,
        }]));
    }

    // Reject if any non-nullary `Fap` in `check_code` targets a callee with unknown contract.
    let mut used_faps = FxHashSet::default();
    fn collect_non_nullary_faps(b: &Block, out: &mut FxHashSet<u32>) {
        for ins in &b.instrs {
            if let Instr::VDecl(_, _, Expr::Fap(k, ys)) = ins
                && !ys.is_empty()
            {
                out.insert(*k);
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                collect_non_nullary_faps(sub, out);
            }
        }
    }
    collect_non_nullary_faps(&check_code.body, &mut used_faps);
    for jp in &check_code.jps {
        collect_non_nullary_faps(&jp.body, &mut used_faps);
    }
    for k in used_faps {
        if resolved_params.get(k as usize).and_then(Option::as_ref).is_none() {
            return false;
        }
    }

    let get_params = |k: u32| resolved_params.get(k as usize).cloned().flatten();
    let get_name = |k: u32| {
        resolved_names
            .get(k as usize)
            .cloned()
            .unwrap_or_default()
    };
    matches!(
        ownership::check_with_budget(&check_code, params, &get_params, &get_name, OWNERSHIP_BUDGET),
        Ok(true)
    )
}

fn rewrite_multi_calls_for_ownership_check(
    code: &mut Code,
    callee_map: &[FlatCalleeRef],
    existing_workers: &[FlatWorker],
    owned_leaf_sentinel_k: u32,
) -> bool {
    let mut changed = false;
    fn walk(
        b: &mut Block,
        callee_map: &[FlatCalleeRef],
        existing_workers: &[FlatWorker],
        sentinel_k: u32,
        changed: &mut bool,
    ) {
        let mut i = 0;
        while i < b.instrs.len() {
            if let Instr::VDecl(tok, _, Expr::Fap(k, _)) = b.instrs[i]
                && let Some(&FlatCalleeRef::FlatWorker(wi)) = callee_map.get(k as usize)
                && let Some(w) = existing_workers.get(wi)
                && w.ret_tys.len() > 1
            {
                let m = w.ret_tys.len();
                // Mark `tok` as `Ty::Erased` so `ownership::check` doesn't require consuming `tok`.
                if let Instr::VDecl(_, ref mut ty, _) = b.instrs[i] {
                    *ty = Ty::Erased;
                }
                for j in 0..m {
                    if let Some(Instr::VDecl(lv, lty, Expr::Proj(pj, py))) = b.instrs.get(i + 1 + j)
                        && *pj == j as u32
                        && *py == tok
                    {
                        b.instrs[i + 1 + j] = Instr::VDecl(
                            *lv,
                            *lty,
                            Expr::Fap(sentinel_k, vec![Arg::Erased]),
                        );
                    }
                }
                *changed = true;
                i += 1 + m;
                continue;
            }
            i += 1;
        }
        if let Term::Case(_, _, _, alts) = &mut *b.term {
            for (_, _, sub) in alts {
                walk(sub, callee_map, existing_workers, sentinel_k, changed);
            }
        }
    }
    walk(&mut code.body, callee_map, existing_workers, owned_leaf_sentinel_k, &mut changed);
    for jp in &mut code.jps {
        walk(&mut jp.body, callee_map, existing_workers, owned_leaf_sentinel_k, &mut changed);
    }
    changed
}

/// Try rewriting eligible call sites to flattened loops in caller `P`.
#[allow(clippy::too_many_arguments)]
fn try_rewrite_caller<FSig, FOb>(
    head: &DeclHead,
    code: &Code,
    callees: &[ExeName],
    spec_by_callee_k: &FxHashMap<u32, LoopFlatSpec>,
    lookup_sig: &FSig,
    lookup_ob: &FOb,
    workers: &[FlatWorker],
) -> Option<(Code, Vec<FlatCalleeRef>, Vec<usize>)>
where
    FSig: Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    FOb: Fn(&ExeName) -> Option<u64>,
{
    let orig_cmap: Vec<FlatCalleeRef> = (0..callees.len() as u32)
        .map(FlatCalleeRef::Normal)
        .collect();
    try_rewrite_caller_with_cmap(
        &head.params,
        head.ret,
        code,
        &orig_cmap,
        callees,
        spec_by_callee_k,
        None,
        lookup_sig,
        lookup_ob,
        workers,
    )
}

#[allow(clippy::too_many_arguments)]
fn try_rewrite_caller_with_cmap<FSig, FOb>(
    params: &[Param],
    ret_ty: Ty,
    code: &Code,
    orig_cmap: &[FlatCalleeRef],
    callees: &[ExeName],
    spec_by_callee_k: &FxHashMap<u32, LoopFlatSpec>,
    exclude_worker_idx: Option<usize>,
    lookup_sig: &FSig,
    lookup_ob: &FOb,
    workers: &[FlatWorker],
) -> Option<(Code, Vec<FlatCalleeRef>, Vec<usize>)>
where
    FSig: Fn(&ExeName) -> Option<(Vec<Ty>, Ty)>,
    FOb: Fn(&ExeName) -> Option<u64>,
{
    if count_code_instrs(code) > MAX_FN_INSTRS {
        return None;
    }

    let mut cur_code = code.clone();
    let mut cur_cmap = orig_cmap.to_vec();
    let mut used_workers: Vec<usize> = Vec::new();
    let mut any_rewritten = false;

    // Rewrite up to 8 eligible loop call sites in `P` one at a time, verifying each step!
    for _step in 0..8 {
        let Some((cand_code, cand_cmap, wi)) = try_rewrite_one_call_site(
            params,
            &cur_code,
            &cur_cmap,
            spec_by_callee_k,
            exclude_worker_idx,
        ) else {
            break;
        };
        let mut cleaned = cand_code;
        collapse_single_pred_jps(&mut cleaned);
        cancel_local_inc_dec(&mut cleaned);
        let ret_slice = [ret_ty];
        if verify_code_ownership(
            &cleaned,
            params,
            &ret_slice,
            &cand_cmap,
            callees,
            lookup_sig,
            lookup_ob,
            workers,
            exclude_worker_idx.map(|i| (i, params)),
        ) {
            cur_code = cleaned;
            cur_cmap = cand_cmap;
            used_workers.push(wi);
            any_rewritten = true;
        } else {
            break;
        }
    }

    any_rewritten.then_some((cur_code, cur_cmap, used_workers))
}

/// Count how many times each variable is read across `code` (distinguishing `Dec` vs other uses).
struct UseSummary {
    total_reads: FxHashMap<u32, usize>,
    dec_reads: FxHashMap<u32, usize>,
    inc_reads: FxHashMap<u32, usize>,
    non_dec_reads: FxHashMap<u32, usize>,
}

fn count_uses(code: &Code) -> UseSummary {
    let mut s = UseSummary {
        total_reads: FxHashMap::default(),
        dec_reads: FxHashMap::default(),
        inc_reads: FxHashMap::default(),
        non_dec_reads: FxHashMap::default(),
    };
    fn walk(b: &Block, s: &mut UseSummary) {
        for ins in &b.instrs {
            match ins {
                Instr::Dec(x, _, _) => {
                    *s.total_reads.entry(*x).or_default() += 1;
                    *s.dec_reads.entry(*x).or_default() += 1;
                }
                Instr::Inc(x, _, _) => {
                    *s.total_reads.entry(*x).or_default() += 1;
                    *s.inc_reads.entry(*x).or_default() += 1;
                    *s.non_dec_reads.entry(*x).or_default() += 1;
                }
                Instr::VDecl(_, _, e) => {
                    for v in expr_reads(e) {
                        *s.total_reads.entry(v).or_default() += 1;
                        *s.non_dec_reads.entry(v).or_default() += 1;
                    }
                }
                Instr::Set(x, _, a) => {
                    *s.total_reads.entry(*x).or_default() += 1;
                    *s.non_dec_reads.entry(*x).or_default() += 1;
                    if let Arg::Var(v) = a {
                        *s.total_reads.entry(*v).or_default() += 1;
                        *s.non_dec_reads.entry(*v).or_default() += 1;
                    }
                }
                Instr::SetTag(x, _) | Instr::Del(x) => {
                    *s.total_reads.entry(*x).or_default() += 1;
                    *s.non_dec_reads.entry(*x).or_default() += 1;
                }
                Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
                    // Initializer USet/SSet on a local Ctor doesn't count as an escape read of `x`,
                    // only `y` is read!
                    *s.total_reads.entry(*y).or_default() += 1;
                    *s.non_dec_reads.entry(*y).or_default() += 1;
                    let _ = x;
                }
            }
        }
        match &*b.term {
            Term::Case(_, x, _, alts) => {
                *s.total_reads.entry(*x).or_default() += 1;
                *s.non_dec_reads.entry(*x).or_default() += 1;
                for (_, _, sub) in alts {
                    walk(sub, s);
                }
            }
            Term::Ret(Arg::Var(v)) => {
                *s.total_reads.entry(*v).or_default() += 1;
                *s.non_dec_reads.entry(*v).or_default() += 1;
            }
            Term::Jmp(_, ys) => {
                for a in ys {
                    if let Arg::Var(v) = a {
                        *s.total_reads.entry(*v).or_default() += 1;
                        *s.non_dec_reads.entry(*v).or_default() += 1;
                    }
                }
            }
            _ => {}
        }
    }
    walk(&code.body, &mut s);
    for jp in &code.jps {
        walk(&jp.body, &mut s);
    }
    s
}

/// Find the first eligible `res = Fap(L, args)` in `code` and rewrite that call site.
fn try_rewrite_one_call_site(
    params: &[Param],
    code: &Code,
    orig_cmap: &[FlatCalleeRef],
    spec_by_callee_k: &FxHashMap<u32, LoopFlatSpec>,
    exclude_worker_idx: Option<usize>,
) -> Option<(Code, Vec<FlatCalleeRef>, usize)> {
    let defs = collect_defs(params, code);
    let uses = count_uses(code);
    let err_splits = analyze_err_splits(code, &defs);
    let var_tys = collect_var_tys(params, code);

    // Find all call sites `(res_var, callee_k, args)` targeting a flattened loop.
    let mut call_sites: Vec<(u32, u32, Vec<Arg>)> = Vec::new();
    fn find_calls(
        b: &Block,
        orig_cmap: &[FlatCalleeRef],
        spec_by_callee_k: &FxHashMap<u32, LoopFlatSpec>,
        exclude_worker_idx: Option<usize>,
        out: &mut Vec<(u32, u32, Vec<Arg>)>,
    ) {
        for ins in &b.instrs {
            if let Instr::VDecl(res, _, Expr::Fap(k, ys)) = ins
                && let Some(&FlatCalleeRef::Normal(orig_k)) = orig_cmap.get(*k as usize)
                && let Some(spec) = spec_by_callee_k.get(&orig_k)
                && exclude_worker_idx != Some(spec.worker_idx)
                && ys.len() == spec.param_kinds.len()
            {
                out.push((*res, *k, ys.clone()));
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, sub) in alts {
                find_calls(sub, orig_cmap, spec_by_callee_k, exclude_worker_idx, out);
            }
        }
    }
    find_calls(&code.body, orig_cmap, spec_by_callee_k, exclude_worker_idx, &mut call_sites);
    for jp in &code.jps {
        find_calls(&jp.body, orig_cmap, spec_by_callee_k, exclude_worker_idx, &mut call_sites);
    }

    for (res_var, call_k, args) in call_sites {
        let FlatCalleeRef::Normal(orig_k) = orig_cmap[call_k as usize] else {
            continue;
        };
        let spec = &spec_by_callee_k[&orig_k];
        if let Some((new_code, new_cmap)) = rewrite_call_site(
            code,
            orig_cmap,
            res_var,
            &args,
            spec,
            &defs,
            &uses,
            &err_splits,
            &var_tys,
        ) {
            return Some((new_code, new_cmap, spec.worker_idx));
        }
    }
    None
}

/// Plan for eliding local `s0` / `range` allocations and unpacking `res` at one call site.
#[allow(clippy::too_many_arguments)]
fn rewrite_call_site(
    code: &Code,
    orig_cmap: &[FlatCalleeRef],
    res_var: u32,
    args: &[Arg],
    spec: &LoopFlatSpec,
    defs: &FxHashMap<u32, VarDef>,
    uses: &UseSummary,
    err_splits: &FxHashMap<u32, ErrSplit>,
    var_tys: &FxHashMap<u32, Ty>,
) -> Option<(Code, Vec<FlatCalleeRef>)> {
    let mut next_var = code.nvars;
    let mut alloc_var = || {
        let v = next_var;
        next_var += 1;
        v
    };

    // 1. Plan pre-call argument flattening & dead allocation elision (`saved_before`).
    let mut saved_before = 0usize;
    let mut elided_vars: FxHashSet<u32> = FxHashSet::default();
    let mut elided_ro_decs: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    let mut pre_instrs: Vec<Instr> = Vec::new();
    let mut flat_args: Vec<Arg> = Vec::new();

    for (pi, kind) in spec.param_kinds.iter().enumerate() {
        match kind {
            FlatParamKind::Keep => {
                flat_args.push(args[pi]);
            }
            FlatParamKind::ReadOnlyCtor(slots) => {
                let Arg::Var(v) = args[pi] else { return None };
                // Check if `v` is locally constructed and ONLY used by this call + Dec(v, 1, _).
                let can_elide = if let Some(VarDef::Ctor(cdef)) = defs.get(&v)
                    && uses.non_dec_reads.get(&v).copied().unwrap_or(0) == 1
                    && uses.inc_reads.get(&v).copied().unwrap_or(0) == 0
                    && uses.dec_reads.get(&v).copied().unwrap_or(0) >= 1
                {
                    // Verify every required ReadSlot exists in `cdef`.
                    slots.iter().all(|slot| match *slot {
                        ReadSlot::Obj(f, _) => (f as usize) < cdef.obj_args.len(),
                        ReadSlot::USize(f) => {
                            f >= cdef.info.size && (f - cdef.info.size) < cdef.info.usize
                        }
                        ReadSlot::Scalar(n_o, off, tc) => {
                            n_o == cdef.info.size + cdef.info.usize
                                && cdef
                                    .s_vals
                                    .iter()
                                    .any(|&(o, t, _)| o == off && t == ty_from_u8(tc))
                        }
                    })
                } else {
                    false
                };
                if can_elide {
                    let Some(VarDef::Ctor(cdef)) = defs.get(&v) else {
                        return None;
                    };
                    elided_vars.insert(v);
                    saved_before += 1;
                    let dec_fields: Vec<u32> = cdef
                        .obj_args
                        .iter()
                        .filter_map(|a| match a {
                            Arg::Var(fv)
                                if is_counted_ty(
                                    var_tys.get(fv).copied().unwrap_or(Ty::Object),
                                ) =>
                            {
                                Some(*fv)
                            }
                            _ => None,
                        })
                        .collect();
                    elided_ro_decs.insert(v, dec_fields);
                    for &slot in slots {
                        match slot {
                            ReadSlot::Obj(f, _) => flat_args.push(cdef.obj_args[f as usize]),
                            ReadSlot::USize(f) => {
                                flat_args.push(Arg::Var(cdef.u_vals[(f - cdef.info.size) as usize]));
                            }
                            ReadSlot::Scalar(_, off, tc) => {
                                let &(_, _, sv) = cdef
                                    .s_vals
                                    .iter()
                                    .find(|&&(o, t, _)| o == off && t == ty_from_u8(tc))?;
                                flat_args.push(Arg::Var(sv));
                            }
                        }
                    }
                } else {
                    // Not locally constructed (e.g. static closed Range): project fields before call.
                    for &slot in slots {
                        let pv = alloc_var();
                        match slot {
                            ReadSlot::Obj(f, tc) => {
                                pre_instrs.push(Instr::VDecl(pv, ty_from_u8(tc), Expr::Proj(f, v)));
                            }
                            ReadSlot::USize(f) => {
                                pre_instrs.push(Instr::VDecl(pv, Ty::USize, Expr::UProj(f, v)));
                            }
                            ReadSlot::Scalar(n_o, off, tc) => {
                                pre_instrs.push(Instr::VDecl(
                                    pv,
                                    ty_from_u8(tc),
                                    Expr::SProj(n_o, off, v),
                                ));
                            }
                        }
                        flat_args.push(Arg::Var(pv));
                    }
                }
            }
            FlatParamKind::LoopState(shape) => {
                let Arg::Var(v) = args[pi] else { return None };
                extract_state_arg(
                    v,
                    shape,
                    defs,
                    uses,
                    var_tys,
                    &mut elided_vars,
                    &mut saved_before,
                    &mut pre_instrs,
                    &mut flat_args,
                    &mut alloc_var,
                )?;
            }
        }
    }

    // 2. Plan post-call `res_var` virtualization (`added_after`)!
    let mut new_cmap = orig_cmap.to_vec();
    let flat_callee_k = new_cmap.len() as u32;
    new_cmap.push(FlatCalleeRef::FlatWorker(spec.worker_idx));

    let mut post_call_instrs = Vec::new();
    let res_virtual: Option<VirtualVal> = if !spec.ret_shape.is_virtual() {
        post_call_instrs.push(Instr::VDecl(
            res_var,
            spec.ret_tys[0],
            Expr::Fap(flat_callee_k, flat_args),
        ));
        None
    } else if spec.ret_tys.len() == 1 {
        let lv = alloc_var();
        post_call_instrs.push(Instr::VDecl(
            lv,
            spec.ret_tys[0],
            Expr::Fap(flat_callee_k, flat_args),
        ));
        let mut cur = 0;
        let VirtualNode::Nested(vv) =
            VirtualVal::from_shape_leaves(&spec.ret_shape, &[lv], &mut cur)
        else {
            return None;
        };
        Some(*vv)
    } else {
        let tok = alloc_var();
        post_call_instrs.push(Instr::VDecl(
            tok,
            Ty::Object,
            Expr::Fap(flat_callee_k, flat_args),
        ));
        let mut lvars = Vec::with_capacity(spec.ret_tys.len());
        for (i, &lty) in spec.ret_tys.iter().enumerate() {
            let lv = alloc_var();
            post_call_instrs.push(Instr::VDecl(lv, lty, Expr::Proj(i as u32, tok)));
            lvars.push(lv);
        }
        let mut cur = 0;
        let VirtualNode::Nested(vv) =
            VirtualVal::from_shape_leaves(&spec.ret_shape, &lvars, &mut cur)
        else {
            return None;
        };
        Some(*vv)
    };

    // Try virtualizing `res_var` through `P`'s post-call code first; if any sub-node hits a
    // non-virtual use, materialize only that sub-node and count exact `added_after`.
    let (new_code, added_after) = if let Some(rv_val) = res_virtual {
        if let Some((c, added)) = rewrite_caller_with_virtual_res(
            code,
            res_var,
            &spec.ret_shape,
            rv_val.clone(),
            &elided_vars,
            &elided_ro_decs,
            &pre_instrs,
            &post_call_instrs,
            err_splits,
            &mut next_var,
        ) {
            (c, added)
        } else {
            // Fallback: materialize `res_var` immediately after the call!
            let added = spec.ret_shape.heap_allocs();
            if added > saved_before {
                return None;
            }
            let mut mat_instrs = post_call_instrs;
            let mat_var = materialize_virtual_val(&rv_val, &mut mat_instrs, &mut next_var)?;
            // Bind `res_var` to `mat_var` by replacing the last VDecl's target variable.
            let c = apply_simple_caller_rewrite(
                code,
                res_var,
                mat_var,
                &elided_vars,
                &elided_ro_decs,
                &pre_instrs,
                &mat_instrs,
                next_var,
            )?;
            (c, added)
        }
    } else {
        let c = apply_simple_caller_rewrite(
            code,
            res_var,
            res_var,
            &elided_vars,
            &elided_ro_decs,
            &pre_instrs,
            &post_call_instrs,
            next_var,
        )?;
        (c, 0)
    };

    // 3. Enforce strict 0-iteration allocation bound (`added_after <= saved_before`) and
    //    profitability (either loop-carried state was flattened, or 0-iter allocs strictly drop!).
    let has_loop_state = spec
        .param_kinds
        .iter()
        .any(|k| matches!(k, FlatParamKind::LoopState(_)));
    if added_after > saved_before {
        return None;
    }
    if !has_loop_state && saved_before <= added_after {
        return None;
    }

    Some((new_code, new_cmap))
}

#[allow(clippy::too_many_arguments)]
fn extract_state_arg(
    v: u32,
    shape: &FlatShape,
    defs: &FxHashMap<u32, VarDef>,
    uses: &UseSummary,
    var_tys: &FxHashMap<u32, Ty>,
    elided_vars: &mut FxHashSet<u32>,
    saved_before: &mut usize,
    pre_instrs: &mut Vec<Instr>,
    flat_args: &mut Vec<Arg>,
    alloc_var: &mut dyn FnMut() -> u32,
) -> Option<()> {
    let single_use = uses.total_reads.get(&v).copied().unwrap_or(0) == 1
        && uses.inc_reads.get(&v).copied().unwrap_or(0) == 0
        && uses.dec_reads.get(&v).copied().unwrap_or(0) == 0;
    match shape {
        FlatShape::Leaf(_) => {
            flat_args.push(Arg::Var(v));
            Some(())
        }
        FlatShape::BoxedScalar(bty) => {
            if single_use
                && let Some(&VarDef::Box(def_ty, u)) = defs.get(&v)
                && def_ty == *bty
            {
                elided_vars.insert(v);
                if is_heap_boxed_scalar(*bty) {
                    *saved_before += 1;
                }
                flat_args.push(Arg::Var(u));
            } else {
                let u = alloc_var();
                pre_instrs.push(Instr::VDecl(u, *bty, Expr::Unbox(v)));
                pre_instrs.push(Instr::Dec(v, 1, true));
                flat_args.push(Arg::Var(u));
            }
            Some(())
        }
        FlatShape::Ctor {
            info,
            obj_fields,
            u_fields,
            s_fields,
        } => {
            if single_use
                && let Some(VarDef::Ctor(cdef)) = defs.get(&v)
                && ctor_info_eq(&cdef.info, info)
                && cdef.info.usize == *u_fields
                && cdef.obj_args.len() == obj_fields.len()
                && cdef
                    .s_vals
                    .iter()
                    .map(|&(o, t, _)| (o, t))
                    .eq(s_fields.iter().copied())
            {
                elided_vars.insert(v);
                *saved_before += 1;
                for (a, fsh) in cdef.obj_args.iter().zip(obj_fields) {
                    match a {
                        Arg::Var(fv) => extract_state_arg(
                            *fv,
                            fsh,
                            defs,
                            uses,
                            var_tys,
                            elided_vars,
                            saved_before,
                            pre_instrs,
                            flat_args,
                            alloc_var,
                        )?,
                        Arg::Erased => {
                            if fsh.is_virtual() {
                                return None;
                            }
                            flat_args.push(Arg::Erased);
                        }
                    }
                }
                for &u in &cdef.u_vals {
                    flat_args.push(Arg::Var(u));
                }
                for &(_, _, sv) in &cdef.s_vals {
                    flat_args.push(Arg::Var(sv));
                }
            } else {
                // Non-elided Ctor: project owned leaves and Dec `v`!
                let mut child_projs = Vec::with_capacity(obj_fields.len());
                for (i, fsh) in obj_fields.iter().enumerate() {
                    let pv = alloc_var();
                    let fty = match fsh {
                        FlatShape::Leaf(t) => *t,
                        _ => Ty::Object,
                    };
                    pre_instrs.push(Instr::VDecl(pv, fty, Expr::Proj(i as u32, v)));
                    if is_counted_ty(fty) {
                        pre_instrs.push(Instr::Inc(pv, 1, true));
                    }
                    child_projs.push((pv, fsh));
                }
                let mut u_projs = Vec::with_capacity(*u_fields as usize);
                for i in info.size..(info.size + *u_fields) {
                    let pv = alloc_var();
                    pre_instrs.push(Instr::VDecl(pv, Ty::USize, Expr::UProj(i, v)));
                    u_projs.push(pv);
                }
                let mut s_projs = Vec::with_capacity(s_fields.len());
                let n_o = info.size + *u_fields;
                for &(off, sty) in s_fields {
                    let pv = alloc_var();
                    pre_instrs.push(Instr::VDecl(pv, sty, Expr::SProj(n_o, off, v)));
                    s_projs.push(pv);
                }
                pre_instrs.push(Instr::Dec(v, 1, true));
                for (pv, fsh) in child_projs {
                    extract_state_arg(
                        pv,
                        fsh,
                        defs,
                        uses,
                        var_tys,
                        elided_vars,
                        saved_before,
                        pre_instrs,
                        flat_args,
                        alloc_var,
                    )?;
                }
                for u in u_projs {
                    flat_args.push(Arg::Var(u));
                }
                for s in s_projs {
                    flat_args.push(Arg::Var(s));
                }
            }
            Some(())
        }
    }
}

fn materialize_virtual_val(
    vv: &VirtualVal,
    out: &mut Vec<Instr>,
    next_var: &mut u32,
) -> Option<u32> {
    match vv {
        VirtualVal::UnboxedScalar(bty, uv) => {
            let v = *next_var;
            *next_var += 1;
            out.push(Instr::VDecl(v, Ty::Object, Expr::Box(*bty, *uv)));
            Some(v)
        }
        VirtualVal::Ctor {
            info,
            obj_fields,
            u_fields,
            s_fields,
        } => {
            let mut obj_args = Vec::with_capacity(obj_fields.len());
            for f in obj_fields {
                match f {
                    VirtualNode::Arg(a, _) => obj_args.push(*a),
                    VirtualNode::Nested(sub) => {
                        let fv = materialize_virtual_val(sub, out, next_var)?;
                        obj_args.push(Arg::Var(fv));
                    }
                }
            }
            let v = *next_var;
            *next_var += 1;
            out.push(Instr::VDecl(v, Ty::Object, Expr::Ctor(info.clone(), obj_args)));
            for (idx, &uv) in u_fields.iter().enumerate() {
                out.push(Instr::USet(v, info.size + idx as u32, uv));
            }
            let n_o = info.size + info.usize;
            for &(off, sty, sv) in s_fields {
                out.push(Instr::SSet(v, n_o, off, sv, sty));
            }
            Some(v)
        }
        VirtualVal::ReadOnlyCtor(_) => None,
    }
}

fn virtual_val_heap_allocs(vv: &VirtualVal) -> usize {
    match vv {
        VirtualVal::UnboxedScalar(bty, _) => usize::from(is_heap_boxed_scalar(*bty)),
        VirtualVal::Ctor { obj_fields, .. } => {
            1 + obj_fields
                .iter()
                .map(|f| match f {
                    VirtualNode::Arg(_, _) => 0,
                    VirtualNode::Nested(sub) => virtual_val_heap_allocs(sub),
                })
                .sum::<usize>()
        }
        VirtualVal::ReadOnlyCtor(_) => 0,
    }
}

/// Rewrite caller `P`, keeping `res_var` virtual across post-call `Proj`/`Unbox`/`Inc`/`Dec` and
/// verified `ExpandResetReuse` splits, materializing any sub-node at most once when it enters a
/// non-virtual context (e.g. `Prod` reconstruction at `return`).
#[allow(clippy::too_many_arguments)]
fn rewrite_caller_with_virtual_res(
    code: &Code,
    res_var: u32,
    ret_shape: &FlatShape,
    rv_val: VirtualVal,
    elided_vars: &FxHashSet<u32>,
    elided_ro_decs: &FxHashMap<u32, Vec<u32>>,
    pre_instrs: &[Instr],
    post_call_instrs: &[Instr],
    err_splits: &FxHashMap<u32, ErrSplit>,
    next_var: &mut u32,
) -> Option<(Code, usize)> {
    // First discover which virtual variables and ErrSplits descend from `res_var`.
    let mut vmap: FxHashMap<u32, VirtualVal> = FxHashMap::default();
    vmap.insert(res_var, rv_val);
    let mut alias: FxHashMap<u32, u32> = FxHashMap::default();
    let mut active_err_splits: FxHashSet<u32> = FxHashSet::default();
    let mut active_tok_params: FxHashSet<u32> = FxHashSet::default();
    let mut active_is_sh_params: FxHashSet<u32> = FxHashSet::default();
    let mut active_zero_vars: FxHashSet<u32> = FxHashSet::default();
    let mut dropped_jp_params: FxHashMap<u32, FxHashSet<usize>> = FxHashMap::default();

    // Propagate `vmap` across straight-line `Proj` and verified `ErrSplit`s in `code` to find
    // all active `ErrSplit`s on `res_var` and its sub-nodes.
    let mut res_shapes: FxHashMap<u32, FlatShape> = FxHashMap::default();
    res_shapes.insert(res_var, ret_shape.clone());
    loop {
        let mut changed = false;
        fn scan_block(
            b: &Block,
            res_shapes: &mut FxHashMap<u32, FlatShape>,
            err_splits: &FxHashMap<u32, ErrSplit>,
            active_err_splits: &mut FxHashSet<u32>,
            changed: &mut bool,
        ) {
            for ins in &b.instrs {
                if let Instr::VDecl(x, _, Expr::Proj(i, y)) = ins
                    && let Some(FlatShape::Ctor { obj_fields, .. }) = res_shapes.get(y).cloned()
                    && let Some(fsh) = obj_fields.get(*i as usize)
                    && fsh.is_virtual()
                    && !res_shapes.contains_key(x)
                {
                    res_shapes.insert(*x, fsh.clone());
                    *changed = true;
                }
                if let Instr::VDecl(x, _, Expr::IsShared(y)) = ins
                    && let Some(FlatShape::Ctor { info, .. }) = res_shapes.get(y)
                    && let Some(sp) = err_splits.get(x)
                    && sp.compatible_with(info)
                    && active_err_splits.insert(*x)
                {
                    *changed = true;
                }
            }
            if let Term::Case(_, _, _, alts) = &*b.term {
                for (_, _, sub) in alts {
                    scan_block(sub, res_shapes, err_splits, active_err_splits, changed);
                }
            }
        }
        scan_block(&code.body, &mut res_shapes, err_splits, &mut active_err_splits, &mut changed);
        for jp in &code.jps {
            scan_block(&jp.body, &mut res_shapes, err_splits, &mut active_err_splits, &mut changed);
        }
        if !changed {
            break;
        }
    }

    for &is_sh in &active_err_splits {
        let sp = &err_splits[&is_sh];
        let set = dropped_jp_params.entry(sp.reset_jp).or_default();
        set.insert(sp.tok_idx);
        set.insert(sp.is_sh_idx);
        active_tok_params.insert(sp.tok_param);
        active_is_sh_params.insert(sp.is_sh_param);
        if let Some(zv) = sp.zero_var {
            active_zero_vars.insert(zv);
        }
    }

    // Track whether any virtual variable is materialized more than once on a path (forbidden so
    // we never duplicate allocations or violate ownership!).
    struct CallerCtx<'a> {
        res_var: u32,
        elided_vars: &'a FxHashSet<u32>,
        elided_ro_decs: &'a FxHashMap<u32, Vec<u32>>,
        pre_instrs: &'a [Instr],
        post_call_instrs: &'a [Instr],
        active_err_splits: &'a FxHashSet<u32>,
        active_tok_params: &'a FxHashSet<u32>,
        active_is_sh_params: &'a FxHashSet<u32>,
        active_zero_vars: &'a FxHashSet<u32>,
        dropped_jp_params: &'a FxHashMap<u32, FxHashSet<usize>>,
        vmap: &'a mut FxHashMap<u32, VirtualVal>,
        alias: &'a mut FxHashMap<u32, u32>,
        materialized: &'a mut FxHashSet<u32>,
        next_var: &'a mut u32,
        saw_call: bool,
    }

    impl CallerCtx<'_> {
        fn resolve(&self, mut v: u32) -> u32 {
            for _ in 0..64 {
                if let Some(&to) = self.alias.get(&v) {
                    v = to;
                } else {
                    break;
                }
            }
            v
        }

        fn ensure_concrete(
            &mut self,
            v: u32,
            out: &mut Vec<Instr>,
            path_added: &mut usize,
        ) -> Option<u32> {
            let rv = self.resolve(v);
            if let Some(vv) = self.vmap.get(&rv).cloned() {
                if !self.materialized.insert(rv) {
                    // Would materialize the same virtual node twice -> bail out to safe fallback!
                    return None;
                }
                *path_added += virtual_val_heap_allocs(&vv);
                let mv = materialize_virtual_val(&vv, out, self.next_var)?;
                Some(mv)
            } else {
                Some(rv)
            }
        }

        fn ensure_arg(
            &mut self,
            a: Arg,
            out: &mut Vec<Instr>,
            path_added: &mut usize,
        ) -> Option<Arg> {
            match a {
                Arg::Var(v) => Some(Arg::Var(self.ensure_concrete(v, out, path_added)?)),
                Arg::Erased => Some(Arg::Erased),
            }
        }

        fn rewrite_block(
            &mut self,
            b: &Block,
            code: &Code,
            in_folded_reuse_arm: bool,
        ) -> Option<(Block, usize)> {
            let mut instrs = Vec::with_capacity(b.instrs.len());
            let mut local_added = 0usize;
            for ins in &b.instrs {
                match ins {
                    Instr::VDecl(x, _, _) if *x == self.res_var => {
                        self.saw_call = true;
                        instrs.extend_from_slice(self.pre_instrs);
                        instrs.extend_from_slice(self.post_call_instrs);
                        continue;
                    }
                    Instr::VDecl(x, _, _) if self.elided_vars.contains(x) => {
                        continue;
                    }
                    Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _)
                        if self.elided_vars.contains(x) =>
                    {
                        continue;
                    }
                    Instr::Dec(x, 1, _) if self.elided_ro_decs.contains_key(x) => {
                        for &fv in &self.elided_ro_decs[x] {
                            instrs.push(Instr::Dec(self.resolve(fv), 1, true));
                        }
                        continue;
                    }
                    Instr::Del(x) if self.active_tok_params.contains(&self.resolve(*x)) => {
                        continue;
                    }
                    Instr::VDecl(x, _, Expr::IsShared(_)) if self.active_err_splits.contains(x) => {
                        continue;
                    }
                    Instr::VDecl(x, _, _) if self.active_zero_vars.contains(x) => {
                        continue;
                    }
                    Instr::VDecl(x, ty, Expr::Proj(i, y)) => {
                        let ry = self.resolve(*y);
                        if let Some(vv) = self.vmap.get(&ry).cloned() {
                            match vv {
                                VirtualVal::Ctor { obj_fields, .. } => {
                                    match obj_fields.get(*i as usize)? {
                                        VirtualNode::Arg(Arg::Var(v), _) => {
                                            self.alias.insert(*x, *v);
                                        }
                                        VirtualNode::Arg(Arg::Erased, _) => {
                                            instrs.push(Instr::VDecl(
                                                *x,
                                                *ty,
                                                Expr::Ctor(
                                                    CtorInfo {
                                                        cidx: 0,
                                                        size: 0,
                                                        usize: 0,
                                                        ssize: 0,
                                                    },
                                                    Vec::new(),
                                                ),
                                            ));
                                        }
                                        VirtualNode::Nested(sub) => {
                                            self.vmap.insert(*x, (**sub).clone());
                                        }
                                    }
                                    continue;
                                }
                                _ => return None,
                            }
                        }
                        instrs.push(Instr::VDecl(*x, *ty, Expr::Proj(*i, ry)));
                    }
                    Instr::VDecl(x, ty, Expr::UProj(i, y)) => {
                        let ry = self.resolve(*y);
                        if let Some(VirtualVal::Ctor { info, u_fields, .. }) = self.vmap.get(&ry) {
                            let idx = (*i).checked_sub(info.size)? as usize;
                            self.alias.insert(*x, *u_fields.get(idx)?);
                            continue;
                        }
                        instrs.push(Instr::VDecl(*x, *ty, Expr::UProj(*i, ry)));
                    }
                    Instr::VDecl(x, ty, Expr::SProj(n_o, off, y)) => {
                        let ry = self.resolve(*y);
                        if let Some(VirtualVal::Ctor { s_fields, .. }) = self.vmap.get(&ry) {
                            let &(_, _, sv) =
                                s_fields.iter().find(|&&(o, st, _)| o == *off && st == *ty)?;
                            self.alias.insert(*x, sv);
                            continue;
                        }
                        instrs.push(Instr::VDecl(*x, *ty, Expr::SProj(*n_o, *off, ry)));
                    }
                    Instr::VDecl(x, ty, Expr::Unbox(y)) => {
                        let ry = self.resolve(*y);
                        if let Some(VirtualVal::UnboxedScalar(bty, uv)) = self.vmap.get(&ry) {
                            if bty != ty {
                                return None;
                            }
                            self.alias.insert(*x, *uv);
                            continue;
                        }
                        instrs.push(Instr::VDecl(*x, *ty, Expr::Unbox(ry)));
                    }
                    Instr::Inc(x, cnt, check) => {
                        let rx = self.resolve(*x);
                        if let Some(vv) = self.vmap.get(&rx) {
                            let mut leaves = Vec::new();
                            vv.push_counted_leaves(&mut leaves);
                            for lv in leaves {
                                instrs.push(Instr::Inc(lv, *cnt, true));
                            }
                        } else {
                            instrs.push(Instr::Inc(rx, *cnt, *check));
                        }
                    }
                    Instr::Dec(x, cnt, check) => {
                        let rx = self.resolve(*x);
                        if let Some(vv) = self.vmap.get(&rx) {
                            let mut leaves = Vec::new();
                            vv.push_counted_leaves(&mut leaves);
                            for lv in leaves {
                                instrs.push(Instr::Dec(lv, *cnt, true));
                            }
                        } else {
                            instrs.push(Instr::Dec(rx, *cnt, *check));
                        }
                    }
                    Instr::VDecl(x, ty, e) => {
                        let ne = match e {
                            Expr::Ctor(ci, ys) => {
                                // A heap Ctor in `r_arm1` of a folded ExpandResetReuse split is an
                                // allocation that stock avoids on the exclusive (`isShared == 0`)
                                // path, so charge it to `local_added` for the 0-iteration bound!
                                if in_folded_reuse_arm
                                    && (ci.size > 0 || ci.usize > 0 || ci.ssize > 0)
                                {
                                    local_added += 1;
                                }
                                let mut nys = Vec::with_capacity(ys.len());
                                for &a in ys {
                                    nys.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                                }
                                Expr::Ctor(ci.clone(), nys)
                            }
                            Expr::Fap(k, ys) => {
                                let mut nys = Vec::with_capacity(ys.len());
                                for &a in ys {
                                    nys.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                                }
                                Expr::Fap(*k, nys)
                            }
                            Expr::Pap(k, ys) => {
                                let mut nys = Vec::with_capacity(ys.len());
                                for &a in ys {
                                    nys.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                                }
                                Expr::Pap(*k, nys)
                            }
                            Expr::Ap(f, ys) => {
                                let nf = self.ensure_concrete(*f, &mut instrs, &mut local_added)?;
                                let mut nys = Vec::with_capacity(ys.len());
                                for &a in ys {
                                    nys.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                                }
                                Expr::Ap(nf, nys)
                            }
                            Expr::Reset(n, y) => {
                                Expr::Reset(*n, self.ensure_concrete(*y, &mut instrs, &mut local_added)?)
                            }
                            Expr::Reuse(y, ci, u, ys) => {
                                let ny = self.ensure_concrete(*y, &mut instrs, &mut local_added)?;
                                let mut nys = Vec::with_capacity(ys.len());
                                for &a in ys {
                                    nys.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                                }
                                Expr::Reuse(ny, ci.clone(), *u, nys)
                            }
                            Expr::Box(bty, y) => Expr::Box(*bty, self.resolve(*y)),
                            Expr::Lit(l) => Expr::Lit(*l),
                            Expr::IsShared(y) => {
                                if self.vmap.contains_key(&self.resolve(*y)) {
                                    return None;
                                }
                                Expr::IsShared(self.resolve(*y))
                            }
                            Expr::Proj(_, _) | Expr::UProj(_, _) | Expr::SProj(_, _, _) | Expr::Unbox(_) => {
                                unreachable!()
                            }
                        };
                        instrs.push(Instr::VDecl(*x, *ty, ne));
                    }
                    Instr::Set(x, i, a) => {
                        let rx = self.resolve(*x);
                        if self.vmap.contains_key(&rx) {
                            return None;
                        }
                        let na = self.ensure_arg(*a, &mut instrs, &mut local_added)?;
                        instrs.push(Instr::Set(rx, *i, na));
                    }
                    Instr::SetTag(x, c) => {
                        let rx = self.resolve(*x);
                        if self.vmap.contains_key(&rx) {
                            return None;
                        }
                        instrs.push(Instr::SetTag(rx, *c));
                    }
                    Instr::USet(x, i, y) => {
                        instrs.push(Instr::USet(self.resolve(*x), *i, self.resolve(*y)));
                    }
                    Instr::SSet(x, n_o, off, y, ty) => {
                        instrs.push(Instr::SSet(
                            self.resolve(*x),
                            *n_o,
                            *off,
                            self.resolve(*y),
                            *ty,
                        ));
                    }
                    Instr::Del(x) => {
                        let rx = self.resolve(*x);
                        if self.vmap.contains_key(&rx) {
                            return None;
                        }
                        instrs.push(Instr::Del(rx));
                    }
                }
            }

            let (term, tail_added) = match &*b.term {
                Term::Case(_, scrut, _, alts)
                    if self.active_err_splits.contains(scrut)
                        || self.active_is_sh_params.contains(scrut) =>
                {
                    let is_reuse = self.active_is_sh_params.contains(scrut);
                    let (_, _, arm1) = find_arm1(alts)?;
                    let (sub, sub_added) = self.rewrite_block(arm1, code, is_reuse)?;
                    instrs.extend(sub.instrs);
                    (*sub.term, sub_added)
                }
                Term::Case(n, scrut, ty, alts) => {
                    let rs = self.resolve(*scrut);
                    if self.vmap.contains_key(&rs) {
                        return None;
                    }
                    let mut new_alts = Vec::with_capacity(alts.len());
                    let mut max_arm = 0usize;
                    for (cidx, hobjs, sub) in alts {
                        let saved_mat = self.materialized.clone();
                        let (nb, arm_added) = self.rewrite_block(sub, code, false)?;
                        *self.materialized = saved_mat;
                        max_arm = max_arm.max(arm_added);
                        new_alts.push((*cidx, *hobjs, nb));
                    }
                    (Term::Case(n.clone(), rs, *ty, new_alts), max_arm)
                }
                Term::Jmp(j, ys) => {
                    let dropped = self.dropped_jp_params.get(j);
                    let mut new_args = Vec::new();
                    for (pos, &a) in ys.iter().enumerate() {
                        if dropped.is_some_and(|d| d.contains(&pos)) {
                            continue;
                        }
                        new_args.push(self.ensure_arg(a, &mut instrs, &mut local_added)?);
                    }
                    (Term::Jmp(*j, new_args), 0)
                }
                Term::Ret(a) => {
                    let na = self.ensure_arg(*a, &mut instrs, &mut local_added)?;
                    (Term::Ret(na), 0)
                }
                Term::Unreachable => (Term::Unreachable, 0),
            };

            Some((
                Block {
                    instrs,
                    term: Box::new(term),
                },
                local_added + tail_added,
            ))
        }
    }

    let mut materialized = FxHashSet::default();
    let mut ctx = CallerCtx {
        res_var,
        elided_vars,
        elided_ro_decs,
        pre_instrs,
        post_call_instrs,
        active_err_splits: &active_err_splits,
        active_tok_params: &active_tok_params,
        active_is_sh_params: &active_is_sh_params,
        active_zero_vars: &active_zero_vars,
        dropped_jp_params: &dropped_jp_params,
        vmap: &mut vmap,
        alias: &mut alias,
        materialized: &mut materialized,
        next_var,
        saw_call: false,
    };

    let (new_body, body_local_added) = ctx.rewrite_block(&code.body, code, false)?;
    let reachable_order = compute_reachable_jps(code, &active_err_splits, err_splits);
    let mut new_jp_bodies: Vec<Option<Block>> = vec![None; code.jps.len()];
    let mut jp_local_added: Vec<usize> = vec![0; code.jps.len()];
    for &j in &reachable_order {
        let saved_mat = ctx.materialized.clone();
        let (b, la) = ctx.rewrite_block(&code.jps[j as usize].body, code, false)?;
        *ctx.materialized = saved_mat;
        new_jp_bodies[j as usize] = Some(b);
        jp_local_added[j as usize] = la;
    }
    if !ctx.saw_call {
        return None;
    }
    // Exact worst-case added heap allocations along any path from `new_body` through the acyclic
    // JP DAG (reverse topological DP over `reachable_order`).
    fn max_block_path(
        b: &Block,
        jp_total: &FxHashMap<u32, usize>,
    ) -> usize {
        match &*b.term {
            Term::Jmp(j, _) => jp_total.get(j).copied().unwrap_or(0),
            Term::Case(_, _, _, alts) => alts
                .iter()
                .map(|(_, _, sub)| max_block_path(sub, jp_total))
                .max()
                .unwrap_or(0),
            Term::Ret(_) | Term::Unreachable => 0,
        }
    }
    let mut jp_total: FxHashMap<u32, usize> = FxHashMap::default();
    for &j in reachable_order.iter().rev() {
        let Some(ref b) = new_jp_bodies[j as usize] else {
            continue;
        };
        let succ = max_block_path(b, &jp_total);
        jp_total.insert(j, jp_local_added[j as usize] + succ);
    }
    let added = body_local_added + max_block_path(&new_body, &jp_total);

    let mut new_jps = Vec::with_capacity(code.jps.len());
    for (j, jp) in code.jps.iter().enumerate() {
        let dropped = dropped_jp_params.get(&(j as u32));
        let ps: Vec<Param> = jp
            .params
            .iter()
            .enumerate()
            .filter(|(pos, _)| !dropped.is_some_and(|d| d.contains(pos)))
            .map(|(_, p)| p.clone())
            .collect();
        let body = new_jp_bodies[j].take().unwrap_or_else(|| Block {
            instrs: Vec::new(),
            term: Box::new(Term::Unreachable),
        });
        new_jps.push(JoinPoint { params: ps, body });
    }
    let new_code = Code {
        body: new_body,
        jps: new_jps,
        nvars: *ctx.next_var,
        params: code.params.clone(),
    };
    Some((new_code, added))
}

/// Simple caller rewrite where `res_var` is replaced directly by `mat_var` (no post-call
/// virtualization needed).
#[allow(clippy::too_many_arguments)]
fn apply_simple_caller_rewrite(
    code: &Code,
    res_var: u32,
    mat_var: u32,
    elided_vars: &FxHashSet<u32>,
    elided_ro_decs: &FxHashMap<u32, Vec<u32>>,
    pre_instrs: &[Instr],
    call_and_mat_instrs: &[Instr],
    nvars: u32,
) -> Option<Code> {
    let mut alias = FxHashMap::default();
    if mat_var != res_var {
        alias.insert(res_var, mat_var);
    }
    fn walk(
        b: &Block,
        res_var: u32,
        elided_vars: &FxHashSet<u32>,
        elided_ro_decs: &FxHashMap<u32, Vec<u32>>,
        pre_instrs: &[Instr],
        call_and_mat_instrs: &[Instr],
        alias: &FxHashMap<u32, u32>,
        saw_call: &mut bool,
    ) -> Block {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        let rv = |v: u32| alias.get(&v).copied().unwrap_or(v);
        let ra = |a: Arg| match a {
            Arg::Var(v) => Arg::Var(rv(v)),
            Arg::Erased => Arg::Erased,
        };
        for ins in &b.instrs {
            match ins {
                Instr::VDecl(x, _, _) if *x == res_var => {
                    *saw_call = true;
                    instrs.extend_from_slice(pre_instrs);
                    instrs.extend_from_slice(call_and_mat_instrs);
                }
                Instr::VDecl(x, _, _) if elided_vars.contains(x) => {}
                Instr::USet(x, _, _) | Instr::SSet(x, _, _, _, _) if elided_vars.contains(x) => {}
                Instr::Dec(x, 1, _) if elided_ro_decs.contains_key(x) => {
                    for &fv in &elided_ro_decs[x] {
                        instrs.push(Instr::Dec(rv(fv), 1, true));
                    }
                }
                Instr::VDecl(x, ty, e) => {
                    instrs.push(Instr::VDecl(*x, *ty, rewrite_expr_aliases(e, alias)));
                }
                Instr::Set(x, i, a) => instrs.push(Instr::Set(rv(*x), *i, ra(*a))),
                Instr::SetTag(x, c) => instrs.push(Instr::SetTag(rv(*x), *c)),
                Instr::USet(x, i, y) => instrs.push(Instr::USet(rv(*x), *i, rv(*y))),
                Instr::SSet(x, n, o, y, t) => instrs.push(Instr::SSet(rv(*x), *n, *o, rv(*y), *t)),
                Instr::Inc(x, c, chk) => instrs.push(Instr::Inc(rv(*x), *c, *chk)),
                Instr::Dec(x, c, chk) => instrs.push(Instr::Dec(rv(*x), *c, *chk)),
                Instr::Del(x) => instrs.push(Instr::Del(rv(*x))),
            }
        }
        let term = match &*b.term {
            Term::Case(n, s, t, alts) => Term::Case(
                n.clone(),
                rv(*s),
                *t,
                alts.iter()
                    .map(|(c, h, sub)| {
                        (
                            *c,
                            *h,
                            walk(
                                sub,
                                res_var,
                                elided_vars,
                                elided_ro_decs,
                                pre_instrs,
                                call_and_mat_instrs,
                                alias,
                                saw_call,
                            ),
                        )
                    })
                    .collect(),
            ),
            Term::Jmp(j, ys) => Term::Jmp(*j, ys.iter().map(|&a| ra(a)).collect()),
            Term::Ret(a) => Term::Ret(ra(*a)),
            Term::Unreachable => Term::Unreachable,
        };
        Block {
            instrs,
            term: Box::new(term),
        }
    }
    let mut saw_call = false;
    let body = walk(
        &code.body,
        res_var,
        elided_vars,
        elided_ro_decs,
        pre_instrs,
        call_and_mat_instrs,
        &alias,
        &mut saw_call,
    );
    let jps = code
        .jps
        .iter()
        .map(|jp| JoinPoint {
            params: jp.params.clone(),
            body: walk(
                &jp.body,
                res_var,
                elided_vars,
                elided_ro_decs,
                pre_instrs,
                call_and_mat_instrs,
                &alias,
                &mut saw_call,
            ),
        })
        .collect();
    saw_call.then_some(Code {
        body,
        jps,
        nvars,
        params: code.params.clone(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::obj::Obj;
    use lean_rt::views::Name;

    fn mk_name(s: &str) -> lean_rt::obj::Ref<'static, Name> {
        Obj::<Name>::of_str(s).persist()
    }

    fn mk_head(name: &str, params: Vec<Param>, ret: Ty) -> DeclHead {
        DeclHead::new(mk_name(name), params, ret, None)
    }

    fn ci(cidx: u32, size: u32, usize_: u32, ssize: u32) -> CtorInfo {
        CtorInfo {
            cidx,
            size,
            usize: usize_,
            ssize,
        }
    }

    fn param(x: u32, borrow: bool, ty: Ty) -> Param {
        Param { x, borrow, ty }
    }

    /// 1. Plain `Proj`/`Dec`/`Ctor` loop (`scanWordsFor` pattern: `ByteArray × UInt32` + `Range`).
    #[test]
    fn flattens_plain_proj_dec_ctor_loop_and_range() {
        // Callees: 0 = loop, 1 = Nat.decLt, 2 = Nat.add, 3 = UInt32.add, 4 = caller
        let callees = vec![
            ExeName::from_strs(&["loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["UInt32", "add"]),
            ExeName::from_strs(&["caller"]),
        ];
        // loop(range: @& Obj, state: Obj, i: Obj) -> Obj
        //   stop = Proj(1, range); step = Proj(2, range)
        //   c = Nat.decLt(i, stop)
        //   case c of
        //     0 => Dec(i); Ret(state)
        //     1 => out = Proj(0, state); Inc(out); acc_box = Proj(1, state); Inc(acc_box); Dec(state);
        //          acc = Unbox(acc_box):U32; Dec(acc_box);
        //          acc2 = UInt32.add(acc, acc);
        //          acc2_box = Box(U32, acc2);
        //          st2 = Ctor(0, [out, acc2_box]);
        //          i2 = Nat.add(i, step); Dec(i);
        //          r = loop(range, st2, i2); Ret(r)
        let loop_head = mk_head(
            "loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 15,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Proj(1, 0)),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(2, 0)),
                    Instr::VDecl(5, Ty::U8, Expr::Fap(1, vec![Arg::Var(2), Arg::Var(3)])),
                ],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    5,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(6, Ty::Object, Expr::Proj(0, 1)),
                                    Instr::Inc(6, 1, true),
                                    Instr::VDecl(7, Ty::Object, Expr::Proj(1, 1)),
                                    Instr::Inc(7, 1, true),
                                    Instr::Dec(1, 1, true),
                                    Instr::VDecl(8, Ty::U32, Expr::Unbox(7)),
                                    Instr::Dec(7, 1, true),
                                    Instr::VDecl(
                                        9,
                                        Ty::U32,
                                        Expr::Fap(3, vec![Arg::Var(8), Arg::Var(8)]),
                                    ),
                                    Instr::VDecl(10, Ty::Object, Expr::Box(Ty::U32, 9)),
                                    Instr::VDecl(
                                        11,
                                        Ty::Object,
                                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(6), Arg::Var(10)]),
                                    ),
                                    Instr::VDecl(
                                        12,
                                        Ty::Object,
                                        Expr::Fap(2, vec![Arg::Var(2), Arg::Var(4)]),
                                    ),
                                    Instr::Dec(2, 1, true),
                                    Instr::VDecl(
                                        13,
                                        Ty::Object,
                                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(11), Arg::Var(12)]),
                                    ),
                                ],
                                term: Box::new(Term::Ret(Arg::Var(13))),
                            },
                        ),
                    ],
                )),
            },
        };

        // caller(out: Obj, acc: U32, n: Obj) -> Obj
        //   zero = Lit(0); one = Lit(1); range = Ctor(0, [zero, n, one]);
        //   acc_b = Box(U32, acc); s0 = Ctor(0, [out, acc_b]);
        //   res = loop(range, s0, zero); Dec(range);
        //   r_out = Proj(0, res); Inc(r_out); r_acc_b = Proj(1, res); Inc(r_acc_b); Dec(res);
        //   Dec(r_acc_b); Ret(r_out)
        let caller_head = mk_head(
            "caller",
            vec![
                param(0, false, Ty::Object),
                param(1, false, Ty::U32),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let caller_code = Code {
            params: vec![0, 1, 2],
            nvars: 13,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(12, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(4, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(1))),
                    Instr::VDecl(
                        5,
                        Ty::Object,
                        Expr::Ctor(
                            ci(0, 3, 0, 0),
                            vec![Arg::Var(3), Arg::Var(2), Arg::Var(4)],
                        ),
                    ),
                    Instr::VDecl(6, Ty::Object, Expr::Box(Ty::U32, 1)),
                    Instr::VDecl(
                        7,
                        Ty::Object,
                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(0), Arg::Var(6)]),
                    ),
                    Instr::VDecl(
                        8,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(5), Arg::Var(7), Arg::Var(12)]),
                    ),
                    Instr::Dec(5, 1, true),
                    Instr::VDecl(9, Ty::Object, Expr::Proj(0, 8)),
                    Instr::Inc(9, 1, true),
                    Instr::VDecl(10, Ty::Object, Expr::Proj(1, 8)),
                    Instr::Inc(10, 1, true),
                    Instr::Dec(8, 1, true),
                    Instr::Dec(10, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(9))),
            },
        };

        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_head, caller_code, callees[4].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "UInt32.add" => Some((vec![Ty::U32, Ty::U32], Ty::U32)),
                "caller" => Some((vec![Ty::Object, Ty::U32, Ty::Object], Ty::Object)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "loop" => Some(0b001),
                "Nat.decLt" => Some(0b11),
                "Nat.add" => Some(0b11),
                "UInt32.add" => Some(0),
                "caller" => Some(0),
                _ => None,
            }
        };

        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert_eq!(plan.workers.len(), 1, "expected 1 flat worker");
        assert!(plan.rewritten_callers.contains_key(&1), "caller should be rewritten");
        let w = &plan.workers[0];
        // Params: stop(@&), step(@&), out(owned), acc(U32), i(owned)
        assert_eq!(w.params.len(), 5);
        assert_eq!(w.ret_tys, vec![Ty::Object, Ty::U32]);
        // Verify ZERO Ctor/Box allocations remain inside `w.code`!
        fn has_alloc(b: &Block) -> bool {
            for ins in &b.instrs {
                if matches!(ins, Instr::VDecl(_, _, Expr::Ctor(_, _) | Expr::Box(_, _))) {
                    return true;
                }
            }
            if let Term::Case(_, _, _, alts) = &*b.term {
                return alts.iter().any(|(_, _, s)| has_alloc(s));
            }
            false
        }
        assert!(!has_alloc(&w.code.body), "flat worker should have zero Ctor/Box allocs");
        // Verify ZERO Inc/Dec on `out` inside `w.code` (exclusivity preserved!).
        let out_param = w.params[2].x;
        let has_out_rc = match &*w.code.body.term {
            Term::Case(_, _, _, alts) => alts[1]
                .2
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Inc(x, _, _) | Instr::Dec(x, _, _) if *x == out_param)),
            _ => true,
        };
        assert!(!has_out_rc, "Inc/Dec on `out` leaf should be cancelled");
    }

    /// 2. Arbitrary (non-ExpandResetReuse) `IsShared` MUST be rejected!
    #[test]
    fn rejects_arbitrary_is_shared_on_loop_state() {
        let callees = vec![
            ExeName::from_strs(&["loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["caller"]),
        ];
        // loop(n: @& Obj, s: Obj, i: Obj) -> Obj
        //   sh = IsShared(s)
        //   case sh of
        //     0 => Dec(i); Ret(s)    // OBSERVABLY DIFFERENT from arm 1!
        //     1 => a = Proj(0, s); Inc(a); Dec(s); s2 = Ctor(0, [a]); i2 = Nat.add(i, n); Dec(i); r = loop(n, s2, i2); Ret(r)
        let loop_head = mk_head(
            "loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 10,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(3, Ty::U8, Expr::IsShared(1))],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 1)),
                                    Instr::Inc(4, 1, true),
                                    Instr::Dec(1, 1, true),
                                    Instr::VDecl(
                                        5,
                                        Ty::Object,
                                        Expr::Ctor(ci(0, 1, 0, 0), vec![Arg::Var(4)]),
                                    ),
                                    Instr::VDecl(
                                        6,
                                        Ty::Object,
                                        Expr::Fap(2, vec![Arg::Var(2), Arg::Var(0)]),
                                    ),
                                    Instr::Dec(2, 1, true),
                                    Instr::VDecl(
                                        7,
                                        Ty::Object,
                                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(5), Arg::Var(6)]),
                                    ),
                                ],
                                term: Box::new(Term::Ret(Arg::Var(7))),
                            },
                        ),
                    ],
                )),
            },
        };
        let caller_head = mk_head(
            "caller",
            vec![param(0, false, Ty::Object), param(1, false, Ty::Object)],
            Ty::Object,
        );
        let caller_code = Code {
            params: vec![0, 1],
            nvars: 6,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Ctor(ci(0, 1, 0, 0), vec![Arg::Var(1)])),
                    Instr::VDecl(3, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        4,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(2), Arg::Var(3)]),
                    ),
                    Instr::Dec(0, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(4))),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_head, caller_code, callees[3].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "caller" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "loop" => Some(0b001),
                "Nat.add" => Some(0b11),
                "caller" => Some(0),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert!(plan.workers.is_empty(), "arbitrary IsShared must NOT be flattened");
    }

    /// 3. 0-iteration allocation bound: caller forwarding a parameter `s0` straight to `loop` and
    ///    returning `res` directly must NOT be rewritten (`added_after = 1 > saved_before = 0`).
    #[test]
    fn enforces_zero_iteration_allocation_bound() {
        let callees = vec![
            ExeName::from_strs(&["loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["wrapper"]),
        ];
        let loop_head = mk_head(
            "loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 12,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(
                    3,
                    Ty::U8,
                    Expr::Fap(1, vec![Arg::Var(2), Arg::Var(0)]),
                )],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 1)),
                                    Instr::Inc(4, 1, true),
                                    Instr::VDecl(5, Ty::Object, Expr::Proj(1, 1)),
                                    Instr::Inc(5, 1, true),
                                    Instr::Dec(1, 1, true),
                                    Instr::VDecl(
                                        6,
                                        Ty::Object,
                                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(5), Arg::Var(4)]),
                                    ),
                                    Instr::VDecl(
                                        7,
                                        Ty::Object,
                                        Expr::Fap(2, vec![Arg::Var(2), Arg::Var(0)]),
                                    ),
                                    Instr::Dec(2, 1, true),
                                    Instr::VDecl(
                                        8,
                                        Ty::Object,
                                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(6), Arg::Var(7)]),
                                    ),
                                ],
                                term: Box::new(Term::Ret(Arg::Var(8))),
                            },
                        ),
                    ],
                )),
            },
        };
        // wrapper(n: Obj, s0: Obj) -> Obj = r = loop(n, s0, 0); Dec(n); Ret(r)
        // saved_before = 0 (s0 is a param!), added_after = 1 (must rebuild pair on return!)
        let wrapper_head = mk_head(
            "wrapper",
            vec![param(0, false, Ty::Object), param(1, false, Ty::Object)],
            Ty::Object,
        );
        let wrapper_code = Code {
            params: vec![0, 1],
            nvars: 5,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        3,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(1), Arg::Var(2)]),
                    ),
                    Instr::Dec(0, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (wrapper_head, wrapper_code, callees[3].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "wrapper" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "loop" => Some(0b001),
                "Nat.decLt" => Some(0b11),
                "Nat.add" => Some(0b11),
                "wrapper" => Some(0),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert!(
            plan.rewritten_callers.is_empty() && plan.workers.is_empty(),
            "wrapper with saved_before=0 < added_after=1 must not be rewritten"
        );
    }

    /// 4. Verified `ExpandResetReuse` split + scalar `Ext4` struct (`Ctor(0, 0, 16)` with 4 U32 fields).
    #[test]
    fn flattens_verified_expand_reset_reuse_and_scalar_struct() {
        let callees = vec![
            ExeName::from_strs(&["loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["UInt32", "add"]),
            ExeName::from_strs(&["caller"]),
        ];
        // loop(n: @& Obj, ef: Obj, i: Obj) -> Obj
        //   where ef is Ctor(0, 0, 0, 16) with 4 x U32 scalar fields at offsets 0,4,8,12,
        //   unpacked via ExpandResetReuse (resetjp + reusejp) with unchanged fields 2,3!
        let loop_head = mk_head(
            "loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 22,
            jps: vec![
                // jp0 = resetjp(tok=10, is_sh=11)
                JoinPoint {
                    params: vec![param(10, false, Ty::Object), param(11, false, Ty::U8)],
                    body: Block {
                        instrs: vec![Instr::VDecl(
                            12,
                            Ty::U32,
                            Expr::Fap(3, vec![Arg::Var(4), Arg::Var(5)]),
                        )],
                        term: Box::new(Term::Case(
                            mk_name("Bool").to_owned(),
                            11,
                            Ty::U8,
                            vec![
                                (
                                    Some(0),
                                    None,
                                    Block {
                                        instrs: vec![Instr::SSet(10, 0, 0, 12, Ty::U32)],
                                        term: Box::new(Term::Jmp(1, vec![Arg::Var(10)])),
                                    },
                                ),
                                (
                                    Some(1),
                                    None,
                                    Block {
                                        instrs: vec![
                                            Instr::VDecl(
                                                13,
                                                Ty::Object,
                                                Expr::Ctor(ci(0, 0, 0, 16), vec![]),
                                            ),
                                            Instr::SSet(13, 0, 0, 12, Ty::U32),
                                            Instr::SSet(13, 0, 4, 5, Ty::U32),
                                            Instr::SSet(13, 0, 8, 6, Ty::U32),
                                            Instr::SSet(13, 0, 12, 7, Ty::U32),
                                        ],
                                        term: Box::new(Term::Jmp(1, vec![Arg::Var(13)])),
                                    },
                                ),
                            ],
                        )),
                    },
                },
                // jp1 = reusejp(ef_next=14)
                JoinPoint {
                    params: vec![param(14, false, Ty::Object)],
                    body: Block {
                        instrs: vec![
                            Instr::VDecl(15, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(1))),
                            Instr::VDecl(
                                16,
                                Ty::Object,
                                Expr::Fap(2, vec![Arg::Var(2), Arg::Var(15)]),
                            ),
                            Instr::Dec(15, 1, true),
                            Instr::Dec(2, 1, true),
                            Instr::VDecl(
                                17,
                                Ty::Object,
                                Expr::Fap(0, vec![Arg::Var(0), Arg::Var(14), Arg::Var(16)]),
                            ),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(17))),
                    },
                },
            ],
            body: Block {
                instrs: vec![Instr::VDecl(
                    3,
                    Ty::U8,
                    Expr::Fap(1, vec![Arg::Var(2), Arg::Var(0)]),
                )],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(4, Ty::U32, Expr::SProj(0, 0, 1)),
                                    Instr::VDecl(5, Ty::U32, Expr::SProj(0, 4, 1)),
                                    Instr::VDecl(6, Ty::U32, Expr::SProj(0, 8, 1)),
                                    Instr::VDecl(7, Ty::U32, Expr::SProj(0, 12, 1)),
                                    Instr::VDecl(8, Ty::U8, Expr::IsShared(1)),
                                ],
                                term: Box::new(Term::Case(
                                    mk_name("Bool").to_owned(),
                                    8,
                                    Ty::U8,
                                    vec![
                                        (
                                            Some(0),
                                            None,
                                            Block {
                                                instrs: vec![],
                                                term: Box::new(Term::Jmp(
                                                    0,
                                                    vec![Arg::Var(1), Arg::Var(8)],
                                                )),
                                            },
                                        ),
                                        (
                                            Some(1),
                                            None,
                                            Block {
                                                instrs: vec![
                                                    Instr::Dec(1, 1, true),
                                                    Instr::VDecl(
                                                        9,
                                                        Ty::Object,
                                                        Expr::Ctor(ci(0, 0, 0, 0), vec![]),
                                                    ),
                                                ],
                                                term: Box::new(Term::Jmp(
                                                    0,
                                                    vec![Arg::Var(9), Arg::Var(8)],
                                                )),
                                            },
                                        ),
                                    ],
                                )),
                            },
                        ),
                    ],
                )),
            },
        };

        // caller(n: Obj, a0..a3: U32) -> U32
        let caller_head = mk_head(
            "caller",
            vec![
                param(0, false, Ty::Object),
                param(1, false, Ty::U32),
                param(2, false, Ty::U32),
                param(3, false, Ty::U32),
                param(4, false, Ty::U32),
            ],
            Ty::U32,
        );
        let caller_code = Code {
            params: vec![0, 1, 2, 3, 4],
            nvars: 12,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(5, Ty::Object, Expr::Ctor(ci(0, 0, 0, 16), vec![])),
                    Instr::SSet(5, 0, 0, 1, Ty::U32),
                    Instr::SSet(5, 0, 4, 2, Ty::U32),
                    Instr::SSet(5, 0, 8, 3, Ty::U32),
                    Instr::SSet(5, 0, 12, 4, Ty::U32),
                    Instr::VDecl(6, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        7,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(5), Arg::Var(6)]),
                    ),
                    Instr::Dec(0, 1, true),
                    Instr::VDecl(8, Ty::U32, Expr::SProj(0, 0, 7)),
                    Instr::Dec(7, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(8))),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_head, caller_code, callees[4].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "UInt32.add" => Some((vec![Ty::U32, Ty::U32], Ty::U32)),
                "caller" => Some((
                    vec![Ty::Object, Ty::U32, Ty::U32, Ty::U32, Ty::U32],
                    Ty::U32,
                )),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "loop" => Some(0b001),
                "Nat.decLt" => Some(0b11),
                "Nat.add" => Some(0b11),
                "UInt32.add" => Some(0),
                "caller" => Some(0),
                _ => None,
            }
        };

        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert_eq!(plan.workers.len(), 1, "Ext4 ExpandResetReuse loop should flatten");
        assert!(plan.rewritten_callers.contains_key(&1));
        assert_eq!(plan.workers[0].ret_tys, vec![Ty::U32; 4]);
    }

    #[test]
    fn rejects_recursive_list_cons_loop_without_overflow() {
        // Recursive state update `xs := cons(i, xs)` creates a SelfPath prefix equivalence
        // `([1], [])`. Shape inference must collapse it to Leaf and not recurse infinitely.
        let callees = vec![
            ExeName::from_strs(&["cons_loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
        ];
        let loop_head = mk_head(
            "cons_loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 10,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(
                    3,
                    Ty::U8,
                    Expr::Fap(1, vec![Arg::Var(2), Arg::Var(0)]),
                )],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::Inc(2, 1, true),
                                    Instr::VDecl(
                                        4,
                                        Ty::Object,
                                        Expr::Ctor(ci(1, 2, 0, 0), vec![Arg::Var(2), Arg::Var(1)]),
                                    ),
                                    Instr::VDecl(
                                        5,
                                        Ty::Object,
                                        Expr::Lit(lean_rt::ir::Lit::number(1)),
                                    ),
                                    Instr::VDecl(
                                        6,
                                        Ty::Object,
                                        Expr::Fap(2, vec![Arg::Var(2), Arg::Var(5)]),
                                    ),
                                    Instr::Dec(5, 1, true),
                                    Instr::Dec(2, 1, true),
                                    Instr::VDecl(
                                        7,
                                        Ty::Object,
                                        Expr::Fap(
                                            0,
                                            vec![Arg::Var(0), Arg::Var(4), Arg::Var(6)],
                                        ),
                                    ),
                                ],
                                term: Box::new(Term::Ret(Arg::Var(7))),
                            },
                        ),
                    ],
                )),
            },
        };
        let fdecls = vec![(loop_head, loop_code, callees[0].clone())];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "cons_loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "cons_loop" => Some(0b001),
                "Nat.decLt" => Some(0b11),
                "Nat.add" => Some(0b11),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert!(plan.workers.is_empty());
    }

    #[test]
    fn flattens_field_swap_and_early_break_reuse_exit() {
        // Loop state `b = Pair(Box(U64), Box(U64))` where:
        // - `continue` swaps `(a, b) -> (a + 1, a)` (`b' = a`, SelfPath equivalence),
        // - `break` returns a no-op reuse split (`Ctor(0, [fst, snd])`) directly!
        let callees = vec![
            ExeName::from_strs(&["swap_loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "decEq"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["UInt64", "add"]),
            ExeName::from_strs(&["caller"]),
        ];
        let loop_head = mk_head(
            "swap_loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 30,
            jps: vec![
                // jp0 = resetjp(tok=7, is_sh=8)
                JoinPoint {
                    params: vec![param(7, false, Ty::Object), param(8, false, Ty::U8)],
                    body: Block {
                        instrs: vec![Instr::VDecl(
                            9,
                            Ty::U8,
                            Expr::Fap(2, vec![Arg::Var(2), Arg::Var(0)]),
                        )],
                        term: Box::new(Term::Case(
                            mk_name("Bool").to_owned(),
                            9,
                            Ty::U8,
                            vec![
                                (
                                    Some(0),
                                    None,
                                    Block {
                                        // continue: a' = box(unbox(fst) + 1), b' = fst (no unbox of snd!)
                                        instrs: vec![
                                            Instr::Dec(5, 1, true),
                                            Instr::VDecl(10, Ty::U64, Expr::Unbox(4)),
                                            Instr::VDecl(
                                                11,
                                                Ty::U64,
                                                Expr::Lit(lean_rt::ir::Lit::number(1)),
                                            ),
                                            Instr::VDecl(
                                                12,
                                                Ty::U64,
                                                Expr::Fap(4, vec![Arg::Var(10), Arg::Var(11)]),
                                            ),
                                            Instr::VDecl(
                                                13,
                                                Ty::Object,
                                                Expr::Box(Ty::U64, 12),
                                            ),
                                        ],
                                        term: Box::new(Term::Case(
                                            mk_name("Bool").to_owned(),
                                            8,
                                            Ty::U8,
                                            vec![
                                                (
                                                    Some(0),
                                                    None,
                                                    Block {
                                                        instrs: vec![
                                                            Instr::Set(7, 0, Arg::Var(13)),
                                                            Instr::Set(7, 1, Arg::Var(4)),
                                                        ],
                                                        term: Box::new(Term::Jmp(
                                                            1,
                                                            vec![Arg::Var(7)],
                                                        )),
                                                    },
                                                ),
                                                (
                                                    Some(1),
                                                    None,
                                                    Block {
                                                        instrs: vec![Instr::VDecl(
                                                            14,
                                                            Ty::Object,
                                                            Expr::Ctor(
                                                                ci(0, 2, 0, 0),
                                                                vec![Arg::Var(13), Arg::Var(4)],
                                                            ),
                                                        )],
                                                        term: Box::new(Term::Jmp(
                                                            1,
                                                            vec![Arg::Var(14)],
                                                        )),
                                                    },
                                                ),
                                            ],
                                        )),
                                    },
                                ),
                                (
                                    Some(1),
                                    None,
                                    Block {
                                        // early break: no-op reuse split returning (fst, snd)
                                        instrs: vec![Instr::Dec(2, 1, true)],
                                        term: Box::new(Term::Case(
                                            mk_name("Bool").to_owned(),
                                            8,
                                            Ty::U8,
                                            vec![
                                                (
                                                    Some(0),
                                                    None,
                                                    Block {
                                                        instrs: vec![],
                                                        term: Box::new(Term::Jmp(
                                                            2,
                                                            vec![Arg::Var(7)],
                                                        )),
                                                    },
                                                ),
                                                (
                                                    Some(1),
                                                    None,
                                                    Block {
                                                        instrs: vec![Instr::VDecl(
                                                            15,
                                                            Ty::Object,
                                                            Expr::Ctor(
                                                                ci(0, 2, 0, 0),
                                                                vec![Arg::Var(4), Arg::Var(5)],
                                                            ),
                                                        )],
                                                        term: Box::new(Term::Jmp(
                                                            2,
                                                            vec![Arg::Var(15)],
                                                        )),
                                                    },
                                                ),
                                            ],
                                        )),
                                    },
                                ),
                            ],
                        )),
                    },
                },
                // jp1 = reusejp_continue(next_b=16)
                JoinPoint {
                    params: vec![param(16, false, Ty::Object)],
                    body: Block {
                        instrs: vec![
                            Instr::VDecl(17, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(1))),
                            Instr::VDecl(
                                18,
                                Ty::Object,
                                Expr::Fap(3, vec![Arg::Var(2), Arg::Var(17)]),
                            ),
                            Instr::Dec(17, 1, true),
                            Instr::Dec(2, 1, true),
                            Instr::VDecl(
                                19,
                                Ty::Object,
                                Expr::Fap(0, vec![Arg::Var(0), Arg::Var(16), Arg::Var(18)]),
                            ),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(19))),
                    },
                },
                // jp2 = reusejp_break(ret_b=20)
                JoinPoint {
                    params: vec![param(20, false, Ty::Object)],
                    body: Block {
                        instrs: vec![],
                        term: Box::new(Term::Ret(Arg::Var(20))),
                    },
                },
            ],
            body: Block {
                instrs: vec![Instr::VDecl(
                    3,
                    Ty::U8,
                    Expr::Fap(1, vec![Arg::Var(2), Arg::Var(0)]),
                )],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 1)),
                                    Instr::VDecl(5, Ty::Object, Expr::Proj(1, 1)),
                                    Instr::VDecl(6, Ty::U8, Expr::IsShared(1)),
                                ],
                                term: Box::new(Term::Case(
                                    mk_name("Bool").to_owned(),
                                    6,
                                    Ty::U8,
                                    vec![
                                        (
                                            Some(0),
                                            None,
                                            Block {
                                                instrs: vec![],
                                                term: Box::new(Term::Jmp(
                                                    0,
                                                    vec![Arg::Var(1), Arg::Var(6)],
                                                )),
                                            },
                                        ),
                                        (
                                            Some(1),
                                            None,
                                            Block {
                                                instrs: vec![
                                                    Instr::Inc(5, 1, true),
                                                    Instr::Inc(4, 1, true),
                                                    Instr::Dec(1, 1, true),
                                                ],
                                                term: Box::new(Term::Jmp(
                                                    0,
                                                    vec![Arg::Erased, Arg::Var(6)],
                                                )),
                                            },
                                        ),
                                    ],
                                )),
                            },
                        ),
                    ],
                )),
            },
        };
        let caller_head = mk_head(
            "caller",
            vec![
                param(0, false, Ty::Object),
                param(1, false, Ty::U64),
                param(2, false, Ty::U64),
            ],
            Ty::U64,
        );
        let caller_code = Code {
            params: vec![0, 1, 2],
            nvars: 12,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Box(Ty::U64, 1)),
                    Instr::VDecl(4, Ty::Object, Expr::Box(Ty::U64, 2)),
                    Instr::VDecl(
                        5,
                        Ty::Object,
                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(3), Arg::Var(4)]),
                    ),
                    Instr::VDecl(6, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        7,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(5), Arg::Var(6)]),
                    ),
                    Instr::Dec(0, 1, true),
                    Instr::VDecl(8, Ty::Object, Expr::Proj(0, 7)),
                    Instr::VDecl(9, Ty::U64, Expr::Unbox(8)),
                    Instr::Dec(7, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(9))),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_head, caller_code, callees[5].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "swap_loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" | "Nat.decEq" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "UInt64.add" => Some((vec![Ty::U64, Ty::U64], Ty::U64)),
                "caller" => Some((vec![Ty::Object, Ty::U64, Ty::U64], Ty::U64)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "swap_loop" => Some(0b001),
                "Nat.decLt" | "Nat.decEq" | "Nat.add" => Some(0b11),
                "UInt64.add" | "caller" => Some(0),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert_eq!(plan.workers.len(), 1);
        assert_eq!(plan.workers[0].ret_tys, vec![Ty::U64, Ty::U64]);
        assert!(plan.rewritten_callers.contains_key(&1));
    }

    #[test]
    fn cancel_local_inc_dec_respects_two_phase_barrier_after_dec() {
        // Phase 1: Inc(v) -> Dec(other) -> Proj(0, other) -> Dec(v)
        // Must NOT cancel Inc(v)/Dec(v) because a read occurs after Dec(other), which could alias v.
        let mut code1 = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::Inc(1, 1, true),
                    Instr::Dec(2, 1, true),
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Dec(1, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };
        cancel_local_inc_dec(&mut code1);
        assert_eq!(
            code1.body.instrs.len(),
            4,
            "must not cancel across read-after-Dec"
        );

        // Phase 1 then Phase 2 only: Inc(v) -> Proj(0, other) -> Dec(other) -> Dec(v)
        // Safe to cancel because no reads or Incs occur after Dec(other).
        let mut code2 = Code {
            params: vec![1, 2],
            nvars: 4,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::Inc(1, 1, true),
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 2)),
                    Instr::Dec(2, 1, true),
                    Instr::Dec(1, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(3))),
            },
        };
        cancel_local_inc_dec(&mut code2);
        assert_eq!(
            code2.body.instrs.len(),
            2,
            "should cancel when all reads precede Decs"
        );
    }

    #[test]
    fn rejects_caller_when_folded_reuse_arm_exceeds_zero_iter_budget() {
        // Caller passes an external state `s0` (0 allocs saved before call!), calls flattened
        // loop `L`, then runs ExpandResetReuse on `res` and returns a reconstructed `Ctor(0, 2, 0)`
        // (costing 1 alloc for Ctor + 2 allocs for Box(U64) = 3 allocs > 0 saved!).
        // Must refuse to rewrite the caller so 0-iteration heartbeats never exceed stock.
        let callees = vec![
            ExeName::from_strs(&["loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["UInt64", "add"]),
            ExeName::from_strs(&["caller_ok"]),
            ExeName::from_strs(&["caller_over_budget"]),
        ];
        let loop_head = mk_head(
            "loop",
            vec![
                param(0, true, Ty::Object),
                param(1, false, Ty::Object),
                param(2, false, Ty::Object),
            ],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1, 2],
            nvars: 20,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(
                    3,
                    Ty::U8,
                    Expr::Fap(1, vec![Arg::Var(2), Arg::Var(0)]),
                )],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    3,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![Instr::Dec(2, 1, true)],
                                term: Box::new(Term::Ret(Arg::Var(1))),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 1)),
                                    Instr::VDecl(5, Ty::U64, Expr::Unbox(4)),
                                    Instr::VDecl(6, Ty::Object, Expr::Proj(1, 1)),
                                    Instr::VDecl(7, Ty::U64, Expr::Unbox(6)),
                                    Instr::Dec(1, 1, true),
                                    Instr::VDecl(
                                        8,
                                        Ty::U64,
                                        Expr::Fap(3, vec![Arg::Var(5), Arg::Var(7)]),
                                    ),
                                    Instr::VDecl(9, Ty::Object, Expr::Box(Ty::U64, 8)),
                                    Instr::VDecl(10, Ty::Object, Expr::Box(Ty::U64, 7)),
                                    Instr::VDecl(
                                        11,
                                        Ty::Object,
                                        Expr::Ctor(
                                            ci(0, 2, 0, 0),
                                            vec![Arg::Var(9), Arg::Var(10)],
                                        ),
                                    ),
                                    Instr::VDecl(
                                        12,
                                        Ty::Object,
                                        Expr::Lit(lean_rt::ir::Lit::number(1)),
                                    ),
                                    Instr::VDecl(
                                        13,
                                        Ty::Object,
                                        Expr::Fap(2, vec![Arg::Var(2), Arg::Var(12)]),
                                    ),
                                    Instr::Dec(12, 1, true),
                                    Instr::Dec(2, 1, true),
                                    Instr::VDecl(
                                        14,
                                        Ty::Object,
                                        Expr::Fap(
                                            0,
                                            vec![Arg::Var(0), Arg::Var(11), Arg::Var(13)],
                                        ),
                                    ),
                                ],
                                term: Box::new(Term::Ret(Arg::Var(14))),
                            },
                        ),
                    ],
                )),
            },
        };
        // caller_ok: constructs s0 locally (saved=3) and returns U64 (added=0 <= 3) -> rewrites!
        let caller_ok_head = mk_head(
            "caller_ok",
            vec![
                param(0, false, Ty::Object),
                param(1, false, Ty::U64),
                param(2, false, Ty::U64),
            ],
            Ty::U64,
        );
        let caller_ok_code = Code {
            params: vec![0, 1, 2],
            nvars: 12,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Box(Ty::U64, 1)),
                    Instr::VDecl(4, Ty::Object, Expr::Box(Ty::U64, 2)),
                    Instr::VDecl(
                        5,
                        Ty::Object,
                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(3), Arg::Var(4)]),
                    ),
                    Instr::VDecl(6, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        7,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(5), Arg::Var(6)]),
                    ),
                    Instr::Dec(0, 1, true),
                    Instr::VDecl(8, Ty::Object, Expr::Proj(0, 7)),
                    Instr::VDecl(9, Ty::U64, Expr::Unbox(8)),
                    Instr::Dec(7, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(9))),
            },
        };
        // caller_over_budget: takes pre-built s0 (saved=0) and returns reconstructed Pair via
        // ExpandResetReuse (added=3 > 0) -> must NOT rewrite!
        let caller_bad_head = mk_head(
            "caller_over_budget",
            vec![param(0, false, Ty::Object), param(1, false, Ty::Object)],
            Ty::Object,
        );
        let caller_bad_code = Code {
            params: vec![0, 1],
            nvars: 16,
            jps: vec![
                JoinPoint {
                    params: vec![param(7, false, Ty::Object), param(8, false, Ty::U8)],
                    body: Block {
                        instrs: vec![],
                        term: Box::new(Term::Case(
                            mk_name("Bool").to_owned(),
                            8,
                            Ty::U8,
                            vec![
                                (
                                    Some(0),
                                    None,
                                    Block {
                                        instrs: vec![],
                                        term: Box::new(Term::Ret(Arg::Var(7))),
                                    },
                                ),
                                (
                                    Some(1),
                                    None,
                                    Block {
                                        instrs: vec![Instr::VDecl(
                                            9,
                                            Ty::Object,
                                            Expr::Ctor(
                                                ci(0, 2, 0, 0),
                                                vec![Arg::Var(4), Arg::Var(5)],
                                            ),
                                        )],
                                        term: Box::new(Term::Ret(Arg::Var(9))),
                                    },
                                ),
                            ],
                        )),
                    },
                },
            ],
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        3,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(1), Arg::Var(2)]),
                    ),
                    Instr::Dec(0, 1, true),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(0, 3)),
                    Instr::VDecl(5, Ty::Object, Expr::Proj(1, 3)),
                    Instr::VDecl(6, Ty::U8, Expr::IsShared(3)),
                ],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    6,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![],
                                term: Box::new(Term::Jmp(0, vec![Arg::Var(3), Arg::Var(6)])),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::Inc(5, 1, true),
                                    Instr::Inc(4, 1, true),
                                    Instr::Dec(3, 1, true),
                                ],
                                term: Box::new(Term::Jmp(0, vec![Arg::Erased, Arg::Var(6)])),
                            },
                        ),
                    ],
                )),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_ok_head, caller_ok_code, callees[4].clone()),
            (caller_bad_head, caller_bad_code, callees[5].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "loop" => Some((vec![Ty::Object, Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" | "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "UInt64.add" => Some((vec![Ty::U64, Ty::U64], Ty::U64)),
                "caller_ok" => Some((vec![Ty::Object, Ty::U64, Ty::U64], Ty::U64)),
                "caller_over_budget" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "loop" => Some(0b001),
                "Nat.decLt" | "Nat.add" => Some(0b11),
                "UInt64.add" | "caller_ok" | "caller_over_budget" => Some(0),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert_eq!(plan.workers.len(), 1);
        assert!(plan.rewritten_callers.contains_key(&1), "caller_ok should rewrite");
        assert!(
            !plan.rewritten_callers.contains_key(&2),
            "caller_over_budget must be rejected by 0-iter allocation bound"
        );
    }

    #[test]
    fn flattens_while_loop_with_reuse_only_exit() {
        // Lean `while` (`repeatM_erased`) resets the loop state BEFORE checking the condition,
        // so the ONLY exit returns a `reuse_jp` reconstruction (never the raw state parameter).
        let callees = vec![
            ExeName::from_strs(&["while_loop"]),
            ExeName::from_strs(&["Nat", "decLt"]),
            ExeName::from_strs(&["Nat", "add"]),
            ExeName::from_strs(&["UInt64", "add"]),
            ExeName::from_strs(&["caller"]),
        ];
        let loop_head = mk_head(
            "while_loop",
            vec![param(0, true, Ty::Object), param(1, false, Ty::Object)],
            Ty::Object,
        );
        let loop_code = Code {
            params: vec![0, 1],
            nvars: 24,
            jps: vec![
                // jp0 = resetjp(tok=6, is_sh=7)
                JoinPoint {
                    params: vec![param(6, false, Ty::Object), param(7, false, Ty::U8)],
                    body: Block {
                        instrs: vec![Instr::VDecl(
                            8,
                            Ty::U8,
                            Expr::Fap(1, vec![Arg::Var(4), Arg::Var(0)]),
                        )],
                        term: Box::new(Term::Case(
                            mk_name("Bool").to_owned(),
                            8,
                            Ty::U8,
                            vec![
                                (
                                    Some(0),
                                    None,
                                    Block {
                                        // exit: no-op reuse split returning (v, i)
                                        instrs: vec![],
                                        term: Box::new(Term::Case(
                                            mk_name("Bool").to_owned(),
                                            7,
                                            Ty::U8,
                                            vec![
                                                (
                                                    Some(0),
                                                    None,
                                                    Block {
                                                        instrs: vec![],
                                                        term: Box::new(Term::Jmp(
                                                            1,
                                                            vec![Arg::Var(6)],
                                                        )),
                                                    },
                                                ),
                                                (
                                                    Some(1),
                                                    None,
                                                    Block {
                                                        instrs: vec![Instr::VDecl(
                                                            9,
                                                            Ty::Object,
                                                            Expr::Ctor(
                                                                ci(0, 2, 0, 0),
                                                                vec![Arg::Var(3), Arg::Var(4)],
                                                            ),
                                                        )],
                                                        term: Box::new(Term::Jmp(
                                                            1,
                                                            vec![Arg::Var(9)],
                                                        )),
                                                    },
                                                ),
                                            ],
                                        )),
                                    },
                                ),
                                (
                                    Some(1),
                                    None,
                                    Block {
                                        // continue: v' = box(unbox(v) + 1), i' = i + 1
                                        instrs: vec![
                                            Instr::VDecl(10, Ty::U64, Expr::Unbox(3)),
                                            Instr::Dec(3, 1, true),
                                            Instr::VDecl(
                                                11,
                                                Ty::U64,
                                                Expr::Lit(lean_rt::ir::Lit::number(1)),
                                            ),
                                            Instr::VDecl(
                                                12,
                                                Ty::U64,
                                                Expr::Fap(3, vec![Arg::Var(10), Arg::Var(11)]),
                                            ),
                                            Instr::VDecl(
                                                13,
                                                Ty::Object,
                                                Expr::Box(Ty::U64, 12),
                                            ),
                                            Instr::VDecl(
                                                14,
                                                Ty::Object,
                                                Expr::Lit(lean_rt::ir::Lit::number(1)),
                                            ),
                                            Instr::VDecl(
                                                15,
                                                Ty::Object,
                                                Expr::Fap(2, vec![Arg::Var(4), Arg::Var(14)]),
                                            ),
                                            Instr::Dec(14, 1, true),
                                            Instr::Dec(4, 1, true),
                                        ],
                                        term: Box::new(Term::Case(
                                            mk_name("Bool").to_owned(),
                                            7,
                                            Ty::U8,
                                            vec![
                                                (
                                                    Some(0),
                                                    None,
                                                    Block {
                                                        instrs: vec![
                                                            Instr::Set(6, 0, Arg::Var(13)),
                                                            Instr::Set(6, 1, Arg::Var(15)),
                                                        ],
                                                        term: Box::new(Term::Jmp(
                                                            2,
                                                            vec![Arg::Var(6)],
                                                        )),
                                                    },
                                                ),
                                                (
                                                    Some(1),
                                                    None,
                                                    Block {
                                                        instrs: vec![Instr::VDecl(
                                                            16,
                                                            Ty::Object,
                                                            Expr::Ctor(
                                                                ci(0, 2, 0, 0),
                                                                vec![Arg::Var(13), Arg::Var(15)],
                                                            ),
                                                        )],
                                                        term: Box::new(Term::Jmp(
                                                            2,
                                                            vec![Arg::Var(16)],
                                                        )),
                                                    },
                                                ),
                                            ],
                                        )),
                                    },
                                ),
                            ],
                        )),
                    },
                },
                // jp1 = reusejp_exit(ret_s=17)
                JoinPoint {
                    params: vec![param(17, false, Ty::Object)],
                    body: Block {
                        instrs: vec![],
                        term: Box::new(Term::Ret(Arg::Var(17))),
                    },
                },
                // jp2 = reusejp_continue(next_s=18)
                JoinPoint {
                    params: vec![param(18, false, Ty::Object)],
                    body: Block {
                        instrs: vec![Instr::VDecl(
                            19,
                            Ty::Object,
                            Expr::Fap(0, vec![Arg::Var(0), Arg::Var(18)]),
                        )],
                        term: Box::new(Term::Ret(Arg::Var(19))),
                    },
                },
            ],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Proj(0, 1)),
                    Instr::VDecl(4, Ty::Object, Expr::Proj(1, 1)),
                    Instr::VDecl(5, Ty::U8, Expr::IsShared(1)),
                ],
                term: Box::new(Term::Case(
                    mk_name("Bool").to_owned(),
                    5,
                    Ty::U8,
                    vec![
                        (
                            Some(0),
                            None,
                            Block {
                                instrs: vec![],
                                term: Box::new(Term::Jmp(0, vec![Arg::Var(1), Arg::Var(5)])),
                            },
                        ),
                        (
                            Some(1),
                            None,
                            Block {
                                instrs: vec![
                                    Instr::Inc(4, 1, true),
                                    Instr::Inc(3, 1, true),
                                    Instr::Dec(1, 1, true),
                                ],
                                term: Box::new(Term::Jmp(0, vec![Arg::Erased, Arg::Var(5)])),
                            },
                        ),
                    ],
                )),
            },
        };
        let caller_head = mk_head(
            "caller",
            vec![param(0, false, Ty::Object), param(1, false, Ty::U64)],
            Ty::U64,
        );
        let caller_code = Code {
            params: vec![0, 1],
            nvars: 12,
            jps: vec![],
            body: Block {
                instrs: vec![
                    Instr::VDecl(2, Ty::Object, Expr::Box(Ty::U64, 1)),
                    Instr::VDecl(3, Ty::Object, Expr::Lit(lean_rt::ir::Lit::number(0))),
                    Instr::VDecl(
                        4,
                        Ty::Object,
                        Expr::Ctor(ci(0, 2, 0, 0), vec![Arg::Var(2), Arg::Var(3)]),
                    ),
                    Instr::VDecl(
                        5,
                        Ty::Object,
                        Expr::Fap(0, vec![Arg::Var(0), Arg::Var(4)]),
                    ),
                    Instr::Dec(0, 1, true),
                    Instr::VDecl(6, Ty::Object, Expr::Proj(0, 5)),
                    Instr::VDecl(7, Ty::U64, Expr::Unbox(6)),
                    Instr::Dec(5, 1, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(7))),
            },
        };
        let fdecls = vec![
            (loop_head, loop_code, callees[0].clone()),
            (caller_head, caller_code, callees[4].clone()),
        ];
        let lookup_sig = |n: &ExeName| -> Option<(Vec<Ty>, Ty)> {
            match n.to_string().as_str() {
                "while_loop" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "Nat.decLt" => Some((vec![Ty::Object, Ty::Object], Ty::U8)),
                "Nat.add" => Some((vec![Ty::Object, Ty::Object], Ty::Object)),
                "UInt64.add" => Some((vec![Ty::U64, Ty::U64], Ty::U64)),
                "caller" => Some((vec![Ty::Object, Ty::U64], Ty::U64)),
                _ => None,
            }
        };
        let lookup_ob = |n: &ExeName| -> Option<u64> {
            match n.to_string().as_str() {
                "while_loop" => Some(0b01),
                "Nat.decLt" | "Nat.add" => Some(0b11),
                "UInt64.add" | "caller" => Some(0),
                _ => None,
            }
        };
        let plan = optimize_module(&fdecls, &callees, &lookup_sig, &lookup_ob);
        assert_eq!(plan.workers.len(), 1);
        assert_eq!(plan.workers[0].ret_tys, vec![Ty::U64, Ty::Object]);
        assert!(plan.rewritten_callers.contains_key(&1));
    }
}
