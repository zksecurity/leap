//! Native `@[grind]` attribute support on the meta boundary: reading `symbolPrioExt`, loading
//! cached `Grind.getSimprocs` into a native `SimpCtx`, checking imported `privateConstKindsExt`,
//! and materializing `Record::GrindEmatch` back into `Grind.Entry.ematch` `RecordEntry`s without
//! touching `LeapMeta.lean`.
#![forbid(unsafe_code)]
use super::super::lend::Lend as _;
use super::super::{Meta, MetaHost, env, handles, options, phm, simp, syntax};
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::simp::SimpCtx;
use crate::expr::{BI, E, Expr, KVal};
use crate::level::{Level, LevelStore};
use crate::name::Name;
use crate::record::Scope;
use lean_rt::calls;
use lean_rt::interp::{R, Rt, Trap, trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, Str};
use lean_rt::views::{self as lean, Name as LName, ScopedEnvExtension, ScopedStateStack};
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::rc::Rc;

type H<C> = MetaHost<C>;

const SYMBOL_PRIO_EXT_FN: &str =
    "_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt";

/// Cached snapshot of `Lean.Meta.Grind.symbolPrioExt`'s active `PHashMap Name Nat`, keyed by the
/// immutable root object address.
pub(in crate::elab::lean_meta) struct SymbolPrioCache {
    root: Obj,
    map: Rc<FxHashMap<Name, u32>>,
}

/// Cached `SimpCtx` simproc tables for `Grind.getSimprocs` (`seval` + grind's 32 builtin
/// simprocs), keyed by the immutable `seval` `Simprocs` pointer + `simprocDeclExt` pointer +
/// `builtinSimprocDeclsRef` pointer.
pub(in crate::elab::lean_meta) struct GrindAttrSimprocsCache {
    seval_root: Obj,
    decl_root: Obj,
    builtin_root: Obj,
    simprocs: bool,
    erased_simprocs: Vec<Name>,
    listed_simprocs: Vec<Name>,
    native_phases: Vec<(Name, bool)>,
    lean_simproc_tables: Vec<crate::elab::simp::SimprocTable>,
}

const GRIND_LISTED_SIMPROCS: &[(&str, bool)] = &[
    ("Lean.Meta.Grind.reduceCtorEqCheap", true),
    ("Lean.Meta.Grind.reduceSimpMatchDiscrsOnly", false),
    ("Lean.Meta.Grind.reducePreMatchCond", false),
    ("Lean.Meta.Grind.Arith.expandPow01", true),
    ("Lean.Meta.Grind.Arith.expandDiv", true),
    ("Lean.Meta.Grind.Arith.normNatAddInst", false),
    ("Lean.Meta.Grind.Arith.normNatMulInst", false),
    ("Lean.Meta.Grind.Arith.normNatSubInst", false),
    ("Lean.Meta.Grind.Arith.normNatDivInst", false),
    ("Lean.Meta.Grind.Arith.normNatModInst", false),
    ("Lean.Meta.Grind.Arith.normNatPowInst", false),
    ("Lean.Meta.Grind.Arith.normNatOfNatInst", false),
    ("Lean.Meta.Grind.Arith.normIntNegInst", false),
    ("Lean.Meta.Grind.Arith.normIntAddInst", false),
    ("Lean.Meta.Grind.Arith.normIntMulInst", false),
    ("Lean.Meta.Grind.Arith.normIntSubInst", false),
    ("Lean.Meta.Grind.Arith.normIntDivInst", false),
    ("Lean.Meta.Grind.Arith.normIntModInst", false),
    ("Lean.Meta.Grind.Arith.normIntPowInst", false),
    ("Lean.Meta.Grind.Arith.normNatCastInst", false),
    ("Lean.Meta.Grind.Arith.normIntOfNatInst", false),
    ("Lean.Meta.Grind.Arith.normNatCastNum", false),
    ("Lean.Meta.Grind.Arith.normIntCastNum", false),
    ("Lean.Meta.Grind.Arith.normPowRatInt", false),
    ("Lean.Meta.Grind.Arith.normFieldInv", false),
    ("Lean.Meta.Grind.simpForall", true),
    ("Lean.Meta.Grind.simpExists", true),
    ("Lean.Meta.Grind.simpEq", true),
    ("Lean.Meta.Grind.simpOr", true),
    ("Lean.Meta.Grind.simpDIte", true),
    ("Lean.Meta.Grind.pushNot", false),
    ("Lean.Meta.Grind.unfoldReducibleSimproc", false),
];

impl<C: Core> Elab<C> {
    /// Active `SymbolPriorities` from `Lean.Meta.Grind.symbolPrioExt` (imported + active scopes).
    pub(in crate::elab) fn lean_meta_grind_symbol_prios(&mut self) -> crate::meta::R<Rc<FxHashMap<Name, u32>>> {
        let saved_epoch = self.grind_meta_epoch;
        let Some(mut meta) = Meta::enter(self) else {
            return Ok(Rc::new(FxHashMap::default()));
        };
        let r = symbol_prios_in(&mut meta.rt);
        drop(meta);
        self.grind_meta_epoch = saved_epoch;
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: symbolPrioExt: {t}")))
    }

    /// Populate `ctx` with `Lean.Meta.Grind.getSimprocs` (`seval` minus `List.reduceReplicate` and
    /// `reduceCtorEq`, plus grind's 32 builtin simprocs), reusing the cached `SimprocsOf` tables.
    pub(in crate::elab) fn lean_meta_grind_simprocs(&mut self, ctx: &mut SimpCtx) -> crate::meta::R<()> {
        let saved_epoch = self.grind_meta_epoch;
        let Some(mut meta) = Meta::enter(self) else {
            return crate::meta::err("grind normalizer needs the meta layer");
        };
        let r = grind_simprocs_into(&mut meta.rt, ctx);
        drop(meta);
        self.grind_meta_epoch = saved_epoch;
        let reduce_rep = self.m.n("List.reduceReplicate");
        let reduce_ctor = self.m.n("reduceCtorEq");
        ctx.erased_simprocs.insert(reduce_rep);
        ctx.erased_simprocs.insert(reduce_ctor);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: grind simprocs: {t}")))
    }

    /// Fallback check of `Lean.getOriginalConstKind?` for an imported `Kind::Axiom` declaration
    /// (which may have originally been declared as a `theorem` in a `module` file).
    pub(in crate::elab) fn lean_meta_imported_axiom_is_theorem(&mut self, decl: Name) -> crate::meta::R<bool> {
        let Some(mut meta) = Meta::enter(self) else {
            return Ok(false);
        };
        let r = imported_axiom_is_theorem(&mut meta.rt, decl);
        drop(meta);
        r.map_err(|Trap(t)| crate::meta::Ex::error(format!("meta layer: originalConstKind: {t}")))
    }
}

fn symbol_prios_in<C: Core>(rt: &mut Rt<H<C>>) -> R<Rc<FxHashMap<Name, u32>>> {
    let Some(f) = rt.find_str(SYMBOL_PRIO_EXT_FN) else {
        return Ok(Rc::new(FxHashMap::default()));
    };
    let ext: Obj<ScopedEnvExtension<Any, Any, Any>> = rt.call_fn(rt.typed_fn(f), ())?;
    let module = rt.elab().module;
    let env_root = env::environment(rt, module)?;
    let stack = env::persistent_state_default_in(
        rt,
        ext.borrow().ext().erase(),
        env::Env::of(env_root.ref_handle())?,
    )?;
    let stack = stack.downcast::<ScopedStateStack<Any, Any, Any>>().map_err(Trap)?;
    let Some((top, _)) = stack.borrow().state_stack().uncons() else {
        return Ok(Rc::new(FxHashMap::default()));
    };
    // `SymbolPriorities` is a single-field structure wrapping `PHashMap Name Nat`, unboxed to the PHashMap.
    let map_ref = top.state();
    if let Some(cached) = &rt.host.grind_symbol_prios
        && cached.root.borrow().same(map_ref)
    {
        return Ok(cached.map.clone());
    }
    let mut entries: Vec<(Ref<'_, LName>, Ref<'_, Nat>)> = Vec::new();
    let map_typed = map_ref.downcast::<lean::PhmNode<LName, Nat>>().map_err(Trap)?;
    phm::phm_all(map_typed, &mut entries);
    let mut out = FxHashMap::with_capacity_and_hasher(entries.len(), Default::default());
    for (k, v) in entries {
        let name = syntax::native_name_ref(&mut rt.host, k);
        let prio = v.to_machine::<u32>().unwrap_or(u32::MAX);
        out.insert(name, prio);
    }
    let out = Rc::new(out);
    rt.host.grind_symbol_prios = Some(SymbolPrioCache {
        root: map_ref.to_owned(),
        map: out.clone(),
    });
    Ok(out)
}

fn grind_simprocs_into<C: Core>(rt: &mut Rt<H<C>>, ctx: &mut SimpCtx) -> R<()> {
    let module = rt.elab().module;
    let env_root = env::environment(rt, module)?;
    let map = calls::simproc_extension_map_ref(rt)?;
    let (sp_bases, _) = simp::bases(rt, map, env_root.ref_handle())?;
    let seval_state = sp_bases
        .iter()
        .find(|(n, _)| n.borrow().to_string() == "seval")
        .map(|(_, s)| s.clone().erase())
        .unwrap_or_else(|| Obj::scalar(0));
    let decl_ext = calls::simproc_decl_ext(rt)?;
    let decl_state = env::built_persistent_state_view(rt, decl_ext.borrow().erase(), env_root.ref_handle())?
        .unwrap_or_else(|| Obj::scalar(0));
    let builtin_ref = calls::builtin_simproc_decls_ref(rt)?;
    let builtin_state = builtin_ref.borrow().get_owned();

    if let Some(cached) = &rt.host.grind_attr_simprocs
        && cached.seval_root.borrow().same(seval_state.borrow())
        && cached.decl_root.borrow().same(decl_state.borrow())
        && cached.builtin_root.borrow().same(builtin_state.borrow())
    {
        debug_assert!(ctx.lean_simproc_tables.is_empty());
        ctx.simprocs |= cached.simprocs;
        ctx.erased_simprocs.extend(cached.erased_simprocs.iter().copied());
        ctx.listed_simprocs.extend(cached.listed_simprocs.iter().copied());
        ctx.native_phases.extend(cached.native_phases.iter().copied());
        ctx.lean_simproc_tables = cached.lean_simproc_tables.clone();
        return Ok(());
    }

    let opts = options::caller(rt)?;
    let seval_name = lean_rt::name::mk_str(lean_rt::name::anonymous().to_owned(), "seval");
    let listed: Vec<_> = GRIND_LISTED_SIMPROCS
        .iter()
        .map(|&(name, post)| {
            let mut n = lean_rt::name::anonymous().to_owned();
            for part in name.split('.') {
                n = lean_rt::name::mk_str(n, part);
            }
            Obj::pair(n, Obj::scalar(post as usize))
        })
        .collect();
    let out = calls::simprocs_array(
        rt,
        false,
        Obj::array_of([seval_name].into_iter()),
        Obj::array_of(listed.into_iter()),
        env_root.ref_handle().to_owned(),
        opts,
        Erased,
    )?;
    let ex = super::super::io_value(rt, out, "grind simprocs array")?;
    let simprocs = match ex.borrow().view() {
        lean::ExceptView::Error(e) => return trap(e.field0().as_str().to_string()),
        lean::ExceptView::Ok(v) => v.field0(),
    };
    let mut tmp = SimpCtx::default();
    for sp in simprocs.iter() {
        let s = simp::cached_simprocs_of(rt, sp, &sp_bases).map_err(Trap)?;
        simp::add_simprocs(&mut tmp, &s);
    }
    let cache = GrindAttrSimprocsCache {
        seval_root: seval_state,
        decl_root: decl_state,
        builtin_root: builtin_state,
        simprocs: tmp.simprocs,
        erased_simprocs: tmp.erased_simprocs.into_iter().collect(),
        listed_simprocs: tmp.listed_simprocs.into_iter().collect(),
        native_phases: tmp.native_phases.into_iter().collect(),
        lean_simproc_tables: tmp.lean_simproc_tables,
    };
    debug_assert!(ctx.lean_simproc_tables.is_empty());
    ctx.simprocs |= cache.simprocs;
    ctx.erased_simprocs.extend(cache.erased_simprocs.iter().copied());
    ctx.listed_simprocs.extend(cache.listed_simprocs.iter().copied());
    ctx.native_phases.extend(cache.native_phases.iter().copied());
    ctx.lean_simproc_tables = cache.lean_simproc_tables.clone();
    rt.host.grind_attr_simprocs = Some(cache);
    Ok(())
}

fn imported_axiom_is_theorem<C: Core>(rt: &mut Rt<H<C>>, decl: Name) -> R<bool> {
    let module = rt.elab().module;
    let env_root = env::environment(rt, module)?;
    let ln = syntax::lean_name_owned(&mut rt.host, decl);
    let out = calls::original_kind(rt, env_root.ref_handle().to_owned(), ln)?;
    // `ConstantKind.thm` is tag 1 (axiom=0, thm=1, opaque=2, defn=3, quot=4, induct=5, ctor=6, rec=7).
    Ok(out.borrow().get().is_some_and(|k| k.erase().is_scalar() && k.erase().unbox() == 1))
}

// --- Materializing `Record::GrindEmatch` directly into Lean `Array RecordEntry` ---

fn json_name(v: &Value) -> R<Obj<LName>> {
    let Some(parts) = v.as_array() else {
        return trap(format!("expected JSON name array, got {v}"));
    };
    let mut n = lean_rt::name::anonymous().to_owned();
    for p in parts {
        if let Some(s) = p.as_str() {
            n = lean_rt::name::mk_str(n, s);
        } else if let Some(k) = p.as_u64() {
            n = lean_rt::name::mk_num(n, k);
        } else {
            return trap(format!("invalid JSON name component {p}"));
        }
    }
    Ok(n)
}

fn json_native_name(names: &mut crate::name::Names, v: &Value) -> R<Name> {
    let Some(parts) = v.as_array() else {
        return trap(format!("expected JSON name array, got {v}"));
    };
    let mut n = Name::ANON;
    for p in parts {
        if let Some(s) = p.as_str() {
            n = names.str(n, s);
        } else if let Some(k) = p.as_u64() {
            n = names.num(n, k);
        } else {
            return trap(format!("invalid JSON name component {p}"));
        }
    }
    Ok(n)
}

fn json_native_level(st: &mut crate::env::Store, v: &Value) -> R<Level> {
    if v.as_str() == Some("zero") {
        return Ok(LevelStore::ZERO);
    }
    let Some(o) = v.as_object() else {
        return trap(format!("invalid grind level JSON {v}"));
    };
    if let Some(l) = o.get("succ") {
        let inner = json_native_level(st, l)?;
        return Ok(st.lv.succ(inner));
    }
    if let Some(arr) = o.get("max").and_then(Value::as_array) && arr.len() == 2 {
        let a = json_native_level(st, &arr[0])?;
        let b = json_native_level(st, &arr[1])?;
        return Ok(st.lv.max(a, b));
    }
    if let Some(arr) = o.get("imax").and_then(Value::as_array) && arr.len() == 2 {
        let a = json_native_level(st, &arr[0])?;
        let b = json_native_level(st, &arr[1])?;
        return Ok(st.lv.imax(a, b));
    }
    if let Some(p) = o.get("param") {
        let n = json_native_name(&mut st.names, p)?;
        return Ok(st.lv.param(n));
    }
    trap(format!("unsupported grind level JSON {v}"))
}

fn json_binder_info(s: &str) -> R<BI> {
    match s {
        "default" => Ok(BI::Default),
        "implicit" => Ok(BI::Implicit),
        "strictImplicit" => Ok(BI::StrictImplicit),
        "instImplicit" => Ok(BI::Inst),
        _ => trap(format!("invalid binder info {s}")),
    }
}

fn json_native_expr(st: &mut crate::env::Store, v: &Value) -> R<Expr> {
    let Some(o) = v.as_object() else {
        return trap(format!("invalid grind expr JSON {v}"));
    };
    if let Some(i) = o.get("bvar").and_then(Value::as_u64) {
        return Ok(st.bvar(i as u32));
    }
    if let Some(u) = o.get("sort") {
        let u = json_native_level(st, u)?;
        return Ok(st.sort(u));
    }
    if let Some(c) = o.get("const") {
        let name = json_native_name(&mut st.names, c)?;
        let us = o
            .get("us")
            .and_then(Value::as_array)
            .ok_or_else(|| Trap(format!("missing us in const JSON {v}")))?;
        let mut ls = Vec::with_capacity(us.len());
        for l in us {
            ls.push(json_native_level(st, l)?);
        }
        return Ok(st.cnst(name, &ls));
    }
    if let Some(arr) = o.get("app").and_then(Value::as_array) && arr.len() == 2 {
        let f = json_native_expr(st, &arr[0])?;
        let a = json_native_expr(st, &arr[1])?;
        return Ok(st.app(f, a));
    }
    if let Some(arr) = o.get("lam").and_then(Value::as_array) && arr.len() == 3 {
        let t = json_native_expr(st, &arr[0])?;
        let b = json_native_expr(st, &arr[1])?;
        let bi = json_binder_info(arr[2].as_str().unwrap_or(""))?;
        return Ok(st.lam(Name::ANON, bi, t, b));
    }
    if let Some(arr) = o.get("forallE").and_then(Value::as_array) && arr.len() == 3 {
        let t = json_native_expr(st, &arr[0])?;
        let b = json_native_expr(st, &arr[1])?;
        let bi = json_binder_info(arr[2].as_str().unwrap_or(""))?;
        return Ok(st.pi(Name::ANON, bi, t, b));
    }
    if let Some(arr) = o.get("letE").and_then(Value::as_array) && arr.len() == 3 {
        let t = json_native_expr(st, &arr[0])?;
        let val = json_native_expr(st, &arr[1])?;
        let b = json_native_expr(st, &arr[2])?;
        return Ok(st.mk(E::Let(Name::ANON, t, val, b, false)));
    }
    if let Some(k) = o.get("natVal").and_then(Value::as_str) {
        let n: num_bigint::BigUint = k.parse().map_err(|e| Trap(format!("invalid natVal {k}: {e}")))?;
        if let Some(u) = num_traits::ToPrimitive::to_u64(&n) {
            return Ok(st.nat_lit(u));
        }
        let idx = st.ex.bignats.intern(n);
        return Ok(st.mk(E::BigNat(idx)));
    }
    if let Some(s) = o.get("strVal").and_then(Value::as_str) {
        let idx = st.ex.strs.intern(s.into());
        return Ok(st.mk(E::Str(idx)));
    }
    if let Some(arr) = o.get("bytesVal").and_then(Value::as_array) {
        let mut bs = Vec::with_capacity(arr.len());
        for item in arr {
            let b = item.as_u64().and_then(|u| u8::try_from(u).ok())
                .ok_or_else(|| Trap(format!("invalid bytesVal byte {item}")))?;
            bs.push(b);
        }
        let idx = st.ex.byte_arrays.intern(bs.into_boxed_slice());
        return Ok(st.mk(E::ByteArray(idx)));
    }
    if let Some(inner) = o.get("mdata") {
        let body = json_native_expr(st, inner)?;
        let data = o
            .get("data")
            .and_then(Value::as_array)
            .ok_or_else(|| Trap(format!("missing mdata.data in {v}")))?;
        let mut entries = Vec::with_capacity(data.len());
        for pair in data {
            let Some(pair) = pair.as_array() else {
                return trap(format!("invalid mdata pair {pair}"));
            };
            if pair.len() != 2 {
                return trap(format!("invalid mdata pair len {}", pair.len()));
            }
            let k = json_native_name(&mut st.names, &pair[0])?;
            let Some(vo) = pair[1].as_object() else {
                return trap(format!("invalid mdata value {}", pair[1]));
            };
            let val = if let Some(s) = vo.get("string").and_then(Value::as_str) {
                KVal::Str(s.into())
            } else if let Some(b) = vo.get("bool").and_then(Value::as_bool) {
                KVal::Bool(b)
            } else if let Some(n) = vo.get("name") {
                KVal::Name(json_native_name(&mut st.names, n)?)
            } else if let Some(s) = vo.get("nat").and_then(Value::as_str) {
                KVal::Nat(s.parse().map_err(|e| Trap(format!("invalid mdata nat {s}: {e}")))?)
            } else if let Some(s) = vo.get("int").and_then(Value::as_str) {
                KVal::Int(s.parse().map_err(|e| Trap(format!("invalid mdata int {s}: {e}")))?)
            } else {
                return trap(format!("unsupported mdata value {}", pair[1]));
            };
            entries.push((k, val));
        }
        let kv = st.kv(&entries);
        return Ok(st.mdata(kv, body));
    }
    if let Some(arr) = o.get("proj").and_then(Value::as_array) && arr.len() == 3 {
        let s = json_native_name(&mut st.names, &arr[0])?;
        let i = arr[1].as_u64().ok_or_else(|| Trap(format!("invalid proj idx {}", arr[1])))? as u32;
        let e = json_native_expr(st, &arr[2])?;
        return Ok(st.proj(s, i, e));
    }
    trap(format!("unsupported grind expr JSON {v}"))
}

fn json_to_lean_expr<C: Core>(rt: &mut Rt<H<C>>, v: &Value) -> R<Obj<lean::Expr>> {
    let e = json_native_expr(rt.elab().m.st(), v)?;
    let handle = handles::term(&mut rt.host, e);
    handles::native_expr(rt, handle.borrow())
}

fn json_to_head_index(v: &Value) -> R<Obj> {
    if let Some(s) = v.as_str() {
        return match s {
            "sort" => Ok(Obj::scalar(5)),
            "lam" => Ok(Obj::scalar(6)),
            "forallE" => Ok(Obj::scalar(7)),
            _ => trap(format!("unsupported grind HeadIndex string {s}")),
        };
    }
    let Some(o) = v.as_object() else {
        return trap(format!("invalid grind HeadIndex JSON {v}"));
    };
    if let Some(c) = o.get("const") {
        return Ok(Obj::ctor(2, [json_name(c)?.erase()], 0));
    }
    if let Some(arr) = o.get("proj").and_then(Value::as_array) && arr.len() == 2 {
        let s = json_name(&arr[0])?.erase();
        let i = arr[1].as_u64().ok_or_else(|| Trap(format!("invalid HeadIndex proj idx {}", arr[1])))?;
        return Ok(Obj::ctor(3, [s, Obj::<Nat>::of_u64(i).erase()], 0));
    }
    if let Some(s) = o.get("lit").and_then(Value::as_str) {
        let lit = if let Ok(n) = s.parse::<num_bigint::BigUint>() {
            let nat = if let Some(u) = num_traits::ToPrimitive::to_u64(&n) {
                Obj::<Nat>::of_u64(u)
            } else {
                Obj::<Nat>::of_big(num_bigint::BigInt::from(n))
            };
            Obj::ctor(0, [nat.erase()], 0)
        } else {
            Obj::ctor(1, [Obj::<Str>::string_of(s).erase()], 0)
        };
        return Ok(Obj::ctor(4, [lit], 0));
    }
    if let Some(arr) = o.get("litBytes").and_then(Value::as_array) {
        let mut bs = Vec::with_capacity(arr.len());
        for item in arr {
            let b = item.as_u64().and_then(|u| u8::try_from(u).ok())
                .ok_or_else(|| Trap(format!("invalid HeadIndex litBytes byte {item}")))?;
            bs.push(b);
        }
        let lit = Obj::ctor(2, [Obj::<lean_rt::containers::ByteArray>::of_slice(&bs).erase()], 0);
        return Ok(Obj::ctor(4, [lit], 0));
    }
    trap(format!("unsupported grind HeadIndex JSON {v}"))
}

fn ematch_kind_obj(kind: &str) -> R<Obj> {
    let bool_ctor = |tag: u8, generalize: bool| {
        let mut o = Obj::ctor::<0>(tag, [], 1);
        o.set_scalar_field::<u8>(0, 0, generalize as u8);
        o
    };
    Ok(match kind {
        "=" => bool_ctor(0, false),
        "= gen" => bool_ctor(0, true),
        "=_" => bool_ctor(1, false),
        "=_ gen" => bool_ctor(1, true),
        "_=_" => bool_ctor(2, false),
        "_=_ gen" => bool_ctor(2, true),
        "←=" => Obj::scalar(3),
        "→" => Obj::scalar(4),
        "←" => bool_ctor(5, false),
        "← gen" => bool_ctor(5, true),
        "=>" => Obj::scalar(6),
        "<=" => Obj::scalar(7),
        "." => bool_ctor(8, false),
        ". gen" => bool_ctor(8, true),
        "" => Obj::scalar(9),
        _ => return trap(format!("unknown grind EMatchTheoremKind {kind:?}")),
    })
}

/// Build `Array RecordEntry` for a `Record::GrindEmatch` directly in Rust (matching `Leap.grindEntries`
/// and `Grind.Entry.ematch` layout).
#[allow(clippy::too_many_arguments)]
pub(in crate::elab::lean_meta) fn ematch_record_entries<C: Core>(
    rt: &mut Rt<H<C>>,
    env_ref: Ref<'_>,
    set: Name,
    thm: Name,
    proof: Name,
    kind: &str,
    min_indexable: bool,
    num_params: u32,
    patterns: &[Value],
    symbols: &[Value],
    level_params: &[Name],
    cnstrs: &[Value],
    scope: Scope,
) -> R<(Obj<Array<Any>>, bool)> {
    if !cnstrs.is_empty() {
        return trap("non-empty grind EMatchTheoremConstraint list in native ematch_record_entries");
    }
    // Look up the extension name for `set` (`grind` -> `Lean.Meta.Grind.grindExt`, `lia` -> `liaExt`, etc.).
    let ext_name = if let Some(cached) = rt.host.grind_ext_names.get(&set) {
        cached.clone()
    } else {
        let exts_fn = rt.find_str("Leap.grindExtensions").ok_or_else(|| Trap("missing Leap.grindExtensions".into()))?;
        let exts_out = rt.call_objs(exts_fn, vec![Obj::scalar(0)])?;
        let exts = super::super::io_value(
            rt,
            exts_out.downcast::<lean_rt::view::IoResult<Array<lean_rt::view::Prod<LName, Any>>>>().map_err(Trap)?,
            "Leap.grindExtensions",
        )?;
        let set_str = rt.elab().m.st_ref().names.display(set);
        let mut found: Option<Obj<LName>> = None;
        for pair in exts.borrow().iter() {
            let attr = pair.fst();
            if attr.to_string() == set_str {
                // `Grind.Extension` is `SimpleScopedEnvExtension` -> `ScopedEnvExtension` -> `PersistentEnvExtension` -> `name` at field 0.
                let scoped = pair.snd();
                let persistent = scoped.field(0);
                let name = persistent.field(0).downcast::<LName>().map_err(Trap)?;
                found = Some(name.to_owned());
                break;
            }
        }
        let Some(found) = found else {
            return trap(format!("no grind attribute {set_str}"));
        };
        rt.host.grind_ext_names.insert(set, found.clone());
        found
    };

    // Build `proof` expression: `mkConst proof (c.levelParams.map Level.param)` (matches `Leap.recordProof`).
    let proof_lean = syntax::lean_name_owned(&mut rt.host, proof);
    let proof_lparams: Vec<Name> = if let Some(ci) = rt.elab().m.find(proof) {
        ci.lparams.clone()
    } else if let Some(ci) = env::lookup_constant_info(rt, env_ref, proof_lean.borrow())? {
        // Every `ConstantInfo` ctor wraps a `*Val` whose field 0 is `ConstantVal` (`name`, `levelParams`, `type`).
        let cval = ci.borrow().erase().field(0).field(0);
        let lps_list = cval.field(1).downcast::<List<LName>>().map_err(Trap)?;
        lps_list
            .iter()
            .map(|n| syntax::native_name_ref(&mut rt.host, n))
            .collect()
    } else {
        // Declaration not yet in the environment; defer until present.
        return Ok((Obj::array_of(std::iter::empty()), false));
    };
    let proof_expr = {
        let st = rt.elab().m.st();
        let us: Vec<Level> = proof_lparams.iter().map(|&p| st.lv.param(p)).collect();
        let e = st.cnst(proof, &us);
        let handle = handles::term(&mut rt.host, e);
        handles::native_expr(rt, handle.borrow())?
    };

    let lps = Obj::array_of(level_params.iter().map(|&n| syntax::lean_name_owned(&mut rt.host, n).erase()));
    let mut pats = Vec::with_capacity(patterns.len());
    for p in patterns {
        pats.push(json_to_lean_expr(rt, p)?.erase());
    }
    let pats_list = Obj::<List<Any>>::list_of(pats.into_iter()).erase();
    let mut syms = Vec::with_capacity(symbols.len());
    for s in symbols {
        syms.push(json_to_head_index(s)?);
    }
    let syms_list = Obj::<List<Any>>::list_of(syms.into_iter()).erase();
    let origin = Obj::ctor(0, [syntax::lean_name_owned(&mut rt.host, thm).erase()], 0);
    let kind_obj = ematch_kind_obj(kind)?;
    let cnstrs_list = Obj::<List<Any>>::list_of(std::iter::empty()).erase();

    // `EMatchTheorem`: 8 object fields + 1 scalar byte (`minIndexable : Bool`).
    let mut ematch_thm = Obj::ctor(
        0,
        [
            lps.erase(),
            proof_expr.erase(),
            Obj::<Nat>::small(num_params as usize).erase(),
            pats_list,
            syms_list,
            origin,
            kind_obj,
            cnstrs_list,
        ],
        1,
    );
    ematch_thm.set_scalar_field::<u8>(8, 0, min_indexable as u8);

    // `Grind.Entry.ematch`: tag 3, 1 object field.
    let entry = Obj::ctor(3, [ematch_thm], 0);
    // `ScopedEnvExtension.Entry`: tag 0 (`global a`) or tag 1 (`scoped ns a`).
    let scoped_entry = match scope {
        None => Obj::ctor(0, [entry], 0),
        Some(ns) => Obj::ctor(1, [syntax::lean_name_owned(&mut rt.host, ns).erase(), entry], 0),
    };
    // `RecordEntry`: tag 0 (`ext`, `entry`).
    let rec_entry = Obj::ctor(0, [ext_name.erase(), scoped_entry], 0);
    Ok((Obj::array_of([rec_entry].into_iter()), true))
}
