//! Faster equivalents of the compiler's own (LCNF) helpers: each computes what its Lean code computes, by the same
//! algorithm, and runs the Lean code itself for the work it does not replace.
#![forbid(unsafe_code)]
use super::{MetaHost, Rt};
use crate::core::Core;
use lean_rt::obj::{Any, Obj, ObjKind, Ref};
use lean_rt::view::Array;
use lean_rt::views::{Name, StateResult, StateResultView};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::cell::RefCell;

/// The positions of an array of declarations by their names' hashes. It holds a reference to the array, which is
/// therefore never updated in place nor freed while indexed: the same address is the same declarations.
struct Index {
    decls: Obj<Array<Any>>,
    by_hash: FxHashMap<u64, SmallVec<[u32; 1]>>,
}

thread_local! {
    /// The declarations last indexed: one analysis reads the same array for every call it evaluates.
    static INDEX: RefCell<Option<Index>> = const { RefCell::new(None) };
}

/// The name of declaration `d` (`d.name`: `Decl` extends `Signature`, whose first field is the name), unless a field
/// is a host object or the field read is not a name (another layout of `Decl`), for which the loop's body compares.
fn decl_name(d: Ref<'_>) -> Option<Ref<'_>> {
    let is_ctor = |o: Ref<'_>| matches!(o.object_kind(), ObjKind::Ctor(_));
    if !is_ctor(d) || d.num_objs() == 0 { return None; }
    let signature = d.field(0);
    if !is_ctor(signature) || signature.num_objs() == 0 { return None; }
    let name = signature.field(0);
    // `Name.anonymous` is the scalar 0; `.str` and `.num` are constructors 1 and 2 with two fields and the hash.
    let is_name = if name.is_scalar() { name.unbox() == 0 } else { matches!(name.object_kind(), ObjKind::Ctor(1 | 2)) && name.num_objs() == 2 };
    is_name.then_some(name)
}

/// The positions `k` in `start..size` of `decls` whose declaration is named `name`, in order, or `None` when a
/// declaration has a field the index cannot read.
fn matching(index: &mut Option<Index>, decls: Ref<'_, Array<Any>>, name: Ref<'_>, start: usize, size: usize) -> Option<SmallVec<[u32; 1]>> {
    if index.as_ref().is_none_or(|i| !i.decls.borrow().same(decls)) {
        let mut by_hash: FxHashMap<u64, SmallVec<[u32; 1]>> = FxHashMap::default();
        for (k, d) in decls.iter().enumerate() {
            by_hash.entry(lean_rt::name::name_hash(decl_name(d)?)).or_default().push(k as u32);
        }
        *index = Some(Index { decls: decls.to_owned(), by_hash });
    }
    let index = index.as_ref().unwrap();
    let candidates = index.by_hash.get(&lean_rt::name::name_hash(name)).map_or(&[][..], |c| &c[..]);
    Some(candidates.iter().copied().filter(|&k| {
        (start..size).contains(&(k as usize)) && decls.get(k as usize).and_then(decl_name).is_some_and(|n| lean_rt::name::name_eq(name, n))
    }).collect())
}

lean_rt::prim! {
    /// `FixedParams.evalApp`'s loop over the analyzed declarations, `for decl in (← read).decls do if declName ==
    /// decl.name then …`, as the compiler specializes it, through the declarations named `declName` alone: each runs
    /// the loop's own body (its IR, from that position to the next), and the others leave the state as the body would.
    fn eval_app_loop[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfFixedParamsEvalAppLoop => (name, args, decls, size, start, b, ctx, state) -> Obj<StateResult<Any, Any, Any>> {
        // Without an index, each position runs the body, which compares the names itself.
        let found = INDEX.with(|i| matching(&mut i.borrow_mut(), decls, name.borrow().erase(), start, size))
            .unwrap_or_else(|| (start as u32..size.max(start) as u32).collect());
        let mut state = state;
        for k in found {
            // The body at `k`, whose loop ends at `k + 1`.
            let k = k as usize;
            let r: Obj<StateResult<Any, Any, Any>> = rt.fallback_fn((name.clone(), args, decls, k + 1, k, Obj::scalar(0), ctx, state))?;
            // `EStateM.Result.ok a s` or `.error e s`.
            match r.borrow().view() {
                StateResultView::Ok(ok) => state = ok.field1().to_owned(),
                StateResultView::Error(_) => return Ok(r),
            }
        }
        // Each visited position yields `PUnit.unit`; none leaves `b`.
        let b = if start < size { Obj::scalar(0) } else { b };
        Ok(Obj::<StateResult<Any, Any, Any>>::ok(b, state))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(eval_app_loop::<C>());
}
