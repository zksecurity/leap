//! Grind's persistent origin maps. Origin equality and hashing use its name, across all four constructors.
#![deny(unsafe_code)]
use super::*;
use super::super::phm::{self, Keys};
use lean_rt::view::{Array, Bool, List, Opt, Prod};
use lean_rt::views::{GrindEMatchTheorem, GrindOrigin, GrindOriginView, GrindTheorems, HeadIndexView, Name, PhmNode};
use std::convert::Infallible;

type Theorem = GrindEMatchTheorem;
type State = GrindTheorems<Theorem>;
type TheoremList = List<Theorem>;

struct Origins;
impl Origins {
    fn name(key: Ref<GrindOrigin>) -> Ref<Name> {
        match key.view() {
            GrindOriginView::Decl(v) => v.decl_name(),
            GrindOriginView::Fvar(v) => v.fvar_id(),
            GrindOriginView::Stx(v) => v.id(),
            GrindOriginView::Local(v) => v.id(),
        }
    }
}
impl Keys<GrindOrigin> for Origins {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<GrindOrigin>) -> Result<u64, Self::Error> { Ok(Self::name(key).hash()) }
    fn equal(&mut self, key: Ref<GrindOrigin>, other: Ref<GrindOrigin>) -> Result<bool, Self::Error> {
        Ok(Self::name(key).eq(Self::name(other)))
    }
}

macro_rules! insert_prim {
    ($name:ident, $sig:ident) => {
        lean_rt::prim! {
            /// `PersistentHashMap.insertAux` of a theorem set's origin map.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (node, hash, depth, key, value) -> Obj<PhmNode<GrindOrigin, Any>> {
                Ok(phm::phm_insert(&mut Origins, node, hash as u64, depth as u64, key, value).unwrap())
            }
        }
    };
}
insert_prim!(insert_add_entry, GrindOriginInsertAddEntry);
insert_prim!(insert_activate, GrindOriginInsertActivate);

struct Names;
impl Keys<Name> for Names {
    type Error = Infallible;
    fn hash(&mut self, key: Ref<Name>) -> Result<u64, Self::Error> { Ok(key.hash()) }
    fn equal(&mut self, key: Ref<Name>, other: Ref<Name>) -> Result<bool, Self::Error> { Ok(key.eq(other)) }
}

macro_rules! theorem_insert_prim {
    ($name:ident, $sig:ident) => {
        lean_rt::prim! {
            /// `Theorems.insert` for Lean's E-matching theorem instance: consume its first symbol, restore its
            /// origin, and prepend it to both indexes. Map shapes and list order follow the persistent-map API.
            fn $name[C: Core](rt: H<C>) for lean_rt::overrides::$sig => (state, theorem) -> Obj<State> {
                theorem_insert_in(rt, state, theorem)
            }
        }
    };
}
theorem_insert_prim!(theorem_insert_add_entry, GrindTheoremsInsertAddEntry);
theorem_insert_prim!(theorem_insert_activate, GrindTheoremsInsertActivate);

fn theorem_insert_in<C: Core>(rt: &mut Rt<H<C>>, state: Obj<State>, theorem: Obj<Theorem>) -> R<Obj<State>> {
    let Some((symbol, tail)) = theorem.borrow().symbols().uncons() else { return rt.fallback_fn((state, theorem)); };
    let HeadIndexView::Const(v) = symbol.view() else { return rt.fallback_fn((state, theorem)); };
    let name = v.const_name().to_owned();
    let tail = tail.to_owned();
    let mut theorem = theorem.into_mut();
    theorem.set_symbols(tail);
    let theorem = theorem.into_obj();
    let origin = theorem.borrow().origin().to_owned();
    let hash = name.borrow().hash();
    let origin_hash = Origins.hash(origin.borrow()).unwrap();
    let old = phm::phm_find(state.borrow().smap(), hash, |k| Names.equal(name.borrow(), k)).unwrap()
        .map_or_else(|| Obj::<TheoremList>::list_of(std::iter::empty()), |(_, v)| v.to_owned());
    let old_origin = phm::phm_find(state.borrow().omap(), origin_hash, |k| Origins.equal(origin.borrow(), k)).unwrap()
        .map_or_else(|| Obj::<TheoremList>::list_of(std::iter::empty()), |(_, v)| v.to_owned());
    let mut state = state.into_mut();
    state.update_origins(|origins| phm::phm_insert(&mut Origins, origins, origin_hash, 1, origin.clone(), Obj::scalar(0)).unwrap());
    state.update_erased(|erased| phm::phm_erase(&mut Origins, erased, origin_hash, origin.borrow()).unwrap());
    state.update_smap(|smap| phm::phm_insert(&mut Names, smap, hash, 1, name, Obj::<TheoremList>::cons(theorem.clone(), old)).unwrap());
    state.update_omap(|omap| phm::phm_insert(&mut Origins, omap, origin_hash, 1, origin, Obj::<TheoremList>::cons(theorem, old_origin)).unwrap());
    Ok(state.into_obj())
}

/// Imported theorem arrays are scanned in import order, including later entries shadowed by a
/// partially activated theorem reinserted into the first element.
fn retrieve_in<T>(states: Ref<Array<GrindTheorems<T>>>, name: Ref<Name>) -> Obj<Opt<Prod<List<T>, Array<GrindTheorems<T>>>>> {
    let hash = name.hash();
    let mut result = Vec::new();
    let mut updated = states.to_owned();
    for (i, state) in states.iter().enumerate() {
        let smap = state.smap();
        if let Some((_, list)) = phm::phm_find(smap, hash, |key| Names.equal(name, key)).unwrap() {
            result.extend(list.iter().map(Ref::to_owned));
            let smap = phm::phm_erase(&mut Names, smap.to_owned(), hash, name).unwrap();
            let mut state = state.to_owned().into_mut();
            state.set_smap(smap);
            updated.put(i, state.into_obj());
        }
    }
    if result.is_empty() { return Obj::none(); }
    Obj::some(Obj::pair(Obj::list_of(result.into_iter()), updated))
}

fn is_erased_in<T>(states: Ref<Array<GrindTheorems<T>>>, origin: Ref<GrindOrigin>) -> bool {
    let hash = Origins.hash(origin).unwrap();
    states.iter().any(|state| phm::phm_find(state.erased(), hash, |key| Origins.equal(origin, key)).unwrap().is_some())
}

lean_rt::prim! {
    fn retrieve[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayRetrieve => (_ty, states, name) -> Obj<Opt<Prod<List<Any>, Array<GrindTheorems<Any>>>>> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn retrieve_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayRetrieveredArg => (states, name) -> Obj<Opt<Prod<List<Any>, Array<GrindTheorems<Any>>>>> {
        Ok(retrieve_in(states.borrow(), name.borrow()))
    }
}

lean_rt::prim! {
    fn is_erased[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErased => (_ty, states, origin) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedredArg => (states, origin) -> bool {
        Ok(is_erased_in(states, origin))
    }
}

lean_rt::prim! {
    fn is_erased_boxed[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedboxed => (_ty, states, origin) -> Obj {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())).erase())
    }
}

lean_rt::prim! {
    fn is_erased_boxed_reduced[C: Core](rt: H<C>) for lean_rt::overrides::GrindTheoremsArrayIsErasedredArgboxed => (states, origin) -> Obj {
        Ok(Obj::<Bool>::bool_of(is_erased_in(states.borrow(), origin.borrow())).erase())
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(insert_add_entry::<C>());
    rt.over_sig(insert_activate::<C>());
    rt.over_sig(theorem_insert_add_entry::<C>());
    rt.over_sig(theorem_insert_activate::<C>());
    rt.over_sig(retrieve::<C>());
    rt.over_sig(retrieve_reduced::<C>());
    rt.over_sig(is_erased::<C>());
    rt.over_sig(is_erased_reduced::<C>());
    rt.over_sig(is_erased_boxed::<C>());
    rt.over_sig(is_erased_boxed_reduced::<C>());
}

#[cfg(test)]
#[allow(unsafe_code)]
mod tests;
