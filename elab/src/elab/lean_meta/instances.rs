//! The instances Lean code's environment adds to the module's, skipping the maps' shared branches.
use super::{MetaHost, env::State};
use crate::core::Core;
use lean_rt::{calls, interp::{R, Rt}, obj::*, typed::Erased, view::{Array, Prod}};
use lean_rt::views::{self as lean, PhmNode};

type H<C> = MetaHost<C>;
pub(super) const EXTENSION: &str = "Lean.Meta.instanceExtension";

/// The instances `top` adds to `below`, the instance maps of two scopes: each one's name and priority.
fn added_names(top: Ref<'_, PhmNode<Any, Any>>, below: Ref<'_, PhmNode<Any, Any>>) -> Obj<Array<Prod<Any, Any>>> {
    let mut changes = Vec::new();
    let mut removed = false;
    super::phm::phm_diff::<Any, Any>(Some(below), top, &|a, b| lean_rt::name::name_eq(a, b), &mut changes, &mut removed);
    let pairs: Vec<_> = changes.into_iter().filter(|(_, _, old)| old.is_none())
        .map(|(name, entry, _)| Obj::pair(name.to_owned(), entry.field(2).to_owned())).collect();
    Obj::array_of(pairs.into_iter())
}

/// The instance map of the innermost scope of the instance extension's state in `env`, when `env` has a scope.
fn top_instances<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Option<Obj<PhmNode<Any, Any>>>> {
    let extension = calls::instance_extension(rt)?;
    let persistent = extension.borrow().field(1);
    let mode = persistent.field(0).field(2);
    let state = calls::pext_get_state(rt, Obj::scalar(0), persistent, env.to_owned(), mode, Obj::<lean::Name>::anonymous_impl())?;
    let stack = state.borrow().field(0);
    if stack.is_scalar() { return Ok(None); }
    let map = stack.field(0).field(0).field(1).downcast::<PhmNode<Any, Any>>().map_err(lean_rt::interp::Trap)?;
    Ok(Some(map.to_owned()))
}

/// `Leap.addedInstances env₀ env`: the instances `env`'s innermost scope adds to `env₀`'s.
fn added_instances_of<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Obj<Array<Prod<Any, Any>>>> {
    let (Some(top), Some(top0)) = (top_instances(rt, env)?, top_instances(rt, env0)?) else {
        return Ok(Obj::array_of(std::iter::empty()));
    };
    Ok(added_names(top.borrow(), top0.borrow()))
}

/// The changed instance leaves and scope sets of Lean's caller environment.
pub(super) fn view_change<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Option<crate::info::InstanceViewChange>> {
    let function = super::fun(rt, "Leap.instanceViewChange");
    let change = State(rt.call_borrowing(function, &[env0 as u64, env as u64])? as O);
    if is_scalar(change.0) {
        return Ok(None);
    }
    decode_view_change(rt, unsafe { ctor_get(change.0, 0) }).map(Some)
}

/// Changes to the enclosing scopes a forwarded command returned, outermost first.
pub(super) fn scope_changes<C: Core>(rt: &mut Rt<H<C>>, env0: O, env: O) -> R<Vec<(usize, crate::info::InstanceViewChange)>> {
    let function = super::fun(rt, "Leap.instanceScopeChanges");
    let changes = State(rt.call_borrowing(function, &[env0 as u64, env as u64])? as O);
    (0..unsafe { array_size(changes.0) }).map(|i| {
        let change = unsafe { array_get(changes.0, i) };
        let depth = super::nat(unsafe { ctor_get(change, 0) }, "instance scope depth out of range")?;
        Ok((depth, decode_view_change(rt, unsafe { ctor_get(change, 1) })?))
    }).collect()
}

fn decode_view_change<C: Core>(rt: &mut Rt<H<C>>, change: O) -> R<crate::info::InstanceViewChange> {
    use crate::info::{InstanceLeafChange, InstanceViewChange};
    unsafe {
        let leaves = ctor_get(change, 0);
        let mut decode_names = |array| (0..array_size(array)).map(|i| {
            super::syntax::native_name(&mut rt.host, array_get(array, i))
        }).collect();
        let opened = decode_names(ctor_get(change, 1));
        let closed = decode_names(ctor_get(change, 2));
        let erased = decode_names(ctor_get(change, 3));
        let restored = decode_names(ctor_get(change, 4));
        let mut decoded = Vec::with_capacity(array_size(leaves));
        for i in 0..array_size(leaves) {
            let leaf = array_get(leaves, i);
            let keys = ctor_get(leaf, 0);
            let keys = (0..array_size(keys)).map(|i| str_ref(array_get(keys, i)).to_owned()).collect();
            let values = ctor_get(leaf, 1);
            let values = (0..array_size(values)).map(|i| {
                let value = array_get(values, i);
                let name = super::syntax::native_name(&mut rt.host, ctor_get(value, 0));
                let data = ctor_get(value, 1);
                let priority = super::nat(ctor_get(data, 0), "instance priority out of range")?;
                let order = ctor_get(data, 1);
                let order = (0..array_size(order)).map(|i| super::nat(array_get(order, i), "instance argument index out of range"))
                    .collect::<R<_>>()?;
                Ok((name, priority, order))
            }).collect::<R<_>>()?;
            decoded.push(InstanceLeafChange { keys, values });
        }
        Ok(InstanceViewChange { leaves: decoded, opened, closed, erased, restored })
    }
}

lean_rt::prim! {
    /// `Leap.addedInstances (env₀ env)`.
    fn added_instances[C: Core](rt: H<C>, env0: Obj, env: Obj) -> Obj {
        added_instances_of(rt, env0.borrow(), env.borrow()).map(Obj::erase)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.addedInstances", added_instances::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::images::mk_name;

    struct NameKeys;
    impl super::super::phm::Keys<Any> for NameKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok(lean_rt::name::name_hash(key)) }
        fn equal(&mut self, a: Ref, b: Ref) -> Result<bool, Self::Error> { Ok(lean_rt::name::name_eq(a, b)) }
    }

    fn object(fields: &[O], bytes: usize) -> O {
        unsafe {
            let out = alloc_ctor(0, fields.len(), bytes);
            for (i, &value) in fields.iter().enumerate() { inc(value); ctor_set(out, i, value); }
            out
        }
    }

    fn cons(head: O, tail: O) -> O {
        let out = object(&[head, tail], 0);
        unsafe { (*out).tag = 1; }
        out
    }

    fn insert(root: State, i: usize, kind: u8) -> State {
        let name = mk_name(&format!("LocalInstances.entry{i}"));
        let array = State(lean_rt::prims::array::mk_array(&[]));
        let entry = object(&[array.0, bx(0), bx(i + 10), bx(0), array.0], 1);
        unsafe {
            *ctor_scalar(entry, 5, 0) = kind;
            let hash = lean_rt::name::name_hash(Ref::from_raw(name));
            inc(root.0);
            State(super::super::phm::phm_insert::<Any, Any, _>(&mut NameKeys, Obj::from_raw(root.0).cast(), hash, 1, Obj::from_raw(name), Obj::from_raw(entry)).map(Obj::into_raw).unwrap())
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn added_instance_differences_match_lean_in_fold_order() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap();
            let extension = State(calls::instance_extension(rt).unwrap().into_raw());
            let set_state = super::super::fun(rt, "Lean.PersistentEnvExtension.setState._redArg");
            let pure = super::super::fun(rt, "Leap.addedInstances");
            let persistent = unsafe { ctor_get(extension.0, 1) };
            let mode = unsafe { ctor_get(ctor_get(persistent, 0), 2) };
            let (persistent_ref, mode_ref) = unsafe { (Ref::from_raw(persistent), Ref::from_raw(mode)) };
            let state = State(calls::pext_get_state(rt, Obj::scalar(0), persistent_ref, env.clone().into_obj(), mode_ref,
                Obj::<lean::Name>::anonymous_impl()).unwrap().into_raw());
            let instance = Obj::scalar(0);
            let empty = State(calls::phm_empty(rt, Erased, Erased, instance.borrow(), instance.borrow()).unwrap().into_raw());
            let mut below = State::retain(empty.0);
            for i in 0..300 { below = insert(below, i, (i % 3) as u8); }
            let mut top = State::retain(below.0);
            for i in (100..500).step_by(3) { top = insert(top, i, (i % 3) as u8); }
            let independent = insert(State::retain(empty.0), 1, 1);
            let with_stack = |rt: &mut Rt<H<Native>>, maps: &[O]| {
                let mut stack = State(bx(0));
                for &map in maps.iter().rev() {
                    let instances = State(object(&[bx(0), map, empty.0], 0));
                    let frame = State(object(&[instances.0, empty.0], 1));
                    stack = State(cons(frame.0, stack.0));
                }
                let payload = unsafe { copy_ctor(state.0) };
                unsafe { dec(ctor_get(payload, 0)); inc(stack.0); ctor_set(payload, 0, stack.0); }
                let payload = State(payload);
                State(rt.call_borrowing(set_state, &[persistent as u64, env.0 as u64, payload.0 as u64]).unwrap() as O)
            };
            for (top, top0) in [(empty.0, empty.0), (below.0, below.0), (top.0, below.0), (below.0, top.0), (top.0, independent.0)] {
                for depth in 0..=3 {
                    let maps: Vec<O> = (0..depth).map(|i| if i == 0 { top } else { below.0 }).collect();
                    let env = with_stack(rt, &maps);
                    for depth0 in 0..=1 {
                        let env0 = with_stack(rt, &vec![top0; depth0]);
                        let expected = State(rt.call_borrowing(pure, &[env0.0 as u64, env.0 as u64]).unwrap() as O);
                        let actual = State(unsafe { added_instances_of(rt, Ref::from_raw(env0.0), Ref::from_raw(env.0)) }.unwrap().into_raw());
                        unsafe {
                            assert_eq!(array_size(expected.0), array_size(actual.0));
                            for i in 0..array_size(expected.0) {
                                let (a, b) = (array_get(expected.0, i), array_get(actual.0, i));
                                assert!(lean_rt::name::name_eq(Ref::from_raw(ctor_get(a, 0)), Ref::from_raw(ctor_get(b, 0))));
                                assert_eq!(ctor_get(a, 1), ctor_get(b, 1));
                            }
                        }
                    }
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
