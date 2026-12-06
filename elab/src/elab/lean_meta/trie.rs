//! Lean.Data.Trie's UTF-8 byte traversal and path copying, in Lean's child order.
#![forbid(unsafe_code)]
use super::MetaHost;
use crate::core::Core;
use lean_rt::containers::ByteArray;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Opt, Str};
use lean_rt::views::{DataTrie, DataTrieView as V};

type H<C> = MetaHost<C>;

type Trie = DataTrie<Any>;

/// The value at node `t`.
fn value(t: Ref<'_, Trie>) -> Ref<'_, Opt<Any>> {
    match t.view() {
        V::Leaf(l) => l.field0(),
        V::Node1(n) => n.field0(),
        V::Node(n) => n.field0(),
    }
}

/// `find?` of `key` in `t`; `None` where a node has fewer children than bytes, which `get!` reports from Lean's code.
fn find_in(t: Ref<'_, Trie>, key: &[u8]) -> Option<Obj<Opt<Any>>> {
    let mut t = t;
    for &byte in key {
        t = match t.view() {
            V::Leaf(_) => return Some(Obj::none()),
            V::Node1(n) if n.field1() == byte => n.field2(),
            V::Node1(_) => return Some(Obj::none()),
            V::Node(n) => {
                let Some(i) = n.field1().as_slice().iter().position(|&b| b == byte) else { return Some(Obj::none()) };
                n.field2().get(i)?
            }
        };
    }
    Some(value(t).to_owned())
}

/// A missing key's suffix. The callback is called exactly once, on none, as insertEmpty does.
fn suffix<C: Core>(rt: &mut Rt<H<C>>, key: &[u8], f: Ref<'_>) -> R<Obj<Trie>> {
    let value: Obj = rt.apply_obj(f.to_owned(), [Obj::<Opt<Any>>::none().erase()])?;
    let mut tree = Obj::<Trie>::leaf(Obj::some(value));
    for &byte in key.iter().rev() {
        tree = Obj::<Trie>::node1(Obj::none(), byte, tree);
    }
    Ok(tree)
}

/// Node `t` with the child at `index` (its only child for a `node1`) replaced by `child`, or appended at the end.
fn with_child(t: Ref<'_, Trie>, index: usize, child: Obj<Trie>) -> Obj<Trie> {
    match t.view() {
        V::Node1(n) => Obj::<Trie>::node1(n.field0().to_owned(), n.field1(), child),
        V::Node(n) => {
            let mut children = n.field2().to_owned();
            if index < children.borrow().len() { children.replace(index, child); } else { children = children.push(child); }
            Obj::<Trie>::node(n.field0().to_owned(), n.field1().to_owned(), children)
        }
        V::Leaf(_) => unreachable!("a leaf has no children"),
    }
}

/// `upsert` of `key` in `t` with `f`, rebuilding the path to the changed node.
fn upsert_in<C: Core>(rt: &mut Rt<H<C>>, t: Ref<'_, Trie>, key: &[u8], f: Ref<'_>) -> R<Obj<Trie>> {
    let mut parents: Vec<(Ref<'_, Trie>, usize)> = Vec::new();
    let mut tree = t;
    let mut i = 0;
    let mut result = loop {
        if i == key.len() {
            let old = value(tree).to_owned();
            let value: Obj = rt.apply_obj(f.to_owned(), [old.erase()])?;
            let some = Obj::some(value);
            break match tree.view() {
                V::Leaf(_) => Obj::<Trie>::leaf(some),
                V::Node1(n) => Obj::<Trie>::node1(some, n.field1(), n.field2().to_owned()),
                V::Node(n) => Obj::<Trie>::node(some, n.field1().to_owned(), n.field2().to_owned()),
            };
        }
        let byte = key[i];
        match tree.view() {
            V::Leaf(l) => {
                let tail = suffix(rt, &key[i + 1..], f)?;
                break Obj::<Trie>::node1(l.field0().to_owned(), byte, tail);
            }
            V::Node1(n) => {
                let old = n.field1();
                if byte == old {
                    parents.push((tree, 0));
                    tree = n.field2();
                } else {
                    let tail = suffix(rt, &key[i + 1..], f)?;
                    let bytes = Obj::<ByteArray>::of_slice(&[byte, old]);
                    let children = Obj::array_of([tail, n.field2().to_owned()].into_iter());
                    break Obj::<Trie>::node(n.field0().to_owned(), bytes, children);
                }
            }
            V::Node(n) => {
                let (bytes, children) = (n.field1(), n.field2());
                if let Some(index) = bytes.as_slice().iter().position(|&b| b == byte) {
                    // Array.modify leaves an out-of-bounds index unchanged, without calling its callback.
                    let Some(child) = children.get(index) else { break tree.to_owned() };
                    parents.push((tree, index));
                    tree = child;
                } else {
                    let tail = suffix(rt, &key[i + 1..], f)?;
                    let mut children = children.to_owned();
                    children = children.push(tail);
                    break Obj::<Trie>::node(n.field0().to_owned(), bytes.to_owned().push(byte), children);
                }
            }
        }
        i += 1;
    };
    for (parent, index) in parents.into_iter().rev() {
        result = with_child(parent, index, result);
    }
    Ok(result)
}

/// A key's bytes.
fn bytes(k: Ref<'_, Str>) -> &[u8] {
    k.bytes()
}

lean_rt::prim! {
    fn find[C: Core](rt: H<C>) for lean_rt::overrides::TrieFind => (_a, t, k) -> Obj<Opt<Any>> {
        match find_in(t, bytes(k)) {
            Some(v) => Ok(v),
            None => rt.fallback_fn((Erased, t, k)),
        }
    }
}

lean_rt::prim! {
    fn find_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::TrieFindRedArg => (t, k) -> Obj<Opt<Any>> {
        match find_in(t, bytes(k)) {
            Some(v) => Ok(v),
            None => rt.fallback_fn((t, k)),
        }
    }
}

lean_rt::prim! {
    fn upsert[C: Core](rt: H<C>) for lean_rt::overrides::TrieUpsert => (_a, t, k, f) -> Obj<Trie> {
        upsert_in(rt, t.borrow(), bytes(k), f.borrow())
    }
}

lean_rt::prim! {
    fn upsert_red_arg[C: Core](rt: H<C>) for lean_rt::overrides::TrieUpsertRedArg => (t, k, f) -> Obj<Trie> {
        upsert_in(rt, t.borrow(), bytes(k), f.borrow())
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(find::<C>());
    rt.over_sig(find_red_arg::<C>());
    rt.over_sig(upsert::<C>());
    rt.over_sig(upsert_red_arg::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::{images::mk_name, interp::{Kind, Own}, ir::{DeclHead, Param, Ty}};

    /// Whether the tries `a` and `b` have the same shape and the same values.
    fn same(a: Ref<'_, Trie>, b: Ref<'_, Trie>) -> bool {
        let values = match (value(a).get(), value(b).get()) {
            (None, None) => true,
            (Some(x), Some(y)) => x.same(y),
            _ => false,
        };
        values && match (a.view(), b.view()) {
            (V::Leaf(_), V::Leaf(_)) => true,
            (V::Node1(x), V::Node1(y)) => x.field1() == y.field1() && same(x.field2(), y.field2()),
            (V::Node(x), V::Node(y)) => x.field1().as_slice() == y.field1().as_slice()
                && x.field2().len() == y.field2().len()
                && x.field2().iter().zip(y.field2().iter()).all(|(p, q)| same(p, q)),
            _ => false,
        }
    }

    lean_rt::prim! {
        /// The callback: one more than the value it is given (an `Option Nat`), starting from one.
        fn update[C: Core](rt: H<C>, value: Ref) -> Obj {
            Ok(Obj::scalar(if value.is_scalar() { 1 } else { value.field(0).unbox() + 1 }))
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_string_tries_match_lean_for_utf8_branches_prefixes_and_shared_updates() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let upsert_ir = rt.ir_fn::<lean_rt::overrides::TrieUpsertRedArg>().unwrap();
            let find_ir = rt.ir_fn::<lean_rt::overrides::TrieFindRedArg>().unwrap();
            let callback = rt.fun_id(mk_name("trieTestUpdate"));
            rt.fns[callback as usize].head = Some(DeclHead::new(rt.fns[callback as usize].name,
                vec![Param { x: 0, borrow: true, ty: Ty::Object }], Ty::Object, None).into());
            rt.fns[callback as usize].kind = Kind::Prim(update::<Native>().imp, Own::Borrow);
            let callback = lean_rt::obj::Obj::closure_of(callback, 1, Vec::new());
            let mut actual = Obj::<Trie>::leaf(Obj::none());
            let mut expected = actual.clone();
            let mut keys = vec!["".to_owned(), "a".into(), "ab".into(), "abc".into(), "αβ".into(), "\0".into()];
            keys.extend((0..100).map(|i| format!("{}{}{}", char::from(b'a' + (i % 25) as u8), i % 11, ["", "β", "α.x"][i % 3])));
            for pass in 0..3 {
                for key in keys.iter().rev() {
                    let key = Obj::<Str>::string_of(key);
                    expected = rt.call_ir_sig(upsert_ir, (expected, key.borrow(), callback.clone())).unwrap();
                    actual = upsert_in(rt, actual.borrow(), key.borrow().bytes(), callback.borrow()).unwrap();
                    assert!(same(expected.borrow(), actual.borrow()), "pass {pass}");
                    for query in [key.borrow().as_str(), "missing", "α", "", "ab"] {
                        let query = Obj::<Str>::string_of(query);
                        let want = rt.call_ir_sig(find_ir, (expected.borrow(), query.borrow())).unwrap();
                        let got = find_in(actual.borrow(), query.borrow().bytes()).unwrap();
                        match (want.borrow().get(), got.borrow().get()) {
                            (None, None) => {}
                            (Some(x), Some(y)) => assert!(x.same(y)),
                            _ => panic!("find? differs for {}", query.borrow().as_str()),
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
