//! Syntax and names between the elaborator and Lean objects.
//!
//! Lean's `Syntax`: `missing` (the scalar 0), `node info kind args` (1), `atom info val` (2) and
//! `ident info rawVal val preresolved` (3), each with its `SourceInfo`.
mod metadata;
pub(super) use metadata::{lean_metadata_syntax, metadata_syntax};
use super::MetaHost;
use crate::core::Core;
use crate::name::{Name, Part};
use crate::syntax::{Info, Node, Pre, Syntax as Stx};
use lean_rt::name::{mk_cached_name_num, mk_cached_name_str};
use lean_rt::obj::*;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::view::{Nat, Str};
use lean_rt::views::{self as lean, PreresolvedView, SourceInfoView, SyntaxView};
use std::rc::Rc;

const NO_INFO: usize = 2;

lean_rt::prim! {
    /// `FileMap.ofString (s)`.
    fn file_map[C: Core](rt: MetaHost<C>) for lean_rt::overrides::FileMapOfString => (s) -> Obj<lean::FileMap> {
        Ok(file_map_of(s))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(file_map::<C>());
}

/// The `FileMap` of `source`. Lean strings contain UTF-8: every newline byte is a complete character, and its
/// successor is a raw position.
fn file_map_of(source: Obj<Str>) -> Obj<lean::FileMap> {
    let bytes = source.borrow().bytes();
    let mut positions = vec![Obj::<Nat>::small(0)];
    positions.extend(bytes.iter().enumerate().filter(|&(_, &b)| b == b'\n').map(|(i, _)| Obj::small(i + 1)));
    positions.push(Obj::small(bytes.len()));
    Obj::<lean::FileMap>::new(source, Obj::array_of(positions.into_iter()))
}

/// The Lean name of a native name (persistent, cached).
pub fn lean_name<C: Core>(h: &mut MetaHost<C>, n: Name) -> O {
    if n.is_anon() {
        return bx(0);
    }
    if let Some(&o) = h.names.get(&n.0) {
        return o;
    }
    let names = &h.elab_held().m.st_ref().names;
    let (pre, part) = (names.prefix(n), names.part(n));
    let part = match part {
        Part::Str(s) => Ok(names.sym_str(s).to_string()),
        Part::Num(k) => Err(k),
    };
    let p = lean_name(h, pre);
    let o = match part {
        Ok(s) => mk_cached_name_str(p, &s),
        Err(k) => mk_cached_name_num(p, k as usize),
    };
    h.names.insert(n.0, o);
    o
}

/// An owned reference to the Lean name of `n` held in the host's name cache.
pub(super) fn lean_name_owned<C: Core>(h: &mut MetaHost<C>, n: Name) -> Obj<lean_rt::views::Name> {
    unsafe { Ref::from_raw(lean_name(h, n)).cast::<lean_rt::views::Name>() }.to_owned()
}

/// The size of `MetaHost`'s name memos, direct-mapped tables: 4096 entries each.
pub(super) const NAME_MEMO_BITS: u32 = 12;

/// Intern a borrowed Lean name in the elaborator's name store.
pub(super) fn native_name_ref<C: Core>(h: &mut MetaHost<C>, name: Ref<lean_rt::views::Name>) -> Name {
    native_name(h, name.raw())
}

/// The native name of a Lean name. A persistent object is never freed (a stock import's image read for the interfaces
/// of its compiled code apart, whose objects never reach here: [`super::stock_ir_heads`]), so its address names it for
/// the run (in `persistent_name_memo`, else `native_names`); any other is found by its cached hash in `name_memo` when
/// the entry there has its components.
pub fn native_name<C: Core>(h: &mut MetaHost<C>, o: O) -> Name {
    if is_scalar(o) {
        return Name::ANON;
    }
    let persistent = unsafe { ref_count(o) == 0 };
    let address = o as usize;
    let persistent_slot = address.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (usize::BITS - NAME_MEMO_BITS);
    if persistent {
        let (memo_address, memo) = h.persistent_name_memo[persistent_slot];
        if memo_address == address {
            return memo;
        }
        if let Some(&n) = h.native_names.get(&address) {
            h.persistent_name_memo[persistent_slot] = (address, n);
            return n;
        }
    }
    let hash = lean_rt::name::name_hash(unsafe { Ref::from_raw(o) });
    let slot = hash as usize & ((1 << NAME_MEMO_BITS) - 1);
    let (memo_hash, memo) = h.name_memo[slot];
    if memo_hash == hash && !memo.is_anon() && same_name(&h.elab_held().m.st_ref().names, memo, o) {
        return memo;
    }
    let n = unsafe {
        let pre = native_name(h, ctor_get(o, 0));
        let c = ctor_get(o, 1);
        let names = &mut h.elab_held().m.st().names;
        if tag(o) == 1 { names.str(pre, str_ref(c)) } else { names.num(pre, unbx(c) as u64) }
    };
    if persistent {
        h.native_names.insert(address, n);
        h.persistent_name_memo[persistent_slot] = (address, n);
    } else {
        h.name_memo[slot] = (hash, n);
    }
    n
}

/// The native name of a Lean name `o` (borrowed) when the native name table has it, without adding it: a name the table
/// lacks names no constant.
pub fn known_native_name<C: Core>(h: &mut MetaHost<C>, o: O) -> Option<Name> {
    if is_scalar(o) {
        return Some(Name::ANON);
    }
    if unsafe { ref_count(o) == 0 } && let Some(&n) = h.native_names.get(&(o as usize)) {
        return Some(n);
    }
    let pre = known_native_name(h, unsafe { ctor_get(o, 0) })?;
    let names = &h.elab_held().m.st_ref().names;
    unsafe {
        let c = ctor_get(o, 1);
        if tag(o) == 1 { names.find_str(pre, str_ref(c)) } else { names.find(pre, Part::Num(unbx(c) as u64)) }
    }
}

/// Whether native name `n` has the components of the Lean name `o` (borrowed), as `native_name` makes them.
pub(super) fn same_name(names: &crate::name::Names, mut n: Name, mut o: O) -> bool {
    loop {
        if is_scalar(o) || n.is_anon() {
            return is_scalar(o) && n.is_anon();
        }
        let same = unsafe {
            let c = ctor_get(o, 1);
            match (tag(o), names.part(n)) {
                (1, Part::Str(s)) => names.sym_str(s).as_bytes() == str_bytes(c),
                (2, Part::Num(k)) => is_scalar(c) && unbx(c) as u64 == k,
                _ => false,
            }
        };
        if !same {
            return false;
        }
        o = unsafe { ctor_get(o, 0) };
        n = names.prefix(n);
    }
}

pub(super) fn mk(tag: u8, fields: &[O]) -> O {
    unsafe {
        let o = alloc_ctor(tag, fields.len(), 0);
        for (i, f) in fields.iter().enumerate() {
            ctor_set(o, i, *f);
        }
        o
    }
}

fn list(xs: Vec<O>) -> O {
    let mut l = bx(0);
    for x in xs.into_iter().rev() {
        l = mk(1, &[x, l]);
    }
    l
}

/// Lean's `SourceInfo` of `i`, spanning the current module's text: `original` (with the leading and trailing
/// whitespace as `Substring.Raw`s), `synthetic` or `none`.
fn info_to_lean<C: Core>(h: &mut MetaHost<C>, i: Info) -> O {
    match i {
        Info::None => bx(NO_INFO),
        Info::Orig { .. } => super::parser::encode_info(h.source.borrow(), i).into_raw(),
        Info::Synth { pos, end, canonical } => unsafe {
            let o = alloc_ctor(1, 2, 1);
            ctor_set(o, 0, synth_pos_to_lean(pos));
            ctor_set(o, 1, synth_pos_to_lean(end));
            *ctor_scalar(o, 2, 0) = canonical as u8;
            o
        },
    }
}

/// Synthetic positions from `LARGE_POSITIONS` on stand for Lean positions that large or larger: the delaborator's
/// `SubExpr.Pos` annotations grow without bound with a term's depth. Each is the index of the Lean number, held in
/// `LARGE` (one entry for each scalar value), so that the syntax goes back to Lean as it came.
pub(crate) const LARGE_POSITIONS: u32 = 0xF000_0000;

#[derive(Default)]
struct LargePositions {
    values: Vec<O>,
    scalars: rustc_hash::FxHashMap<usize, u32>,
}

thread_local! {
    static LARGE: std::cell::RefCell<LargePositions> = Default::default();
}

/// The native position of the position `p` (borrowed) of Lean's synthetic source information.
pub(super) fn synth_pos_of_lean(p: O) -> R<u32> {
    if is_scalar(p) && unbx(p) < LARGE_POSITIONS as usize {
        return Ok(unbx(p) as u32);
    }
    LARGE.with(|large| {
        let mut large = large.borrow_mut();
        if is_scalar(p) && let Some(&i) = large.scalars.get(&unbx(p)) {
            return Ok(LARGE_POSITIONS + i);
        }
        let i = u32::try_from(large.values.len()).ok().filter(|&i| i < u32::MAX - LARGE_POSITIONS)
            .ok_or_else(|| lean_rt::interp::Trap("syntax position table full".into()))?;
        inc(p);
        large.values.push(p);
        if is_scalar(p) {
            large.scalars.insert(unbx(p), i);
        }
        Ok(LARGE_POSITIONS + i)
    })
}

/// Lean's position (owned) of the native position `p` of synthetic source information.
pub(super) fn synth_pos_to_lean(p: u32) -> O {
    if p < LARGE_POSITIONS {
        return bx(p as usize);
    }
    LARGE.with(|large| {
        let o = large.borrow().values[(p - LARGE_POSITIONS) as usize];
        inc(o);
        o
    })
}

/// The source information of a Lean `SourceInfo`.
pub(super) fn info_of(i: Ref<'_, lean::SourceInfo>) -> R<Info> {
    let at = |p: Ref<'_, Nat>| p.to_machine().ok_or_else(|| Trap("syntax position out of range".into()));
    Ok(match i.view() {
        SourceInfoView::None => Info::None,
        SourceInfoView::Original(x) => Info::Orig { lead: at(x.leading().start_pos())?, pos: at(x.pos())?, trail: at(x.trailing().stop_pos())?, end: at(x.end_pos())? },
        SourceInfoView::Synthetic(x) => Info::Synth { pos: synth_pos_of_lean(x.pos().raw())?, end: synth_pos_of_lean(x.end_pos().raw())?, canonical: x.canonical() != 0 },
    })
}

/// A native syntax tree as a Lean `Syntax` (owned).
pub fn to_lean<C: Core>(h: &mut MetaHost<C>, s: &Stx) -> O {
    match &*s.0 {
        Node::Missing => bx(0),
        Node::Atom(a) => mk(2, &[info_to_lean(h, s.1), mk_string(a)]),
        Node::Ident(n, pre) => {
            let val = lean_name(h, *n);
            let raw = match s.1 {
                Info::Orig { pos, end, .. } => super::parser::substring(h.source.borrow(), pos, end).into_raw(),
                _ => ident_raw(h, *n),
            };
            let pres = pre
                .iter()
                .map(|p| match p {
                    Pre::Namespace(ns) => mk(0, &[lean_name(h, *ns)]),
                    Pre::Decl(d, fields) => {
                        let fs = list(fields.iter().map(|f| mk_string(f)).collect());
                        mk(1, &[lean_name(h, *d), fs])
                    }
                })
                .collect();
            mk(3, &[info_to_lean(h, s.1), raw, val, list(pres)])
        }
        Node::Node(k, args) => {
            let kind = lean_name(h, *k);
            let a: Vec<O> = args.iter().map(|x| to_lean(h, x)).collect();
            let info = info_to_lean(h, s.1);
            mk(1, &[info, kind, lean_rt::prims::array::mk_array(&a)])
        }
    }
}

/// A native syntax tree owned by the Lean caller.
pub(super) fn to_lean_owned<C: Core>(h: &mut MetaHost<C>, s: &Stx) -> Obj<lean_rt::views::Syntax> {
    // SAFETY: `to_lean` gives an owned `Syntax`.
    unsafe { Obj::from_raw(to_lean(h, s)).cast() }
}

/// The `rawVal` of an identifier of name `n` without source text (the name's text as a substring), memoized by name
/// in a direct-mapped table: the identifiers Lean code receives repeat a few names many times.
fn ident_raw<C: Core>(h: &mut MetaHost<C>, n: Name) -> O {
    let slot = (n.0.wrapping_mul(0x9E37_79B9) >> (u32::BITS - NAME_MEMO_BITS)) as usize;
    let (memo, raw) = h.ident_raws[slot];
    if memo == n.0 && !raw.is_null() {
        inc(raw);
        return raw;
    }
    let text = h.elab_held().m.st_ref().names.display(n);
    let raw = mk(0, &[mk_string(&text), bx(0), bx(text.len())]);
    inc(raw);
    let (_, old) = std::mem::replace(&mut h.ident_raws[slot], (n.0, raw));
    if !old.is_null() { dec(old); }
    raw
}

/// A Lean `Syntax` (borrowed) as a native syntax tree.
pub fn of_lean<C: Core>(h: &mut MetaHost<C>, o: Ref<'_>) -> R<Stx> {
    // SAFETY: the caller lends a `Syntax`.
    of(h, unsafe { o.cast() })
}

fn of<C: Core>(h: &mut MetaHost<C>, s: Ref<'_, lean::Syntax>) -> R<Stx> {
    Ok(match s.view() {
        SyntaxView::Missing => Stx::missing(),
        SyntaxView::Node(x) => {
            let k = native_name_ref(h, x.kind());
            let v = x.args().iter().map(|a| of(h, a)).collect::<R<_>>()?;
            Stx::with_info(Node::Node(k, v), info_of(x.info())?)
        }
        SyntaxView::Atom(x) => Stx::with_info(Node::Atom(x.val().as_str().into()), info_of(x.info())?),
        SyntaxView::Ident(x) => {
            let n = native_name_ref(h, x.val());
            let pre = x.preresolved().iter().map(|p| match p.view() {
                PreresolvedView::Namespace(ns) => Pre::Namespace(native_name_ref(h, ns.ns())),
                PreresolvedView::Decl(d) => Pre::Decl(native_name_ref(h, d.n()), d.fields().iter().map(|f| f.as_str().into()).collect()),
            }).collect();
            Stx::with_info(Node::Ident(n, pre), info_of(x.info())?)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn file_maps_match_lean_for_unicode_and_line_endings() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let f = super::super::fun(rt, "Lean.FileMap.ofString");
            let f: lean_rt::typed::Fun<(Obj<Str>,), Obj<lean::FileMap>> = rt.typed_fn(f);
            for text in ["", "abc", "\n", "\r\n", "α🙂\nβ\n", "\0\n", "\n\n\n", "αβγ"] {
                let expected = rt.call_fn_ir(f, (Obj::string_of(text),)).unwrap();
                let actual = file_map_of(Obj::string_of(text));
                assert_eq!(actual.borrow().source().bytes(), expected.borrow().source().bytes());
                let positions = |map: &Obj<lean::FileMap>| map.borrow().positions().iter().map(|p| p.small()).collect::<Vec<_>>();
                assert_eq!(positions(&actual), positions(&expected), "{text:?}");
            }
        }).unwrap().join().unwrap();
    }
}
