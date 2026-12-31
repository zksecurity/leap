//! `String`, `Char` lists and `ByteArray`: `runtime/object.cpp`'s string functions and `lean.h`'s inline
//! ones. Positions are byte offsets.
use crate::containers::{ByteArray, Float, FloatArray};
use crate::interp::{Host, R, Rt};
use crate::name::string_hash;
use crate::obj::*;
use crate::typed::Erased;
use crate::view::{Array, List, Nat, Opt, Str};

const DEFAULT_CHAR: u32 = 'A' as u32;

/// `lean_mk_string_from_bytes`: a string of `s`, each invalid UTF-8 sequence (a byte that starts no valid character,
/// with the continuation bytes after it) replaced by U+FFFD.
pub fn string_from_bytes(s: &[u8]) -> Obj<Str> {
    if let Ok(valid) = std::str::from_utf8(s) {
        return Obj::string_of(valid);
    }
    let (mut v, mut i) = (String::with_capacity(s.len()), 0);
    while i < s.len() {
        match char_len(s, i) {
            Some(k) => {
                v.push_str(std::str::from_utf8(&s[i..i + k]).expect("a character `char_len` validated"));
                i += k;
            }
            None => {
                v.push('\u{fffd}');
                i += 1;
                while i < s.len() && s[i] & 0xc0 == 0x80 {
                    i += 1;
                }
            }
        }
    }
    Obj::string_of(&v)
}

/// [`string_from_bytes`], as a raw object its caller owns.
pub fn mk_string_from_bytes(s: &[u8]) -> O {
    string_from_bytes(s).into_raw()
}
/// `validate_utf8_one`: the length of the valid character at byte `i` of `s`, if one starts there.
fn char_len(s: &[u8], i: usize) -> Option<usize> {
    let c = s[i];
    let k = if c & 0x80 == 0 { 1 } else if c & 0xe0 == 0xc0 { 2 } else if c & 0xf0 == 0xe0 { 3 } else if c & 0xf8 == 0xf0 { 4 } else { return None };
    if k == 1 { Some(1) } else if i + k <= s.len() && s[i + 1..i + k].iter().all(|b| b & 0xc0 == 0x80) && get_at(s, i).is_some() { Some(k) } else { None }
}
fn first_byte(c: u8) -> bool {
    c & 0x80 == 0 || c & 0xe0 == 0xc0 || c & 0xf0 == 0xe0 || c & 0xf8 == 0xf0
}

/// `lean_string_utf8_get_core`: the character at byte `i`, if it decodes.
fn get_at(s: &[u8], i: usize) -> Option<u32> {
    let size = s.len();
    let c = s[i] as u32;
    if c & 0x80 == 0 {
        return Some(c);
    }
    if c & 0xe0 == 0xc0 && i + 1 < size {
        let r = ((c & 0x1f) << 6) | (s[i + 1] as u32 & 0x3f);
        if r >= 0x80 {
            return Some(r);
        }
    }
    if c & 0xf0 == 0xe0 && i + 2 < size {
        let r = ((c & 0x0f) << 12) | ((s[i + 1] as u32 & 0x3f) << 6) | (s[i + 2] as u32 & 0x3f);
        if r >= 0x800 && !(0xd800..=0xdfff).contains(&r) {
            return Some(r);
        }
    }
    if c & 0xf8 == 0xf0 && i + 3 < size {
        let r = ((c & 0x07) << 18) | ((s[i + 1] as u32 & 0x3f) << 12) | ((s[i + 2] as u32 & 0x3f) << 6) | (s[i + 3] as u32 & 0x3f);
        if (0x10000..=0x10ffff).contains(&r) {
            return Some(r);
        }
    }
    None
}

/// A `Char`'s value as a character (a valid one by `Char`'s invariant, else U+FFFD).
fn char_of(c: u32) -> char {
    char::from_u32(c).unwrap_or('\u{fffd}')
}

crate::prim! {
    pub(crate) fn s_push(rt, s: Obj<Str>, c: u32) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        Ok(s.push_char(char_of(c)))
    }
}
crate::prim! {
    /// `String.append (s) (t : @& String)`.
    pub(crate) fn s_append(rt, s: Obj<Str>, t: Ref<Str>) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        rt.observe_str(t.addr());
        Ok(s.push_str(t))
    }
}
crate::prim! {
    /// `String.pushn (s) (c) (n)`.
    pub(crate) fn s_pushn(rt, s: Obj<Str>, c: u32, n: Obj<Nat>) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        Ok(s.push_chars(char_of(c), n.borrow().to_machine().unwrap_or(0)))
    }
}
crate::prim! {
    pub(crate) fn s_byte_size(rt, s: Ref<Str>) -> Obj<Nat> {
        rt.observe_str(s.addr());
        Ok(Obj::small(s.bytes().len()))
    }
}
crate::prim! {
    pub(crate) fn s_length(rt, s: Ref<Str>) -> Obj<Nat> {
        rt.observe_str(s.addr());
        Ok(Obj::small(s.char_count()))
    }
}
/// The character at byte `i` of `s`, or the default character.
fn get(s: Ref<Str>, i: Ref) -> R<u32> {
    let s = s.bytes();
    let i = i.index();
    Ok(if i >= s.len() { DEFAULT_CHAR } else { get_at(s, i).unwrap_or(DEFAULT_CHAR) })
}
crate::prim! {
    /// `String.Pos.Raw.get (s : @& String) (p : @& Pos.Raw)`.
    pub(crate) fn s_get(rt, s: Ref<Str>, i: Ref) -> u32 {
        rt.observe_str(s.addr());
        get(s, i)
    }
}
crate::prim! {
    /// `String.Pos.Raw.get' (s : @& String) (p : @& Pos.Raw) (h)` and `String.decodeChar`.
    pub(crate) fn s_get_h(rt, s: Ref<Str>, i: Ref, _h: Erased) -> u32 {
        rt.observe_str(s.addr());
        get(s, i)
    }
}
crate::prim! {
    pub(crate) fn s_get_opt(rt, s: Ref<Str>, i: Ref) -> Obj<Opt<Any>> {
        rt.observe_str(s.addr());
        let s = s.bytes();
        let i = i.index();
        Ok(match (i < s.len()).then(|| get_at(s, i)).flatten() {
            Some(c) => Obj::some(Obj::scalar(c as usize)),
            None => Obj::none(),
        })
    }
}
/// The position after the character at `p` in `s`.
fn next(s: Ref<Str>, p: Ref<Nat>) -> R<Obj<Nat>> {
    let s = s.bytes();
    let Some(i) = p.small() else {
        return Ok(Obj::<Nat>::of_big(p.big() + 1));
    };
    if i >= s.len() {
        return Ok(Obj::of_u64(i as u64 + 1));
    }
    let c = s[i];
    let k = if c & 0x80 == 0 { 1 } else if c & 0xe0 == 0xc0 { 2 } else if c & 0xf0 == 0xe0 { 3 } else if c & 0xf8 == 0xf0 { 4 } else { 1 };
    Ok(Obj::small(i + k))
}
crate::prim! {
    /// `String.Pos.Raw.next (s : @& String) (p : @& Pos.Raw)`.
    pub(crate) fn s_next(rt, s: Ref<Str>, p: Ref<Nat>) -> Obj<Nat> {
        rt.observe_str(s.addr());
        next(s, p)
    }
}
crate::prim! {
    /// `String.Pos.Raw.next' (s : @& String) (p : @& Pos.Raw) (h)` and `String.Pos.next`.
    pub(crate) fn s_next_h(rt, s: Ref<Str>, p: Ref<Nat>, _h: Erased) -> Obj<Nat> {
        rt.observe_str(s.addr());
        next(s, p)
    }
}
pub(crate) fn string_utf8_prev_val(s: Ref<Str>, p: Ref<Nat>) -> Obj<Nat> {
    let b = s.bytes();
    let Some(mut i) = p.small() else {
        return Obj::<Nat>::of_big(p.big() - 1);
    };
    if i == 0 {
        return Obj::small(0);
    }
    if i > b.len() {
        return Obj::small(i - 1);
    }
    i -= 1;
    while !first_byte(b[i]) {
        i -= 1;
    }
    Obj::small(i)
}
crate::prim! {
    pub(crate) fn s_prev(rt, s: Ref<Str>, p: Ref<Nat>) -> Obj<Nat> {
        rt.observe_str(s.addr());
        Ok(string_utf8_prev_val(s, p))
    }
}
crate::prim! {
    pub(crate) fn s_at_end(rt, s: Ref<Str>, p: Ref) -> bool {
        rt.observe_str(s.addr());
        Ok(p.index() >= s.bytes().len())
    }
}
crate::prim! {
    pub(crate) fn s_is_valid_pos(rt, s: Ref<Str>, p: Ref) -> bool {
        rt.observe_str(s.addr());
        let s = s.bytes();
        if !p.is_scalar() {
            return Ok(false);
        }
        let i = p.unbox();
        Ok(i == s.len() || (i < s.len() && first_byte(s[i])))
    }
}
pub(crate) fn string_utf8_extract_val(s: Ref<Str>, b: Ref, e: Ref) -> Obj<Str> {
    let (text, bytes) = (s.as_str(), s.bytes());
    let (bb, mut ee) = (b.index(), e.index());
    let sz = bytes.len();
    if bb >= ee || bb >= sz || !first_byte(bytes[bb]) {
        return Obj::string_of("");
    }
    if ee > sz {
        ee = sz;
    }
    if ee < sz && !first_byte(bytes[ee]) {
        ee = sz;
    }
    Obj::string_of(&text[bb..ee])
}
crate::prim! {
    pub(crate) fn s_extract(rt, s: Ref<Str>, b: Ref, e: Ref) -> Obj<Str> {
        rt.observe_str(s.addr());
        Ok(string_utf8_extract_val(s, b, e))
    }
}
crate::prim! {
    pub(crate) fn s_extract_fast(rt, s: Ref<Str>, b: Ref, e: Ref) -> Obj<Str> {
        rt.observe_str(s.addr());
        let (bb, e) = (b.unbox(), e.unbox());
        Ok(Obj::string_of(if bb >= e { "" } else { &s.as_str()[bb..e] }))
    }
}
/// `s` with the character at byte `p` replaced by `c` (`s` consumed), or `s` when `p` is no character's start.
fn set(s: Obj<Str>, p: Ref, c: u32) -> R<Obj<Str>> {
    let text = s.borrow().as_str();
    let b = text.as_bytes();
    if !p.is_scalar() || p.unbox() >= b.len() || !first_byte(b[p.unbox()]) {
        return Ok(s);
    }
    let i = p.unbox();
    let k = match b[i] {
        c if c & 0x80 == 0 => 1,
        c if c & 0xe0 == 0xc0 => 2,
        c if c & 0xf0 == 0xe0 => 3,
        _ => 4,
    };
    let mut v = String::with_capacity(b.len() + 4);
    v.push_str(&text[..i]);
    v.push(char_of(c));
    v.push_str(&text[(i + k).min(b.len())..]);
    Ok(s.rebuilt(&v))
}
crate::prim! {
    /// `String.Pos.Raw.set (s) (p : @& Pos.Raw) (c)`.
    pub(crate) fn s_set(rt, s: Obj<Str>, p: Ref, c: u32) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        set(s, p, c)
    }
}
crate::prim! {
    /// `String.Pos.set (s) (p : s.Pos) (c) (h)`.
    pub(crate) fn s_pos_set(rt, s: Obj<Str>, p: Obj, c: u32, _h: Erased) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        set(s, p.borrow(), c)
    }
}
crate::prim! {
    /// `String.getUTF8Byte (s : @& String) (p) (h)`.
    pub(crate) fn s_get_byte(rt, s: Ref<Str>, p: Obj, _h: Erased) -> u8 {
        rt.observe_str(s.addr());
        Ok(s.bytes()[p.borrow().unbox()])
    }
}
#[inline(always)]
pub(crate) fn string_eq_val(s: Ref<Str>, t: Ref<Str>) -> bool { s.bytes() == t.bytes() }
#[inline(always)]
pub(crate) fn string_lt_val(s: Ref<Str>, t: Ref<Str>) -> bool { s.bytes() < t.bytes() }
#[inline(always)]
pub(crate) fn string_compare_val(s: Ref<Str>, t: Ref<Str>) -> u8 {
    match s.bytes().cmp(t.bytes()) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}
#[inline(always)]
pub(crate) fn string_hash_val(s: Ref<Str>) -> u64 { string_hash(s.bytes()) }
#[inline(always)]
pub(crate) fn string_memcmp_val(x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref) -> bool {
    let (l, r, n) = (l.unbox(), r.unbox(), n.unbox());
    x.bytes()[l..l + n] == y.bytes()[r..r + n]
}
#[inline(always)]
pub(crate) fn string_memcmp_lt_val(x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref) -> bool {
    let (l, r, n) = (l.unbox(), r.unbox(), n.unbox());
    x.bytes()[l..l + n] < y.bytes()[r..r + n]
}
#[inline(always)]
pub(crate) fn string_memcmp_compare_val(x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref) -> u8 {
    let (l, r, n) = (l.unbox(), r.unbox(), n.unbox());
    match x.bytes()[l..l + n].cmp(&y.bytes()[r..r + n]) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}
crate::prim! {
    pub(crate) fn s_eq(rt, s: Ref<Str>, t: Ref<Str>) -> bool {
        rt.observe_str(s.addr());
        rt.observe_str(t.addr());
        Ok(string_eq_val(s, t))
    }
}
crate::prim! {
    pub(crate) fn s_lt(rt, s: Ref<Str>, t: Ref<Str>) -> bool {
        rt.observe_str(s.addr());
        rt.observe_str(t.addr());
        Ok(string_lt_val(s, t))
    }
}
crate::prim! {
    pub(crate) fn s_compare(rt, s: Ref<Str>, t: Ref<Str>) -> u8 {
        rt.observe_str(s.addr());
        rt.observe_str(t.addr());
        Ok(string_compare_val(s, t))
    }
}
crate::prim! {
    pub(crate) fn s_hash(rt, s: Ref<Str>) -> u64 {
        rt.observe_str(s.addr());
        Ok(string_hash_val(s))
    }
}
crate::prim! {
    /// `memcmpStr (x y : @& String) (l r : @& Pos.Raw) (n : @& Nat) (h₁) (h₂)`.
    pub(crate) fn s_memcmp(rt, x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref, _h1: Erased, _h2: Erased) -> bool {
        rt.observe_str(x.addr());
        rt.observe_str(y.addr());
        Ok(string_memcmp_val(x, y, l, r, n))
    }
}
crate::prim! {
    /// `memcmpStrLt (x y : @& String) (l r : @& Pos.Raw) (n : @& Nat) (h₁) (h₂)`.
    pub(crate) fn s_memcmp_lt(rt, x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref, _h1: Erased, _h2: Erased) -> bool {
        rt.observe_str(x.addr());
        rt.observe_str(y.addr());
        Ok(string_memcmp_lt_val(x, y, l, r, n))
    }
}
crate::prim! {
    /// `memcmpStrCompare (x y : @& String) (l r : @& Pos.Raw) (n : @& Nat) (h₁) (h₂) : Ordering`.
    pub(crate) fn s_memcmp_compare(rt, x: Ref<Str>, y: Ref<Str>, l: Ref, r: Ref, n: Ref, _h1: Erased, _h2: Erased) -> u8 {
        rt.observe_str(x.addr());
        rt.observe_str(y.addr());
        Ok(string_memcmp_compare_val(x, y, l, r, n))
    }
}
/// The string of the characters `l` lists, which it consumes.
fn string_of_list(l: Obj<List<Any>>) -> Obj<Str> {
    let v: String = l.borrow().iter().map(|c| char_of(c.unbox() as u32)).collect();
    Obj::string_of(&v)
}
crate::prim! {
    /// `String.mk` consumes the list.
    pub(crate) fn s_mk(rt) for crate::overrides::StringMk => (l) -> Obj<Str> { Ok(string_of_list(l)) }
}
crate::prim! {
    /// `String.ofList` consumes the list.
    pub(crate) fn s_of_list(rt) for crate::overrides::StringOfList => (l) -> Obj<Str> { Ok(string_of_list(l)) }
}
pub(crate) fn string_of_usize_val(n: usize) -> Obj<Str> {
    let mut buf = [0u8; 20];
    let mut pos = buf.len();
    let mut x = n;
    loop {
        pos -= 1;
        buf[pos] = b'0' + (x % 10) as u8;
        x /= 10;
        if x == 0 { break; }
    }
    Obj::<Str>::string_of_ascii(&buf[pos..])
}
crate::prim! { pub(crate) fn s_of_usize(rt, n: usize) -> Obj<Str> { Ok(string_of_usize_val(n)) } }
crate::prim! {
    /// `String.ofByteArray (b) (h)` consumes the byte array.
    pub(crate) fn s_from_utf8(rt, b: Obj<ByteArray>, _h: Erased) -> Obj<Str> {
        Ok(string_from_bytes(b.borrow().as_slice()))
    }
}
crate::prim! {
    pub(crate) fn s_validate_utf8(rt, b: Ref<ByteArray>) -> bool {
        Ok(std::str::from_utf8(b.as_slice()).is_ok())
    }
}
crate::prim! {
    /// `String.Internal.isEmpty (s)`.
    pub(crate) fn s_is_empty(rt, s: Obj<Str>) -> bool {
        rt.observe_str(s.borrow().addr());
        Ok(s.borrow().bytes().is_empty())
    }
}

/// A byte array of `s`, as a raw object its caller owns.
pub fn mk_byte_array(s: &[u8]) -> O {
    Obj::<ByteArray>::of_slice(s).into_raw()
}
crate::prim! {
    pub(crate) fn ba_size(rt, b: Ref<ByteArray>) -> Obj<Nat> {
        Ok(Obj::small(b.len()))
    }
}
crate::prim! {
    pub(crate) fn ba_usize(rt, b: Ref<ByteArray>) -> usize {
        Ok(b.len())
    }
}
const BA_OUT_OF_BOUNDS: &str = "Error: index out of bounds";

/// Byte `i` of `b`, or `0` out of bounds (printing stock's OOB message when `report`).
fn get_byte<H: Host>(rt: &mut Rt<H>, b: Ref<ByteArray>, i: Ref, report: bool) -> R<u8> {
    if let Some(&v) = b.as_slice().get(i.index()) {
        Ok(v)
    } else {
        if report {
            super::io::eprintln(rt, BA_OUT_OF_BOUNDS)?;
        }
        Ok(0)
    }
}
crate::prim! {
    /// `ByteArray.get! (a : @& ByteArray) (i : @& Nat)`.
    pub(crate) fn ba_get(rt, b: Ref<ByteArray>, i: Ref) -> u8 {
        get_byte(rt, b, i, true)
    }
}
crate::prim! {
    /// `ByteArray.getAsNat! (a : @& ByteArray) (i : @& Nat) : Nat`.
    pub(crate) fn ba_get_as_nat(rt, b: Ref<ByteArray>, i: Ref) -> Obj<Nat> {
        Ok(Obj::small(get_byte(rt, b, i, true)? as usize))
    }
}
crate::prim! {
    /// `ByteArray.get (a : @& ByteArray) (i : @& Nat) (h)`.
    pub(crate) fn ba_fget(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u8 {
        get_byte(rt, b, i, false)
    }
}
crate::prim! {
    pub(crate) fn ba_uget(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u8 {
        Ok(b.as_slice()[i])
    }
}
crate::prim! {
    /// `ByteArray.ugetUInt16LE (a : @& ByteArray) (i : USize) (h)`.
    pub(crate) fn ba_uget_u16_le(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u16 {
        let s = b.as_slice();
        Ok(u16::from_le_bytes([s[i], s[i + 1]]))
    }
}
crate::prim! {
    /// `ByteArray.ugetUInt32LE (a : @& ByteArray) (i : USize) (h)`.
    pub(crate) fn ba_uget_u32_le(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u32 {
        let s = b.as_slice();
        Ok(u32::from_le_bytes([s[i], s[i + 1], s[i + 2], s[i + 3]]))
    }
}
crate::prim! {
    /// `ByteArray.ugetUInt64LE (a : @& ByteArray) (i : USize) (h)`.
    pub(crate) fn ba_uget_u64_le(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u64 {
        let s = b.as_slice();
        Ok(u64::from_le_bytes([s[i], s[i + 1], s[i + 2], s[i + 3], s[i + 4], s[i + 5], s[i + 6], s[i + 7]]))
    }
}
crate::prim! {
    pub(crate) fn ba_empty(rt, c: Ref) -> Obj<ByteArray> {
        Ok(Obj::<ByteArray>::empty_with_capacity(c.index().min(1 << 30)))
    }
}
#[inline(always)]
pub(crate) fn ba_replicate_val(n: Ref, v: u8) -> Obj<ByteArray> {
    Obj::<ByteArray>::of_slice(&vec![v; n.index()])
}
crate::prim! {
    /// `ByteArray.replicate (n : @& Nat) (v : UInt8) : ByteArray`.
    pub(crate) fn ba_replicate(rt, n: Ref, v: u8) -> Obj<ByteArray> {
        Ok(ba_replicate_val(n, v))
    }
}
crate::prim! {
    /// `ByteArray.shrink (a : ByteArray) (n : @& Nat) : ByteArray`.
    pub(crate) fn ba_shrink(rt, b: Obj<ByteArray>, n: Ref) -> Obj<ByteArray> {
        if !n.is_scalar() {
            return Ok(b);
        }
        Ok(b.shrink(n.unbox()))
    }
}
crate::prim! {
    pub(crate) fn ba_push(rt, b: Obj<ByteArray>, v: u8) -> Obj<ByteArray> {
        Ok(b.push(v))
    }
}
/// `b` with byte `i` replaced by `v` (`b` consumed), or as it is out of bounds.
fn set_byte<H: Host>(rt: &mut Rt<H>, b: Obj<ByteArray>, i: Ref, v: u8, report: bool) -> R<Obj<ByteArray>> {
    let idx = i.index();
    if report && idx >= b.borrow().len() {
        super::io::eprintln(rt, BA_OUT_OF_BOUNDS)?;
    }
    Ok(b.set(idx, v))
}
crate::prim! {
    /// `ByteArray.set! (a) (i : @& Nat) (v)`.
    pub(crate) fn ba_set(rt, b: Obj<ByteArray>, i: Ref, v: u8) -> Obj<ByteArray> {
        set_byte(rt, b, i, v, true)
    }
}
crate::prim! {
    /// `ByteArray.set (a) (i : @& Nat) (v) (h)`.
    pub(crate) fn ba_fset(rt, b: Obj<ByteArray>, i: Ref, v: u8, _h: Erased) -> Obj<ByteArray> {
        set_byte(rt, b, i, v, false)
    }
}
crate::prim! {
    pub(crate) fn ba_uset(rt, b: Obj<ByteArray>, i: usize, v: u8, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i] = v;
        Ok(b)
    }
}
crate::prim! {
    /// `ByteArray.usetUInt16LE (a : ByteArray) (i : USize) (v : UInt16) (h)`.
    pub(crate) fn ba_uset_u16_le(rt, b: Obj<ByteArray>, i: usize, v: u16, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 2].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    /// `ByteArray.usetUInt32LE (a : ByteArray) (i : USize) (v : UInt32) (h)`.
    pub(crate) fn ba_uset_u32_le(rt, b: Obj<ByteArray>, i: usize, v: u32, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 4].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    /// `ByteArray.usetUInt64LE (a : ByteArray) (i : USize) (v : UInt64) (h)`.
    pub(crate) fn ba_uset_u64_le(rt, b: Obj<ByteArray>, i: usize, v: u64, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 8].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_uget_u16_be(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u16 {
        Ok(u16::from_be_bytes(b.as_slice()[i..i + 2].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_uget_u32_be(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u32 {
        Ok(u32::from_be_bytes(b.as_slice()[i..i + 4].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_uget_u64_be(rt, b: Ref<ByteArray>, i: usize, _h: Erased) -> u64 {
        Ok(u64::from_be_bytes(b.as_slice()[i..i + 8].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_uset_u16_be(rt, b: Obj<ByteArray>, i: usize, v: u16, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 2].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_uset_u32_be(rt, b: Obj<ByteArray>, i: usize, v: u32, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 4].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_uset_u64_be(rt, b: Obj<ByteArray>, i: usize, v: u64, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        b.make_mut()[i..i + 8].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u16_le(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u16 {
        let i = i.unbox();
        Ok(u16::from_le_bytes(b.as_slice()[i..i + 2].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u32_le(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u32 {
        let i = i.unbox();
        Ok(u32::from_le_bytes(b.as_slice()[i..i + 4].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u64_le(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u64 {
        let i = i.unbox();
        Ok(u64::from_le_bytes(b.as_slice()[i..i + 8].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u16_le(rt, b: Obj<ByteArray>, i: Ref, v: u16, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 2].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u32_le(rt, b: Obj<ByteArray>, i: Ref, v: u32, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 4].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u64_le(rt, b: Obj<ByteArray>, i: Ref, v: u64, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 8].copy_from_slice(&v.to_le_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u16_be(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u16 {
        let i = i.unbox();
        Ok(u16::from_be_bytes(b.as_slice()[i..i + 2].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u32_be(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u32 {
        let i = i.unbox();
        Ok(u32::from_be_bytes(b.as_slice()[i..i + 4].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fget_u64_be(rt, b: Ref<ByteArray>, i: Ref, _h: Erased) -> u64 {
        let i = i.unbox();
        Ok(u64::from_be_bytes(b.as_slice()[i..i + 8].try_into().unwrap()))
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u16_be(rt, b: Obj<ByteArray>, i: Ref, v: u16, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 2].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u32_be(rt, b: Obj<ByteArray>, i: Ref, v: u32, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 4].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    pub(crate) fn ba_fset_u64_be(rt, b: Obj<ByteArray>, i: Ref, v: u64, _h: Erased) -> Obj<ByteArray> {
        let mut b = b;
        let i = i.unbox();
        b.make_mut()[i..i + 8].copy_from_slice(&v.to_be_bytes());
        Ok(b)
    }
}
crate::prim! {
    /// `ByteArray.copySlice (src : @& ByteArray) (srcOff : @& Nat) (dest) (destOff : @& Nat) (len : @& Nat) (exact)`:
    /// `dest` with `len` bytes of `src` from `srcOff` on written at `destOff`, both clamped to the arrays; `exact` asks
    /// for no spare capacity when `dest` grows.
    pub(crate) fn ba_copy_slice(rt, src: Ref<ByteArray>, src_off: Ref, dest: Obj<ByteArray>, dest_off: Ref, len: Ref, exact: u8) -> Obj<ByteArray> {
        Ok(dest.copy_slice(src, src_off.index(), dest_off.index(), len.index(), exact != 0))
    }
}
#[inline(always)]
pub(crate) fn ba_hash_val(b: Ref<ByteArray>) -> u64 { string_hash(b.as_slice()) }
pub(crate) fn ba_mk_val(a: Obj<Array<Any>>) -> Obj<ByteArray> {
    let v: Vec<u8> = a.borrow().iter().map(|x| x.unbox() as u8).collect();
    Obj::of_slice(&v)
}
pub(crate) fn ba_data_val(b: Obj<ByteArray>) -> Obj<Array<Any>> {
    Obj::array_of(b.borrow().as_slice().iter().map(|&c| Obj::scalar(c as usize)))
}
crate::prim! { pub(crate) fn ba_hash(rt, b: Ref<ByteArray>) -> u64 { Ok(ba_hash_val(b)) } }
crate::prim! {
    /// `ByteArray.mk` consumes an `Array UInt8`.
    pub(crate) fn ba_mk(rt, a: Obj<Array<Any>>) -> Obj<ByteArray> { Ok(ba_mk_val(a)) }
}
crate::prim! {
    /// `ByteArray.data` consumes the byte array.
    pub(crate) fn ba_data(rt, b: Obj<ByteArray>) -> Obj<Array<Any>> { Ok(ba_data_val(b)) }
}
crate::prim! {
    /// `String.getUtf8Byte (s) (p) (h)` consumes the string.
    pub(crate) fn s_get_byte_own(rt, s: Obj<Str>, p: Obj, _h: Erased) -> u8 {
        rt.observe_str(s.borrow().addr());
        Ok(s.borrow().bytes()[p.borrow().unbox()])
    }
}
crate::prim! {
    /// `String.Internal.ugetUTF8Byte (s : @& String) (i : USize) (h)`.
    pub(crate) fn s_uget_byte(rt, s: Ref<Str>, i: usize, _h: Erased) -> u8 {
        rt.observe_str(s.addr());
        Ok(s.bytes()[i])
    }
}
crate::prim! {
    /// `String.get!`: the character at byte `i`, or a panic and the default character when `i` is no character's
    /// start.
    pub(crate) fn s_get_bang(rt, s: Ref<Str>, i: Ref) -> u32 {
        rt.observe_str(s.addr());
        let s = s.bytes();
        let c = if i.is_scalar() && i.unbox() < s.len() { get_at(s, i.unbox()) } else { None };
        match c {
            Some(c) => Ok(c),
            None => {
                super::io::eprintln(rt, "Error: invalid `String.Pos` at `String.get!`")?;
                Ok(DEFAULT_CHAR)
            }
        }
    }
}
crate::prim! {
    /// `String.toByteArray` consumes the string.
    pub(crate) fn s_to_utf8_own(rt, s: Obj<Str>) -> Obj<ByteArray> {
        rt.observe_str(s.borrow().addr());
        Ok(Obj::of_slice(s.borrow().bytes()))
    }
}
crate::prim! {
    /// `String.markLinear`.
    pub(crate) fn s_mark_linear(rt, s: Obj<Str>) -> Obj<Str> {
        rt.observe_str(s.borrow().addr());
        Ok(s.mark_linear())
    }
}
crate::prim! {
    /// `String.propagateMark (src : @& String) (dst)`: `dst`, marked linear when `src` is.
    pub(crate) fn s_propagate_mark(rt, src: Ref<Str>, dst: Obj<Str>) -> Obj<Str> {
        rt.observe_str(src.addr());
        rt.observe_str(dst.borrow().addr());
        Ok(dst.propagate_mark(src))
    }
}

/// A `String.Slice`'s bytes: fields `str`, `startInclusive` and `endExclusive`.
fn slice_bytes<'a>(s: Ref<'a>) -> &'a [u8] {
    &s.field(0).bytes()[s.field(1).unbox()..s.field(2).unbox()]
}
#[inline(always)]
pub(crate) fn slice_hash_val(s: Ref) -> u64 { string_hash(slice_bytes(s)) }
crate::prim! {
    /// `String.Slice.hash (s : @& Slice)`.
    pub(crate) fn slice_hash(rt, s: Ref) -> u64 {
        rt.observe_str(s.field(0).addr());
        Ok(slice_hash_val(s))
    }
}

#[inline(always)]
pub(crate) fn ba_lt_val(a: Ref<ByteArray>, b: Ref<ByteArray>) -> bool { a.as_slice() < b.as_slice() }
#[inline(always)]
pub(crate) fn ba_compare_val(a: Ref<ByteArray>, b: Ref<ByteArray>) -> u8 {
    match a.as_slice().cmp(b.as_slice()) {
        std::cmp::Ordering::Less => 0,
        std::cmp::Ordering::Equal => 1,
        std::cmp::Ordering::Greater => 2,
    }
}
crate::prim! {
    /// `ByteArray.beq (a b : @& ByteArray)` and `ByteArray.decEq`.
    pub(crate) fn ba_eq(rt, a: Ref<ByteArray>, b: Ref<ByteArray>) -> bool {
        Ok(a.as_slice() == b.as_slice())
    }
}
crate::prim! {
    /// `ByteArray.compare (a b : @& ByteArray) : Ordering`.
    pub(crate) fn ba_compare(rt, a: Ref<ByteArray>, b: Ref<ByteArray>) -> u8 { Ok(ba_compare_val(a, b)) }
}
crate::prim! {
    /// `ByteArray.decidableLT (a b : @& ByteArray) : Decidable (a < b)`.
    pub(crate) fn ba_dec_lt(rt, a: Ref<ByteArray>, b: Ref<ByteArray>) -> bool { Ok(ba_lt_val(a, b)) }
}
/// A `ByteSlice`'s bytes: fields `byteArray`, `start` and `stop`.
fn byteslice_bytes<'a>(s: Ref<'a>) -> &'a [u8] {
    &s.field(0).downcast::<ByteArray>().expect("a ByteSlice's byte array").as_slice()[s.field(1).unbox()..s.field(2).unbox()]
}
crate::prim! {
    /// `ByteSlice.beq (a b : @& ByteSlice)`.
    pub(crate) fn byteslice_eq(rt, a: Ref, b: Ref) -> bool {
        Ok(a.same(b) || byteslice_bytes(a) == byteslice_bytes(b))
    }
}
crate::prim! {
    /// `ByteArray.markLinear`.
    pub(crate) fn ba_mark_linear(rt, a: Obj<ByteArray>) -> Obj<ByteArray> {
        Ok(a.mark_linear())
    }
}
crate::prim! {
    /// `ByteArray.propagateMark (src : @& ByteArray) (dst)`.
    pub(crate) fn ba_propagate_mark(rt, src: Ref<ByteArray>, dst: Obj<ByteArray>) -> Obj<ByteArray> {
        Ok(dst.propagate_mark(src))
    }
}
crate::prim! {
    /// `FloatArray.markLinear`.
    pub(crate) fn fa_mark_linear(rt, a: Obj<FloatArray>) -> Obj<FloatArray> {
        Ok(a.mark_linear())
    }
}
crate::prim! {
    /// `FloatArray.propagateMark (src : @& FloatArray) (dst)`.
    pub(crate) fn fa_propagate_mark(rt, src: Ref<FloatArray>, dst: Obj<FloatArray>) -> Obj<FloatArray> {
        Ok(dst.propagate_mark(src))
    }
}
crate::prim! {
    /// `FloatArray.emptyWithCapacity (c : @& Nat)`.
    pub(crate) fn fa_empty(rt, c: Ref) -> Obj<FloatArray> {
        Ok(Obj::<FloatArray>::empty_with_capacity(c.index().min(1 << 27)))
    }
}
pub(crate) fn fa_mk_val(a: Obj<Array<Any>>) -> R<Obj<FloatArray>> {
    let a = a.downcast_elements::<Float>().map_err(crate::interp::Trap)?;
    let v: Vec<f64> = a.borrow().iter().map(|x| x.value()).collect();
    Ok(Obj::of_slice(&v))
}
pub(crate) fn fa_data_val(a: Obj<FloatArray>) -> Obj<Array<Float>> {
    Obj::array_of(a.borrow().as_slice().iter().map(|&x| Obj::<Float>::boxed(x)))
}
crate::prim! {
    /// `FloatArray.mk` consumes an `Array Float`.
    pub(crate) fn fa_mk(rt, a: Obj<Array<Any>>) -> Obj<FloatArray> { fa_mk_val(a) }
}
crate::prim! {
    /// `FloatArray.data` consumes the float array.
    pub(crate) fn fa_data(rt, a: Obj<FloatArray>) -> Obj<Array<Float>> { Ok(fa_data_val(a)) }
}
crate::prim! {
    pub(crate) fn fa_size(rt, a: Ref<FloatArray>) -> Obj<Nat> {
        Ok(Obj::small(a.len()))
    }
}
/// Element `i` of `a`, or `0` out of bounds (printing stock's OOB message when `report`).
fn get_float<H: Host>(rt: &mut Rt<H>, a: Ref<FloatArray>, i: Ref, report: bool) -> R<f64> {
    if let Some(&v) = a.as_slice().get(i.index()) {
        Ok(v)
    } else {
        if report {
            super::io::eprintln(rt, BA_OUT_OF_BOUNDS)?;
        }
        Ok(0.0)
    }
}
crate::prim! {
    /// `FloatArray.get! (a : @& FloatArray) (i : @& Nat)`.
    pub(crate) fn fa_get(rt, a: Ref<FloatArray>, i: Ref) -> f64 {
        get_float(rt, a, i, true)
    }
}
crate::prim! {
    /// `FloatArray.get (a : @& FloatArray) (i : @& Nat) (h)`.
    pub(crate) fn fa_fget(rt, a: Ref<FloatArray>, i: Ref, _h: Erased) -> f64 {
        get_float(rt, a, i, false)
    }
}
crate::prim! {
    pub(crate) fn fa_uget(rt, a: Ref<FloatArray>, i: usize, _h: Erased) -> f64 {
        Ok(a.as_slice()[i])
    }
}
crate::prim! {
    pub(crate) fn fa_push(rt, a: Obj<FloatArray>, x: f64) -> Obj<FloatArray> {
        Ok(a.push(x))
    }
}
/// `a` with element `i` replaced by `x` (`a` consumed), or as it is out of bounds.
fn set_float<H: Host>(rt: &mut Rt<H>, a: Obj<FloatArray>, i: Ref, x: f64, report: bool) -> R<Obj<FloatArray>> {
    let idx = i.index();
    if report && idx >= a.borrow().len() {
        super::io::eprintln(rt, BA_OUT_OF_BOUNDS)?;
    }
    Ok(a.set(idx, x))
}
crate::prim! {
    /// `FloatArray.set! (a) (i : @& Nat) (x)`.
    pub(crate) fn fa_set(rt, a: Obj<FloatArray>, i: Ref, x: f64) -> Obj<FloatArray> {
        set_float(rt, a, i, x, true)
    }
}
crate::prim! {
    /// `FloatArray.set (a) (i : @& Nat) (x) (h)`.
    pub(crate) fn fa_fset(rt, a: Obj<FloatArray>, i: Ref, x: f64, _h: Erased) -> Obj<FloatArray> {
        set_float(rt, a, i, x, false)
    }
}
crate::prim! {
    pub(crate) fn fa_uset(rt, a: Obj<FloatArray>, i: usize, x: f64, _h: Erased) -> Obj<FloatArray> {
        Ok(a.set(i, x))
    }
}

/// `lean_utf8_n_strlen`: count UTF-8 scalar values in `bytes`.
pub(crate) fn utf8_n_strlen_val(bytes: &[u8]) -> usize {
    bytes.iter().filter(|&&b| (b & 0xc0) != 0x80).count()
}
/// `lean_mk_string_from_bytes_unchecked`: valid UTF-8 bytes with computed char count.
pub(crate) fn mk_string_from_bytes_unchecked_val(bytes: &[u8]) -> Obj<Str> {
    Obj::<Str>::from_bytes_unchecked(bytes, utf8_n_strlen_val(bytes))
}
/// `lean_mk_string_unchecked`: valid UTF-8 bytes with caller-supplied char count.
pub(crate) fn mk_string_unchecked_val(bytes: &[u8], len_chars: usize) -> Obj<Str> {
    Obj::<Str>::from_bytes_unchecked(bytes, len_chars)
}
/// `lean_mk_ascii_string_unchecked`: ASCII bytes (`len_chars == bytes.len()`).
pub(crate) fn mk_ascii_string_unchecked_val(bytes: &[u8]) -> Obj<Str> {
    Obj::<Str>::from_bytes_unchecked(bytes, bytes.len())
}
/// `lean_string_mk`: consumes `List Char`.
pub(crate) fn string_mk_val(l: Obj<List<Any>>) -> Obj<Str> { string_of_list(l) }
/// `lean_string_utf8_get`.
pub(crate) fn string_utf8_get_val(s: Ref<Str>, i: Ref) -> u32 { get(s, i).unwrap() }
/// `lean_string_utf8_get_fast_cold`: decode multi-byte UTF-8 sequence at `i` in `bytes`.
pub(crate) fn string_utf8_get_fast_cold_val(bytes: &[u8], i: usize, _c: u8) -> u32 {
    get_at(bytes, i).unwrap_or(DEFAULT_CHAR)
}
/// `lean_string_utf8_next`.
pub(crate) fn string_utf8_next_val(s: Ref<Str>, p: Ref<Nat>) -> Obj<Nat> { next(s, p).unwrap() }
/// `lean_string_utf8_next_fast_cold`: advance byte offset `i` by UTF-8 lead byte `c`'s width.
pub(crate) fn string_utf8_next_fast_cold_val(i: usize, c: u8) -> Obj<Nat> {
    let k = if c & 0xe0 == 0xc0 { 2 } else if c & 0xf0 == 0xe0 { 3 } else if c & 0xf8 == 0xf0 { 4 } else { 1 };
    Obj::<Nat>::of_u64(i as u64 + k)
}
/// `lean_string_utf8_set`.
pub(crate) fn string_utf8_set_val(s: Obj<Str>, p: Ref, c: u32) -> Obj<Str> { set(s, p, c).unwrap() }
/// `lean_byte_array_push`.
pub(crate) fn ba_push_val(b: Obj<ByteArray>, v: u8) -> Obj<ByteArray> { b.push(v) }
/// `lean_float_array_push`.
pub(crate) fn fa_push_val(a: Obj<FloatArray>, x: f64) -> Obj<FloatArray> { a.push(x) }

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_array_shrink_and_le_roundtrip() {
        let mut b = Obj::<ByteArray>::of_slice(&vec![0xabu8; 16]);
        assert_eq!(b.borrow().len(), 16);
        b.make_mut()[2..4].copy_from_slice(&0x1234u16.to_le_bytes());
        b.make_mut()[4..8].copy_from_slice(&0x89ab_cdefu32.to_le_bytes());
        b.make_mut()[8..16].copy_from_slice(&0x0123_4567_89ab_cdefu64.to_le_bytes());
        assert_eq!(u16::from_le_bytes(b.borrow().as_slice()[2..4].try_into().unwrap()), 0x1234);
        assert_eq!(u32::from_le_bytes(b.borrow().as_slice()[4..8].try_into().unwrap()), 0x89ab_cdef);
        assert_eq!(u64::from_le_bytes(b.borrow().as_slice()[8..16].try_into().unwrap()), 0x0123_4567_89ab_cdef);

        // Exclusive shrink keeps prefix in place; shared shrink copies prefix.
        let shared = b.clone();
        let shrunk_shared = b.shrink(8);
        assert_eq!(shrunk_shared.borrow().len(), 8);
        assert_eq!(shared.borrow().len(), 16);
        let shrunk_excl = shrunk_shared.shrink(4);
        assert_eq!(shrunk_excl.borrow().len(), 4);
        assert_eq!(&shrunk_excl.borrow().as_slice()[2..4], &0x1234u16.to_le_bytes());
        assert_eq!(shrunk_excl.shrink(99).borrow().len(), 4);
    }
}
