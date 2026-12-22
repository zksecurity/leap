//! Immediate-node comparison independent of own AST Hash/PartialEq/Clone.
#![allow(clippy::op_ref)]
use crate::expr_ast::Node;
use num_bigint::BigUint;

#[inline(always)]
pub(crate) fn mix_hint(hash: u64, word: u64) -> u64 {
    hash.wrapping_mul(0xf1357aea2e62a9c5).wrapping_add(word)
}

pub fn fingerprint(node: &Node) -> u64 {
    match node {
        Node::Bound(i) => mix_hint(1, *i as u64),
        Node::Free(i) => mix_hint(2, *i as u64),
        Node::Sort(i) => mix_hint(3, *i as u64),
        Node::Const(name, levels) => {
            let levels = levels.as_slice();
            let mut hash = mix_hint(4, *name as u64);
            let mut i = 0usize;
            while i < levels.len() {
                hash = mix_hint(hash, levels[i] as u64);
                i += 1;
            }
            hash
        }
        Node::App(a, b) => mix_hint(mix_hint(5, *a as u64), *b as u64),
        Node::Lam(a, b) => mix_hint(mix_hint(6, *a as u64), *b as u64),
        Node::Pi(a, b) => mix_hint(mix_hint(7, *a as u64), *b as u64),
        Node::Let(a, v, b) => mix_hint(mix_hint(mix_hint(8, *a as u64), *v as u64), *b as u64),
        Node::Proj(n, i, a) => mix_hint(mix_hint(mix_hint(9, *n as u64), *i as u64), *a as u64),
        Node::Nat(n) => {
            let digits = n.to_u32_digits();
            let mut hash = 10u64;
            let mut i = 0usize;
            while i < digits.len() {
                hash = mix_hint(hash, digits[i] as u64);
                i += 1;
            }
            hash
        }
        Node::ByteArray(bs) => {
            let mut hash = 12u64;
            for &b in bs.as_slice() {
                hash = mix_hint(hash, u64::from(b));
            }
            hash
        }
        Node::Str(s) => {
            let bytes = s.as_str().as_bytes();
            let mut hash = 11u64;
            let mut i = 0usize;
            while i < bytes.len() {
                hash = mix_hint(hash, bytes[i] as u64);
                i += 1;
            }
            hash
        }
    }
}

pub fn same_indices(a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(dead_code)]
pub fn same(a: &Node, b: &Node) -> bool {
    match (a, b) {
        (Node::Bound(a), Node::Bound(b))
        | (Node::Free(a), Node::Free(b))
        | (Node::Sort(a), Node::Sort(b)) => a == b,
        (Node::Const(a, x), Node::Const(b, y)) => a == b && x.same(y),
        (Node::App(a, b), Node::App(c, d))
        | (Node::Lam(a, b), Node::Lam(c, d))
        | (Node::Pi(a, b), Node::Pi(c, d)) => a == c && b == d,
        (Node::Let(a, v, b), Node::Let(c, w, d)) => a == c && v == w && b == d,
        (Node::Proj(n, i, a), Node::Proj(m, j, b)) => n == m && i == j && a == b,
        (Node::Nat(a), Node::Nat(b)) => <BigUint as PartialEq>::eq(a, b),
        (Node::ByteArray(a), Node::ByteArray(b)) => a.as_slice() == b.as_slice(),
        (Node::Str(a), Node::Str(b)) => a.as_str() == b.as_str(),
        _ => false,
    }
}

pub fn children_before(node: &Node, length: usize) -> bool {
    match node {
        Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => (*a as usize) < length && (*b as usize) < length,
        Node::Let(a, v, b) => (*a as usize) < length && (*v as usize) < length && (*b as usize) < length,
        Node::Proj(_, _, a) => (*a as usize) < length,
        _ => true,
    }
}

#[allow(dead_code)]
pub fn clone_hint(node: &Node) -> Node {
    match node {
        Node::Bound(i) => Node::Bound(*i),
        Node::Free(i) => Node::Free(*i),
        Node::Sort(i) => Node::Sort(*i),
        Node::Const(n, levels) => Node::Const(*n, levels.clone()),
        Node::App(a, b) => Node::App(*a, *b),
        Node::Lam(a, b) => Node::Lam(*a, *b),
        Node::Pi(a, b) => Node::Pi(*a, *b),
        Node::Let(a, v, b) => Node::Let(*a, *v, *b),
        Node::Proj(n, i, a) => Node::Proj(*n, *i, *a),
        Node::Nat(n) => Node::Nat(n.clone()),
        Node::Str(s) => Node::Str(s.clone()),
        Node::ByteArray(bs) => Node::ByteArray(bs.clone()),
    }
}
