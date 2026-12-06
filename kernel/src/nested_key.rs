//! Equality of nested occurrences as auxiliary keys: Lean's structural `Expr`
//! equality, with universe levels compared by their structure, not by handle.
use crate::{arena::Arena, expr_ast::Node, level_ast::Univ};

/// Lean's `Level` equality: the same constructor, the same parameter name, and
/// children compared the same way. No normalization: `max u v` and `max v u`
/// differ.
pub(crate) fn same_level(levels: &Arena<Univ>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (&levels[a as usize], &levels[b as usize]) {
        (Univ::Zero, Univ::Zero) => true,
        (Univ::Param(p), Univ::Param(q)) => p == q,
        (Univ::Succ(x), Univ::Succ(y)) => same_level(levels, *x, *y),
        (Univ::Max(x, y), Univ::Max(u, v)) | (Univ::IMax(x, y), Univ::IMax(u, v)) => {
            same_level(levels, *x, *u) && same_level(levels, *y, *v)
        }
        _ => false,
    }
}

/// Pointwise `same_level` on two universe argument lists.
pub(crate) fn same_levels(levels: &Arena<Univ>, a: &[u32], b: &[u32]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < a.len() {
        if !same_level(levels, a[i], b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Lean's structural `Expr` equality on `a` and `b`, with `same_level` on the
/// levels of sorts and constants.
pub(crate) fn same_key(nodes: &Arena<Node>, levels: &Arena<Univ>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    match (&nodes[a as usize], &nodes[b as usize]) {
        (Node::App(x, y), Node::App(u, v))
        | (Node::Lam(x, y), Node::Lam(u, v))
        | (Node::Pi(x, y), Node::Pi(u, v)) => {
            same_key(nodes, levels, *x, *u) && same_key(nodes, levels, *y, *v)
        }
        (Node::Let(x, y, z), Node::Let(u, v, w)) => {
            same_key(nodes, levels, *x, *u)
                && same_key(nodes, levels, *y, *v)
                && same_key(nodes, levels, *z, *w)
        }
        (Node::Proj(n, i, x), Node::Proj(m, j, y)) => {
            n == m && i == j && same_key(nodes, levels, *x, *y)
        }
        (Node::Sort(x), Node::Sort(y)) => same_level(levels, *x, *y),
        (Node::Const(n, x), Node::Const(m, y)) => {
            n == m && same_levels(levels, x.as_slice(), y.as_slice())
        }
        (left, right) => crate::verified_node_eq::same(left, right),
    }
}
