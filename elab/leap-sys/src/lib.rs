//! The elaborator's unsafe code that is not about Lean objects (those are `lean-rt`'s), each primitive behind a safe
//! interface whose soundness its module argues: a block's `SAFETY` note says why it holds.
#![deny(unsafe_op_in_unsafe_fn)]

pub mod lent;
