//! Expression constructors.
use num_bigint::BigUint;
use std::sync::Arc;
#[path = "universe_args.rs"]
pub mod universe_args;
pub use universe_args::UniverseArgs;

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum Node {
    Bound(u32),
    Free(u32),
    Sort(u32),
    Const(u32, UniverseArgs),
    App(u32, u32),
    Lam(u32, u32),
    Pi(u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
    Nat(Arc<BigUint>),
    Str(Arc<String>),
    ByteArray(Arc<Vec<u8>>),
}
