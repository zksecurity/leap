//! Lean 4.35's runtime for leap: the object model, compacted `.olean`/`.ir` images, and an interpreter
//! of the IR stock Lean compiles meta code to (see `leap/META.md`).

/// The host's target triple: what `System.Platform.getTarget` reports.
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
pub const TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";
#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
pub const TARGET_TRIPLE: &str = "aarch64-unknown-linux-gnu";
/// Read from stock `leanprover/lean4:v4.37.0` (`darwin_aarch64`) `System.Platform.target`.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub const TARGET_TRIPLE: &str = "arm64-apple-darwin24.6.0";

/// The LLVM target triple that `lean-native` compiles native code for.
#[cfg(not(target_os = "macos"))]
pub const NATIVE_TRIPLE: &str = TARGET_TRIPLE;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub const NATIVE_TRIPLE: &str = "arm64-apple-macosx14.0";

pub mod calls;
pub mod capi;
pub(crate) mod capi_impl;
pub mod containers;
pub mod externs;
pub mod interp;
pub mod load;
pub mod ir;
pub mod name;
pub mod native;
pub mod learned;
pub mod prepared;
pub mod images;
pub mod inline;
pub mod layout;
pub mod obj;
pub mod overrides;
pub mod ownership;
pub mod patches;
pub mod prog;
pub mod prims;
pub mod region;
pub(crate) mod segv;
pub mod tasks;
pub mod typed;
pub mod view;
pub mod views;
pub mod verified;
