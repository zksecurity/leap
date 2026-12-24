//! Lean patch releases supported by this build, compiled from `leap/lean-meta/lean-patches.tsv`.
//!
//! One leap binary serves all patch releases of its `X.Y` line: the base version (`PATCHES[0]`, matching
//! `leap/lean-meta/lean-toolchain`) is used for leap's own internal `.leap` artifact sections, while the active
//! patch selected at process startup drives `Lean.version.patch`, `Lean.githash`, `Lean.openSSLVersion`, external
//! `.olean` headers, and per-patch caches.
#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

/// One Lean patch release's runtime identity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeanPatch {
    pub version: &'static str,
    pub patch: u64,
    pub githash: &'static str,
    pub openssl_version: u64,
}

include!(concat!(env!("OUT_DIR"), "/lean_patches.rs"));

/// Index into [`PATCHES`] of the process's active Lean patch. Defaults to `0` (the base version from
/// `lean-toolchain`); user-facing entrypoints (`cli::main`, `cli::lake_main`, `cli::lean_main`, LSP) set it
/// explicitly from the workspace's `lean-toolchain` (or [`newest`] when none is present).
static ACTIVE: AtomicUsize = AtomicUsize::new(0);

/// The base Lean patch (`lean-toolchain`), used for shared internal `.leap` sections and the bundled core set.
pub const fn base() -> &'static LeanPatch {
    &PATCHES[0]
}

/// The newest Lean patch listed in `lean-patches.tsv`, used as the default when no project `lean-toolchain` is set.
pub const fn newest() -> &'static LeanPatch {
    &PATCHES[PATCHES.len() - 1]
}

/// The active Lean patch for this process.
#[inline]
pub fn active() -> &'static LeanPatch {
    &PATCHES[ACTIVE.load(Ordering::Acquire)]
}

/// Look up a supported patch by its `X.Y.Z` version string.
pub fn find(version: &str) -> Option<&'static LeanPatch> {
    PATCHES.iter().find(|p| p.version == version)
}

/// Look up the index of a supported patch by its `X.Y.Z` version string.
pub fn index_of(version: &str) -> Option<usize> {
    PATCHES.iter().position(|p| p.version == version)
}

/// Select the active Lean patch by `X.Y.Z` version string. Returns the selected patch, or `Err` naming the
/// supported patches when `version` is not listed.
pub fn set_active_version(version: &str) -> Result<&'static LeanPatch, String> {
    let idx = index_of(version)
        .ok_or_else(|| format!("unsupported Lean version `{version}` (this leap serves Lean {})", supported_list()))?;
    ACTIVE.store(idx, Ordering::Release);
    Ok(&PATCHES[idx])
}

/// Select the newest listed patch as active.
pub fn set_active_newest() -> &'static LeanPatch {
    let idx = PATCHES.len() - 1;
    ACTIVE.store(idx, Ordering::Release);
    &PATCHES[idx]
}

/// Select the base patch as active.
pub fn set_active_base() -> &'static LeanPatch {
    ACTIVE.store(0, Ordering::Release);
    &PATCHES[0]
}

/// Comma-separated list of supported Lean versions (e.g. `"4.37.0, 4.37.1"`).
pub fn supported_list() -> String {
    PATCHES.iter().map(|p| p.version).collect::<Vec<_>>().join(", ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn patches_table_is_well_formed() {
        assert!(!PATCHES.is_empty());
        assert_eq!(base().version, env!("LEAN_VERSION"));
        assert_eq!(base().githash, env!("LEAN_GITHASH"));
        assert_eq!(find(base().version), Some(base()));
        assert_eq!(find(newest().version), Some(newest()));
        assert!(find("4.99.99").is_none());
        assert!(set_active_version("4.99.99").is_err());
        assert!(supported_list().contains(base().version));
        assert!(supported_list().contains(newest().version));
    }
}
