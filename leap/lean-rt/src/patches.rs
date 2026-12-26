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

/// Sentinel meaning [`ACTIVE`] has not been read or set yet.
const UNSET: usize = usize::MAX;

/// Index into [`PATCHES`] of the process's active Lean patch. Set once before the first read of [`active`];
/// once fixed (either explicitly by [`set_active_version`] or implicitly by a first read latching to `0` in unit
/// tests), changing to a different patch is an error.
static ACTIVE: AtomicUsize = AtomicUsize::new(UNSET);

/// The base Lean patch (`lean-toolchain`), used for shared internal `.leap` sections and the bundled core set.
pub const fn base() -> &'static LeanPatch {
    &PATCHES[0]
}

/// The newest Lean patch listed in `lean-patches.tsv`, used as the default when no project `lean-toolchain` is set.
pub const fn newest() -> &'static LeanPatch {
    &PATCHES[PATCHES.len() - 1]
}

/// Read the active patch from `slot`, latching an unset slot to `0` (`base`). The fallback latch exists for
/// unit tests that call into the runtime directly without CLI startup; production commands must fix the patch
/// via [`set_active_version`] before the first read.
#[inline]
fn load_or_latch(slot: &AtomicUsize) -> &'static LeanPatch {
    let i = slot.load(Ordering::Acquire);
    if i != UNSET {
        return &PATCHES[i];
    }
    let actual = match slot.compare_exchange(UNSET, 0, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => 0,
        Err(existing) => existing,
    };
    &PATCHES[actual]
}

/// Fix `slot` to `version`, succeeding if unset or already fixed to the same patch, and failing if `version` is
/// unsupported or `slot` was already fixed (set or read) as a different patch.
fn latch_version(slot: &AtomicUsize, version: &str) -> Result<&'static LeanPatch, String> {
    let idx = index_of(version)
        .ok_or_else(|| format!("unsupported Lean version `{version}` (this leap serves Lean {})", supported_list()))?;
    match slot.compare_exchange(UNSET, idx, Ordering::AcqRel, Ordering::Acquire) {
        Ok(_) => Ok(&PATCHES[idx]),
        Err(existing) if existing == idx => Ok(&PATCHES[existing]),
        Err(existing) => Err(format!(
            "cannot change active Lean patch version from `{}` to `{version}` after it was already fixed",
            PATCHES[existing].version
        )),
    }
}

/// The active Lean patch for this process.
#[inline]
pub fn active() -> &'static LeanPatch {
    load_or_latch(&ACTIVE)
}

/// Look up a supported patch by its `X.Y.Z` version string.
pub fn find(version: &str) -> Option<&'static LeanPatch> {
    PATCHES.iter().find(|p| p.version == version)
}

/// Look up the index of a supported patch by its `X.Y.Z` version string.
pub fn index_of(version: &str) -> Option<usize> {
    PATCHES.iter().position(|p| p.version == version)
}

/// Select the active Lean patch by `X.Y.Z` version string. Returns the selected patch, or `Err` if `version` is
/// not listed or if a different patch was already fixed (set or read) in this process.
pub fn set_active_version(version: &str) -> Result<&'static LeanPatch, String> {
    latch_version(&ACTIVE, version)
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
        assert!(supported_list().contains(base().version));
        assert!(supported_list().contains(newest().version));

        let slot = AtomicUsize::new(UNSET);
        assert!(latch_version(&slot, "4.99.99").is_err());
        assert_eq!(latch_version(&slot, newest().version).unwrap(), newest());
        assert_eq!(latch_version(&slot, newest().version).unwrap(), newest());
        assert_eq!(load_or_latch(&slot), newest());
        if base().version != newest().version {
            assert!(latch_version(&slot, base().version).is_err());
            let read_first = AtomicUsize::new(UNSET);
            assert_eq!(load_or_latch(&read_first), base());
            assert_eq!(latch_version(&read_first, base().version).unwrap(), base());
            assert!(latch_version(&read_first, newest().version).is_err());
        }
    }
}
