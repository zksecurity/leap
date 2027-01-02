//! Which Lean version a toolchain's name asks for. Shared by `leap-elab` and the version-free front (`leap-launch`), so that the release that the
//! front starts takes the name as the front did.
#![forbid(unsafe_code)]

/// The exit status of `leap toolchain install VERSION` when leap has no release for the version, apart from a failure to install one.
pub(crate) const NO_RELEASE: i32 = 3;

/// The version that `toolchain` names, the text of a `lean-toolchain` or the value of `ELAN_TOOLCHAIN`: `4.37.0` of `leanprover/lean4:v4.37.0`,
/// `v4.37.0` or `4.37.0-leap`, none of a name without a number, of a path or of another origin's toolchain.
pub(crate) fn named(toolchain: &str) -> Option<&str> {
    let toolchain = toolchain.trim();
    let version = match toolchain.split_once(':') {
        Some(("leanprover/lean4", version)) => version,
        Some(_) => return None,
        None => toolchain,
    };
    let version = version.strip_prefix('v').unwrap_or(version);
    let version = version.strip_suffix("-leap").unwrap_or(version);
    // It becomes a directory's name and an argument.
    let (numbers, label) = version.split_once('-').map_or((version, None), |(numbers, label)| (numbers, Some(label)));
    let is_label = |label: &str| !label.is_empty() && label.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-' | b'_'));
    let is_version = numbers.contains('.') && numbers.split('.').all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())) && label.is_none_or(is_label);
    (is_version && version.len() <= 64 && !version.contains("..")).then_some(version)
}

#[cfg(test)]
mod tests {
    use super::named;

    #[test]
    fn versions_of_toolchain_names() {
        for name in ["leanprover/lean4:v4.36.0\r", "leanprover/lean4:4.36.0", "v4.36.0", " 4.36.0 ", "4.36.0-leap", "v4.36.0-leap", "leanprover/lean4:v4.36.0-leap"] {
            assert_eq!(named(name), Some("4.36.0"), "{name:?}");
        }
        assert_eq!(named("leanprover/lean4:v4.36.0-rc1"), Some("4.36.0-rc1"));
        for name in ["", "leap", "leap-v0.1.1", "leap:4.36.0", "stable", "leanprover/lean4:nightly-2026-01-01", "other/lean4:v4.36.0", "/opt/lean/v4.36.0", "../4.36.0", "4.36.0/../../x", "4.36.0\\..\\x", "4.36.0-..", "4.36.", "4.36.0-", "4", "4.36.0 -x"] {
            assert_eq!(named(name), None, "{name:?}");
        }
    }
}
