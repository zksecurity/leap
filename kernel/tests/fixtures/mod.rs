//! Each test binary shares one generated directory and loads each input on first use.
mod inputs;
pub(crate) use inputs::{ROOT, text};

/// Name numbers depend on the order in which the exporter visits dependencies.
pub(crate) fn name_id(source: &str, name: &str) -> u32 {
    name.split('.').fold(0, |parent, part| {
        let suffix = format!(r#","str":{{"pre":{parent},"str":"{part}"}}}}"#);
        source.lines().find_map(|line| {
            line.strip_prefix(r#"{"in":"#)?.strip_suffix(&suffix)?.parse().ok()
        }).unwrap_or_else(|| panic!("missing export name {name}"))
    })
}
