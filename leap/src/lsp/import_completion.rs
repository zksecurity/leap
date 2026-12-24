//! Header import completion ported from `Lean.Lsp.ImportCompletion`
//! (`Lean/Server/Completion/ImportCompletion.lean`, `Lean/Server/FileWorker.lean:699-715`).
//!
//! Parses the file header with leap's standalone `Parser.parseHeader` grammar
//! (`crate::parse::module::with_parsed_raw_header`) so completion works both when the header
//! parses cleanly and while typing a partial or unknown import (where `LspSession::enter` fails).
//!
//! Available modules are collected directly from `src_search_path` and Lake's known workspace
//! modules (skipping dot-prefixed entries and a top-level `lakefile.lean`) rather than spawning
//! `lake available-imports`, and refreshed when older than 10 seconds.
#![forbid(unsafe_code)]
use crate::lsp::file_map::FileMap;
use crate::lsp::protocol::Position;
use crate::name::{Name, Names, Part};
use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
use crate::parse::module::with_parsed_raw_header;
use crate::parse::stx::{Info, Stx};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::Path;
use std::time::{Duration, Instant};

/// Refresh cadence for available imports (`FileWorker.lean:700`: 10_000 ms).
const AVAILABLE_IMPORTS_REFRESH: Duration = Duration::from_secs(10);

fn stx_pos(s: &Stx) -> Option<usize> {
    s.head_info().and_then(Info::pos).map(|p| p as usize)
}

fn stx_tail_pos(s: &Stx) -> Option<usize> {
    s.tail_info().and_then(Info::end).map(|p| p as usize)
}

fn header_imports_slice(header: &Stx) -> Option<&[Stx]> {
    let args = header.args();
    if args.len() < 3 {
        return None;
    }
    Some(args[2].args())
}

/// Port of `Lean.Lsp.ImportCompletion.isImportCompletionRequest`.
fn is_import_completion_request(header: &Stx, completion_pos: usize) -> bool {
    let header_start = stx_pos(header).unwrap_or(0);
    let header_end = stx_tail_pos(header).unwrap_or(header_start);
    completion_pos <= header_end.saturating_add(2)
}

/// Port of `Lean.Lsp.ImportCompletion.isImportNameCompletionRequest`.
fn is_import_name_completion_request(header: &Stx, completion_pos: usize) -> bool {
    let Some(imports) = header_imports_slice(header) else {
        return false;
    };
    imports.iter().any(|imp| {
        let ia = imp.args();
        let Some(import_cmd) = ia.get(2) else { return false };
        let all_tk = ia.get(3).and_then(|a| a.args().first());
        let import_id = ia.get(4);
        let is_missing = matches!(import_id, Some(Stx::Missing) | None);
        let keywords_tail = all_tk.and_then(stx_tail_pos).or_else(|| stx_tail_pos(import_cmd));
        is_missing && keywords_tail.is_some_and(|tail| completion_pos == tail.saturating_add(1))
    })
}

/// Port of `Lean.Lsp.ImportCompletion.isImportCmdCompletionRequest`.
fn is_import_cmd_completion_request(header: &Stx, completion_pos: usize) -> bool {
    let Some(imports) = header_imports_slice(header) else {
        return false;
    };
    !imports.iter().any(|imp| {
        imp.args().iter().any(|arg| {
            stx_pos(arg)
                .zip(stx_tail_pos(arg))
                .is_some_and(|(p, e)| p <= completion_pos && completion_pos <= e)
        })
    })
}

/// Format a single `Name` string component matching Lean's `Name.toString` (`«...»` when needed).
fn format_name_component(s: &str, out: &mut String) {
    let mut chars = s.chars();
    let plain = chars.next().is_some_and(is_id_first) && chars.all(is_id_rest);
    if plain || s.contains(ID_END_ESCAPE) {
        out.push_str(s);
    } else {
        out.push(ID_BEGIN_ESCAPE);
        out.push_str(s);
        out.push(ID_END_ESCAPE);
    }
}

fn format_components(parts: &[String]) -> String {
    let mut out = String::new();
    for (i, part) in parts.iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        format_name_component(part, &mut out);
    }
    out
}

fn name_to_components(names: &Names, n: Name) -> Vec<String> {
    names
        .parts(n)
        .into_iter()
        .map(|p| match p {
            Part::Str(sym) => names.sym_str(sym).to_owned(),
            Part::Num(k) => k.to_string(),
        })
        .collect()
}

/// Split a module name string (which may contain `«...»`-escaped components, e.g. from Lake's
/// `Plan`) into raw component strings matching `Lean.Name` components.
fn split_module_name(s: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut cur = String::new();
    let mut escaped = false;
    for c in s.chars() {
        if escaped {
            if c == ID_END_ESCAPE {
                escaped = false;
            } else {
                cur.push(c);
            }
        } else if c == ID_BEGIN_ESCAPE {
            escaped = true;
        } else if c == '.' {
            if !cur.is_empty() {
                parts.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(c);
        }
    }
    if !cur.is_empty() {
        parts.push(cur);
    }
    parts
}

/// Port of `Lean.Lsp.ImportCompletion.computePartialImportCompletions`.
fn compute_partial_import_completions(
    names: &Names,
    header: &Stx,
    completion_pos: usize,
    available: &[Vec<String>],
) -> Vec<String> {
    let Some(imports) = header_imports_slice(header) else {
        return Vec::new();
    };
    let target: Option<(Vec<String>, String)> = imports.iter().find_map(|imp| {
        let ia = imp.args();
        let Stx::Ident(_, _, id_name, _) = ia.get(4)? else {
            return None;
        };
        let trailing_dot_tk = ia.get(5).and_then(|opt| opt.args().first());
        match trailing_dot_tk {
            None => {
                let tail_pos = stx_tail_pos(&ia[4])?;
                if tail_pos != completion_pos {
                    return None;
                }
                let Part::Str(last_sym) = names.part(*id_name) else {
                    return None;
                };
                let prefix_parts = name_to_components(names, names.prefix(*id_name));
                let mut incomplete = String::new();
                format_name_component(names.sym_str(last_sym), &mut incomplete);
                Some((prefix_parts, incomplete))
            }
            Some(dot_tk) => {
                let tail_pos = stx_tail_pos(dot_tk)?;
                if tail_pos != completion_pos {
                    return None;
                }
                Some((name_to_components(names, *id_name), String::new()))
            }
        }
    });
    let Some((complete_prefix, incomplete_suffix)) = target else {
        return Vec::new();
    };
    let mut matches: Vec<&[String]> = available
        .iter()
        .filter_map(|parts| {
            let rest = parts.strip_prefix(complete_prefix.as_slice())?;
            if rest.is_empty() {
                return None;
            }
            let formatted = format_components(rest);
            formatted.starts_with(&incomplete_suffix).then_some(rest)
        })
        .collect();
    matches.sort();
    matches.into_iter().map(format_components).collect()
}

fn walk_lean_modules(dir: &Path, prefix: &mut Vec<String>, depth: usize, out: &mut BTreeSet<Vec<String>>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(file_name) = entry.file_name().to_str().map(str::to_owned) else { continue };
        if file_name.starts_with('.') {
            continue;
        }
        if path.is_dir() {
            prefix.push(file_name);
            walk_lean_modules(&path, prefix, depth + 1, out);
            prefix.pop();
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            if depth == 0 && file_name == "lakefile.lean" {
                continue;
            }
            if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                let mut parts = prefix.clone();
                parts.push(stem.to_owned());
                out.insert(parts);
            }
        }
    }
}

/// Collect available importable module names (as `Name` component vectors) from `src_search_path`
/// and `workspace_modules`, ordered lexicographically by component (matching `Name.quickLt`).
pub(super) fn collect_available_imports(src_search_path: &str, workspace_modules: &[String]) -> Vec<Vec<String>> {
    let mut modules: BTreeSet<Vec<String>> = BTreeSet::new();
    for m in workspace_modules {
        let parts = split_module_name(m);
        if !parts.is_empty() {
            modules.insert(parts);
        }
    }
    let mut prefix = Vec::new();
    for dir in std::env::split_paths(src_search_path) {
        if dir.is_dir() {
            walk_lean_modules(&dir, &mut prefix, 0, &mut modules);
        }
    }
    modules.into_iter().collect()
}

/// Cached available imports and header completion entry point for a file worker.
pub(super) struct ImportCompleter {
    src_search_path: String,
    workspace_modules: Vec<String>,
    available: Option<(Instant, Vec<Vec<String>>)>,
}

impl ImportCompleter {
    pub(super) fn new(src_search_path: String, workspace_modules: Vec<String>) -> Self {
        Self { src_search_path, workspace_modules, available: None }
    }

    fn available_at(&mut self, now: Instant) -> &[Vec<String>] {
        let stale = self
            .available
            .as_ref()
            .is_none_or(|(ts, _)| now.saturating_duration_since(*ts) >= AVAILABLE_IMPORTS_REFRESH);
        if stale {
            let fresh = collect_available_imports(&self.src_search_path, &self.workspace_modules);
            self.available = Some((now, fresh));
        }
        &self.available.as_ref().expect("populated above").1
    }

    /// If `params_json` is a `textDocument/completion` request inside the file header, return
    /// its `CompletionList` JSON value (matching `Lean.Lsp.ImportCompletion.find`).
    pub(super) fn try_complete(&mut self, uri: &str, file_map: &FileMap, params_json: &str) -> Option<Value> {
        let val: Value = serde_json::from_str(params_json).ok()?;
        let pos: Position = serde_json::from_value(val.get("position")?.clone()).ok()?;
        let completion_pos = file_map.lsp_to_utf8(pos);
        let now = Instant::now();
        with_parsed_raw_header(file_map.text(), |names, header| {
            if !is_import_completion_request(header, completion_pos) {
                return None;
            }
            let data = json!([uri, pos.line, pos.character]);
            let available = self.available_at(now);
            let items: Vec<Value> = if is_import_name_completion_request(header, completion_pos) {
                available
                    .iter()
                    .map(|parts| json!({ "label": format_components(parts), "data": data }))
                    .collect()
            } else if is_import_cmd_completion_request(header, completion_pos) {
                available
                    .iter()
                    .map(|parts| json!({ "label": format!("import {}", format_components(parts)), "data": data }))
                    .collect()
            } else {
                compute_partial_import_completions(names, header, completion_pos, available)
                    .into_iter()
                    .map(|m| json!({ "label": m, "data": data }))
                    .collect()
            };
            Some(json!({ "isIncomplete": false, "items": items }))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_available() -> Vec<Vec<String>> {
        [
            "Init",
            "Init.Data.List",
            "Init.Data.List.Basic",
            "Init.Data.List.Lemmas",
            "Init.Data.Nat",
            "Std.Data.HashMap",
        ]
        .into_iter()
        .map(split_module_name)
        .collect()
    }

    fn complete_at(src: &str, line: u32, character: u32) -> Option<Vec<String>> {
        let mut completer = ImportCompleter {
            src_search_path: String::new(),
            workspace_modules: Vec::new(),
            available: Some((Instant::now(), sample_available())),
        };
        let fm = FileMap::new(src);
        let params = json!({ "position": { "line": line, "character": character } }).to_string();
        let res = completer.try_complete("file:///Test.lean", &fm, &params)?;
        assert_eq!(res["isIncomplete"], false);
        let labels = res["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|it| {
                assert_eq!(it["data"], json!(["file:///Test.lean", line, character]));
                it["label"].as_str().unwrap().to_owned()
            })
            .collect();
        Some(labels)
    }

    #[test]
    fn partial_import_completion() {
        let src = "import Init.Data.Li\ndef x := 1\n";
        assert_eq!(
            complete_at(src, 0, 19),
            Some(vec!["List".into(), "List.Basic".into(), "List.Lemmas".into()])
        );
    }

    #[test]
    fn trailing_dot_import_completion() {
        let src = "module\npublic meta import all Init.Data.\ndef x := 1\n";
        assert_eq!(
            complete_at(src, 1, 33),
            Some(vec!["List".into(), "List.Basic".into(), "List.Lemmas".into(), "Nat".into()])
        );
    }

    #[test]
    fn import_name_completion_after_space() {
        let src = "import Init\nimport \ndef x := 1\n";
        let expected: Vec<String> = sample_available().iter().map(|p| format_components(p)).collect();
        assert_eq!(complete_at(src, 1, 7), Some(expected));
    }

    #[test]
    fn import_name_completion_uses_header_token_table() {
        let expected: Vec<String> = sample_available().iter().map(|p| format_components(p)).collect();
        let expected_cmd: Vec<String> = expected.iter().map(|m| format!("import {m}")).collect();
        // `def` and `fun` are builtin header tokens, so `import def` / `import \nfun` leave the
        // module ident missing (triggering import-name completion after `import `).
        assert_eq!(complete_at("import def\n", 0, 7), Some(expected.clone()));
        assert_eq!(complete_at("import \nfun x => x\n", 0, 7), Some(expected));
        // `lemma` is not a builtin header token: stock parses `import \nlemma` as importing `lemma`,
        // so position 7 lies in free space between `import` and `lemma` (import-cmd completion).
        assert_eq!(complete_at("import \nlemma foo := 1\n", 0, 7), Some(expected_cmd));
    }

    #[test]
    fn import_cmd_completion_on_blank_header_line() {
        let src = "import Init\n\ndef x := 1\n";
        let expected: Vec<String> = sample_available()
            .iter()
            .map(|p| format!("import {}", format_components(p)))
            .collect();
        assert_eq!(complete_at(src, 1, 0), Some(expected));
    }

    #[test]
    fn body_position_returns_none() {
        let src = "import Init\n\n\ndef x := Nat.ad\n";
        assert_eq!(complete_at(src, 3, 15), None);
    }

    #[test]
    fn escapes_non_identifier_module_components() {
        assert_eq!(format_components(&["my-lib".into(), "Foo".into()]), "«my-lib».Foo");
        assert_eq!(split_module_name("«my-lib».Foo"), vec!["my-lib", "Foo"]);
    }

    #[test]
    fn refreshes_available_imports_after_ten_seconds() {
        let dir = std::env::temp_dir().join(format!("leap-imp-refresh-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("Alpha.lean"), "").unwrap();

        let mut completer = ImportCompleter::new(dir.display().to_string(), Vec::new());
        let t0 = Instant::now();
        assert_eq!(completer.available_at(t0), &[vec!["Alpha".to_owned()]]);

        std::fs::write(dir.join("Beta.lean"), "").unwrap();
        assert_eq!(
            completer.available_at(t0 + Duration::from_secs(5)),
            &[vec!["Alpha".to_owned()]]
        );
        assert_eq!(
            completer.available_at(t0 + AVAILABLE_IMPORTS_REFRESH),
            &[vec!["Alpha".to_owned()], vec!["Beta".to_owned()]]
        );
        let _ = std::fs::remove_dir_all(&dir);
    }
}
