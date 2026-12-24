//! Header import completion matching stock `Lean.Lsp.ImportCompletion`.
//!
//! Runs directly in the file worker so import completion works both when the header parses cleanly
//! and while the user is mid-typing an unknown/partial import (where `LspSession::enter` fails).
#![forbid(unsafe_code)]
use crate::lsp::file_map::FileMap;
use crate::lsp::protocol::Position;
use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest, is_whitespace};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq)]
struct ImportIdent {
    text: String,
    start: usize,
    end: usize,
    trailing_dot_end: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ImportStmt {
    tokens: Vec<(usize, usize)>,
    keywords_tail_pos: usize,
    ident: Option<ImportIdent>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ParsedHeader {
    end_pos: usize,
    imports: Vec<ImportStmt>,
}

fn is_header_boundary_keyword(tok: &str) -> bool {
    matches!(
        tok,
        "import"
            | "public"
            | "private"
            | "meta"
            | "module"
            | "prelude"
            | "def"
            | "theorem"
            | "lemma"
            | "abbrev"
            | "structure"
            | "inductive"
            | "coinductive"
            | "class"
            | "instance"
            | "opaque"
            | "axiom"
            | "example"
            | "namespace"
            | "section"
            | "end"
            | "open"
            | "export"
            | "variable"
            | "universe"
            | "set_option"
            | "attribute"
            | "syntax"
            | "macro"
            | "macro_rules"
            | "elab"
            | "elab_rules"
            | "declare_syntax_cat"
            | "deriving"
            | "notation"
            | "prefix"
            | "infix"
            | "infixl"
            | "infixr"
            | "postfix"
            | "initialize"
            | "builtin_initialize"
            | "mutual"
            | "noncomputable"
            | "partial"
            | "unsafe"
            | "protected"
            | "scoped"
            | "local"
            | "run_cmd"
            | "run_meta"
    )
}

struct Scanner<'a> {
    input: &'a str,
    pos: usize,
}

impl<'a> Scanner<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, pos: 0 }
    }

    fn peek(&self) -> Option<char> {
        self.input[self.pos..].chars().next()
    }

    fn peek_at(&self, i: usize) -> Option<char> {
        self.input.get(i..)?.chars().next()
    }

    fn next_pos(&self, i: usize) -> usize {
        self.peek_at(i).map_or(self.input.len(), |c| i + c.len_utf8())
    }

    /// Skip whitespace, `--` line comments, and nested `/- ... -/` block comments
    /// (stopping before doc comments `/--` and `/-!`, which belong to the module body).
    fn skip_ws(&mut self) {
        while self.pos < self.input.len() {
            let Some(c) = self.peek() else { break };
            if is_whitespace(c) {
                self.pos = self.next_pos(self.pos);
            } else if c == '-' && self.input[self.pos..].starts_with("--") {
                self.pos += 2;
                while self.pos < self.input.len() && self.peek() != Some('\n') {
                    self.pos = self.next_pos(self.pos);
                }
            } else if c == '/' && self.input[self.pos..].starts_with("/-") {
                let after = self.pos + 2;
                if matches!(self.peek_at(after), Some('-' | '!')) {
                    break;
                }
                self.pos = after;
                let mut nesting = 1usize;
                while self.pos < self.input.len() && nesting > 0 {
                    if self.input[self.pos..].starts_with("-/") {
                        self.pos += 2;
                        nesting -= 1;
                    } else if self.input[self.pos..].starts_with("/-") {
                        self.pos += 2;
                        nesting += 1;
                    } else {
                        self.pos = self.next_pos(self.pos);
                    }
                }
            } else {
                break;
            }
        }
    }

    /// Consume exact keyword `kw` if followed by a non-identifier-rest character (or EOF),
    /// returning its `(start, end)` byte span.
    fn try_keyword(&mut self, kw: &str) -> Option<(usize, usize)> {
        let start = self.pos;
        if !self.input[start..].starts_with(kw) {
            return None;
        }
        let end = start + kw.len();
        if let Some(next) = self.peek_at(end)
            && is_id_rest(next)
        {
            return None;
        }
        self.pos = end;
        Some((start, end))
    }

    fn starts_ident_part(&self, i: usize) -> bool {
        self.peek_at(i).is_some_and(|c| is_id_first(c) || c == ID_BEGIN_ESCAPE)
    }

    /// Parse a single identifier component (plain or `«...»`), appending its decoded text to `out`.
    fn parse_ident_part(&mut self, out: &mut String) -> bool {
        let Some(c) = self.peek() else { return false };
        if c == ID_BEGIN_ESCAPE {
            self.pos = self.next_pos(self.pos);
            while let Some(ch) = self.peek() {
                self.pos = self.next_pos(self.pos);
                if ch == ID_END_ESCAPE {
                    return true;
                }
                out.push(ch);
            }
            return true;
        }
        if !is_id_first(c) {
            return false;
        }
        out.push(c);
        self.pos = self.next_pos(self.pos);
        while let Some(ch) = self.peek() {
            if is_id_rest(ch) {
                out.push(ch);
                self.pos = self.next_pos(self.pos);
            } else {
                break;
            }
        }
        true
    }

    /// Parse a module identifier with optional trailing dot (`import Init.Data.`).
    fn try_module_ident(&mut self, crossed_newline: bool) -> Option<ImportIdent> {
        let start = self.pos;
        if !self.starts_ident_part(start) {
            return None;
        }
        let mut text = String::new();
        if !self.parse_ident_part(&mut text) {
            self.pos = start;
            return None;
        }
        // When `import` has no module name yet and the next line begins another import or
        // command (`import \nimport Foo` or `import \ndef x := 1`), treat the ident as missing.
        if self.peek() != Some('.') && (crossed_newline || text == "import") && is_header_boundary_keyword(&text) {
            self.pos = start;
            return None;
        }
        let mut trailing_dot_end = None;
        while self.peek() == Some('.') {
            let after_dot = self.pos + 1;
            if self.starts_ident_part(after_dot) {
                text.push('.');
                self.pos = after_dot;
                self.parse_ident_part(&mut text);
            } else {
                trailing_dot_end = Some(after_dot);
                self.pos = after_dot;
                break;
            }
        }
        let end = trailing_dot_end.map_or(self.pos, |d| d - 1);
        Some(ImportIdent { text, start, end, trailing_dot_end })
    }
}

fn parse_header_for_completion(text: &str) -> ParsedHeader {
    let mut s = Scanner::new(text);
    let mut end_pos = 0usize;
    let mut imports = Vec::new();

    s.skip_ws();
    if let Some((_, e)) = s.try_keyword("module") {
        end_pos = e;
        s.skip_ws();
    }
    if let Some((_, e)) = s.try_keyword("prelude") {
        end_pos = e;
        s.skip_ws();
    }

    loop {
        let saved = s.pos;
        let mut tokens = Vec::new();
        if let Some(span) = s.try_keyword("public").or_else(|| s.try_keyword("private")) {
            tokens.push(span);
            s.skip_ws();
        }
        if let Some(span) = s.try_keyword("meta") {
            tokens.push(span);
            s.skip_ws();
        }
        let Some(imp_span) = s.try_keyword("import") else {
            s.pos = saved;
            break;
        };
        tokens.push(imp_span);
        let mut keywords_tail_pos = imp_span.1;
        let mut ws_start = s.pos;
        s.skip_ws();
        if let Some(all_span) = s.try_keyword("all") {
            tokens.push(all_span);
            keywords_tail_pos = all_span.1;
            ws_start = s.pos;
            s.skip_ws();
        }
        let crossed_newline = text[ws_start..s.pos].contains('\n');
        let ident = s.try_module_ident(crossed_newline);
        if let Some(ref id) = ident {
            tokens.push((id.start, id.end));
            if let Some(dot_end) = id.trailing_dot_end {
                tokens.push((dot_end - 1, dot_end));
                end_pos = dot_end;
            } else {
                end_pos = id.end;
            }
        } else {
            end_pos = keywords_tail_pos;
        }
        imports.push(ImportStmt { tokens, keywords_tail_pos, ident });
        s.skip_ws();
    }

    ParsedHeader { end_pos, imports }
}

fn is_import_completion_request(header: &ParsedHeader, completion_pos: usize) -> bool {
    completion_pos <= header.end_pos.saturating_add(2)
}

fn is_import_name_completion_request(header: &ParsedHeader, completion_pos: usize) -> bool {
    header.imports.iter().any(|imp| {
        imp.ident.is_none() && completion_pos == imp.keywords_tail_pos.saturating_add(1)
    })
}

fn is_import_cmd_completion_request(header: &ParsedHeader, completion_pos: usize) -> bool {
    !header.imports.iter().any(|imp| {
        imp.tokens.iter().any(|&(start, end)| start <= completion_pos && completion_pos <= end)
    })
}

fn compute_partial_import_completions(
    header: &ParsedHeader,
    completion_pos: usize,
    available: &[String],
) -> Vec<String> {
    let target = header.imports.iter().find_map(|imp| {
        let id = imp.ident.as_ref()?;
        if let Some(dot_end) = id.trailing_dot_end {
            (dot_end == completion_pos).then(|| (id.text.as_str(), ""))
        } else if id.end == completion_pos {
            match id.text.rsplit_once('.') {
                Some((prefix, suffix)) => Some((prefix, suffix)),
                None => Some(("", id.text.as_str())),
            }
        } else {
            None
        }
    });
    let Some((complete_prefix, incomplete_suffix)) = target else {
        return Vec::new();
    };
    let dot_prefix = if complete_prefix.is_empty() {
        String::new()
    } else {
        format!("{complete_prefix}.")
    };
    let mut out = Vec::new();
    for m in available {
        let rest = if dot_prefix.is_empty() {
            m.as_str()
        } else if let Some(stripped) = m.strip_prefix(&dot_prefix) {
            stripped
        } else {
            continue;
        };
        if !rest.is_empty() && rest.starts_with(incomplete_suffix) {
            out.push(rest.to_owned());
        }
    }
    out
}

fn walk_lean_modules(dir: &Path, prefix: &str, depth: usize, out: &mut BTreeSet<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(file_name) = entry.file_name().to_str().map(str::to_owned) else { continue };
        if file_name.starts_with('.') {
            continue;
        }
        if path.is_dir() {
            let next = if prefix.is_empty() {
                file_name
            } else {
                format!("{prefix}.{file_name}")
            };
            walk_lean_modules(&path, &next, depth + 1, out);
        } else if path.extension().and_then(|e| e.to_str()) == Some("lean") {
            if depth == 0 && file_name == "lakefile.lean" {
                continue;
            }
            if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                let mod_name = if prefix.is_empty() {
                    stem.to_owned()
                } else {
                    format!("{prefix}.{stem}")
                };
                out.insert(mod_name);
            }
        }
    }
}

/// Collect available importable module names from `src_search_path` and `workspace_modules`,
/// ordered by Lean's component-wise `Name.quickLt`.
pub(super) fn collect_available_imports(src_search_path: &str, workspace_modules: &[String]) -> Vec<String> {
    let mut modules = BTreeSet::new();
    for m in workspace_modules {
        if !m.is_empty() {
            modules.insert(m.clone());
        }
    }
    for dir in std::env::split_paths(src_search_path) {
        if dir.is_dir() {
            walk_lean_modules(&dir, "", 0, &mut modules);
        }
    }
    let mut out: Vec<String> = modules.into_iter().collect();
    out.sort_by(|a, b| a.split('.').cmp(b.split('.')));
    out
}

/// Cached available imports and header completion entry point for a file worker.
pub(super) struct ImportCompleter {
    src_search_path: String,
    workspace_modules: Vec<String>,
    available: Option<Vec<String>>,
}

impl ImportCompleter {
    pub(super) fn new(src_search_path: String, workspace_modules: Vec<String>) -> Self {
        Self { src_search_path, workspace_modules, available: None }
    }

    fn available(&mut self) -> &[String] {
        self.available.get_or_insert_with(|| {
            collect_available_imports(&self.src_search_path, &self.workspace_modules)
        })
    }

    /// If `params_json` is a `textDocument/completion` request inside the file header, return
    /// its `CompletionList` JSON value (matching `Lean.Lsp.ImportCompletion.find`).
    pub(super) fn try_complete(&mut self, uri: &str, file_map: &FileMap, params_json: &str) -> Option<Value> {
        let val: Value = serde_json::from_str(params_json).ok()?;
        let pos: Position = serde_json::from_value(val.get("position")?.clone()).ok()?;
        let completion_pos = file_map.lsp_to_utf8(pos);
        let header = parse_header_for_completion(file_map.text());
        if !is_import_completion_request(&header, completion_pos) {
            return None;
        }
        let data = json!([uri, pos.line, pos.character]);
        let available = self.available();
        let items: Vec<Value> = if is_import_name_completion_request(&header, completion_pos) {
            available.iter().map(|m| json!({ "label": m, "data": data })).collect()
        } else if is_import_cmd_completion_request(&header, completion_pos) {
            available.iter().map(|m| json!({ "label": format!("import {m}"), "data": data })).collect()
        } else {
            compute_partial_import_completions(&header, completion_pos, available)
                .into_iter()
                .map(|m| json!({ "label": m, "data": data }))
                .collect()
        };
        Some(json!({ "isIncomplete": false, "items": items }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_available() -> Vec<String> {
        vec![
            "Init".into(),
            "Init.Data.List".into(),
            "Init.Data.List.Basic".into(),
            "Init.Data.List.Lemmas".into(),
            "Init.Data.Nat".into(),
            "Std.Data.HashMap".into(),
        ]
    }

    fn complete_at(src: &str, line: u32, character: u32) -> Option<Vec<String>> {
        let mut completer = ImportCompleter {
            src_search_path: String::new(),
            workspace_modules: Vec::new(),
            available: Some(sample_available()),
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
        assert_eq!(complete_at(src, 1, 7), Some(sample_available()));
    }

    #[test]
    fn import_cmd_completion_on_blank_header_line() {
        let src = "import Init\n\ndef x := 1\n";
        let expected: Vec<String> = sample_available().into_iter().map(|m| format!("import {m}")).collect();
        assert_eq!(complete_at(src, 1, 0), Some(expected));
    }

    #[test]
    fn body_position_returns_none() {
        let src = "import Init\n\n\ndef x := Nat.ad\n";
        assert_eq!(complete_at(src, 3, 15), None);
    }
}
