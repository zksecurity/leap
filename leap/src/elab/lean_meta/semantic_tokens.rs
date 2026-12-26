//! Per-command semantic token collection and LSP encoding (matching
//! `Lean.Server.FileWorker.SemanticHighlighting` in Lean 4.37.0).
//!
//! Syntax and info-tree traversal runs directly on `lean-rt` typed views so unchanged commands
//! reuse their cached `RawSemanticToken` slices across incremental edits, and even uncached
//! prefixes assemble without constructing an `EditableDocument`. Documentation comments and
//! Verso markup nodes delegate to stock `FileWorker.collectSyntaxBasedSemanticTokens`.
#![forbid(unsafe_code)]

use std::fmt::Write as _;

use lean_rt::interp::Rt;
use lean_rt::obj::Ref;
use lean_rt::view::Array;
use lean_rt::views as lean;

use super::{MetaHost, lsp_server, phm, state};
use crate::core::Core;
use crate::lsp::file_map::FileMap;
use crate::lsp::protocol::Position;
use crate::parse::chars::is_id_first;

type H<C> = MetaHost<C>;

/// `Lean.Lsp.SemanticTokenType.toNat` values used by Lean core (`LanguageFeatures.lean:486`).
const TOK_KEYWORD: u32 = 0;
const TOK_VARIABLE: u32 = 1;
const TOK_PROPERTY: u32 = 2;
const TOK_FUNCTION: u32 = 3;
const TOK_LEAN_SORRY_LIKE: u32 = 23;
const DEFAULT_PRIORITY: u32 = 5;

/// `Lean.LocalDeclKind` constructor tags (`Lean/LocalContext.lean:23`).
const LOCAL_DECL_DEFAULT: u8 = 0;
const LOCAL_DECL_AUX_DECL: u8 = 2;

/// Compact raw semantic token cached per command snapshot (mirrors `LeanSemanticToken`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RawSemanticToken {
    pub start_byte: u32,
    pub stop_byte: u32,
    pub token_type: u32,
    pub priority: u32,
    pub modifiers: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct AbsSemanticToken {
    pos: Position,
    tail_pos: Position,
    token_type: u32,
    priority: u32,
    modifiers: u32,
}

#[inline]
fn pos_key(p: Position) -> (u32, u32) {
    (p.line, p.character)
}

/// Check whether `name` equals the dot-separated path `parts` (root to leaf).
fn name_eq_parts(mut name: Ref<'_, lean::Name>, parts: &[&str]) -> bool {
    for &part in parts.iter().rev() {
        match name.view() {
            lean::NameView::Str(s) if s.str().as_str() == part => name = s.pre(),
            _ => return false,
        }
    }
    matches!(name.view(), lean::NameView::Anonymous)
}

/// Check whether `prefix` is a `Name.isPrefixOf` ancestor of `name`.
fn name_has_prefix(mut name: Ref<'_, lean::Name>, prefix: &[&str]) -> bool {
    loop {
        if name_eq_parts(name, prefix) {
            return true;
        }
        match name.view() {
            lean::NameView::Str(s) => name = s.pre(),
            lean::NameView::Num(n) => name = n.pre(),
            lean::NameView::Anonymous => return false,
        }
    }
}

fn is_no_highlight_kind(kind: Ref<'_, lean::Name>) -> bool {
    name_eq_parts(kind, &["Lean", "Parser", "Term", "sorry"])
        || name_eq_parts(kind, &["Lean", "Parser", "Term", "type"])
        || name_eq_parts(kind, &["Lean", "Parser", "Term", "prop"])
        || name_eq_parts(kind, &["antiquotName"])
}

fn is_doc_kind(kind: Ref<'_, lean::Name>) -> bool {
    name_eq_parts(kind, &["Lean", "Parser", "Command", "plainDocComment"])
        || name_eq_parts(kind, &["Lean", "Parser", "Command", "docComment"])
        || name_eq_parts(kind, &["Lean", "Parser", "Command", "moduleDoc"])
}

fn is_empty_null_node(stx: Ref<'_, lean::Syntax>) -> bool {
    matches!(
        stx.view(),
        lean::SyntaxView::Node(n) if name_eq_parts(n.kind(), &["null"]) && n.args().is_empty()
    )
}

/// `Lean.Syntax.getHeadInfo?` (`Init/Prelude.lean:5437`).
fn syntax_head_info<'a>(stx: Ref<'a, lean::Syntax>) -> Option<Ref<'a, lean::SourceInfo>> {
    let mut stack = vec![stx];
    while let Some(cur) = stack.pop() {
        match cur.view() {
            lean::SyntaxView::Atom(a) => return Some(a.info()),
            lean::SyntaxView::Ident(i) => return Some(i.info()),
            lean::SyntaxView::Node(n) => {
                let info = n.info();
                if matches!(info.view(), lean::SourceInfoView::None) {
                    let args = n.args();
                    for idx in (0..args.len()).rev() {
                        if let Some(arg) = args.get(idx) {
                            stack.push(arg);
                        }
                    }
                } else {
                    return Some(info);
                }
            }
            lean::SyntaxView::Missing => {}
        }
    }
    None
}

fn source_info_pos(info: Ref<'_, lean::SourceInfo>) -> Option<u32> {
    match info.view() {
        lean::SourceInfoView::Original(o) => o.pos().to_machine::<u32>(),
        lean::SourceInfoView::Synthetic(s) => s.pos().to_machine::<u32>(),
        lean::SourceInfoView::None => None,
    }
}

fn source_info_tail_pos(info: Ref<'_, lean::SourceInfo>) -> Option<u32> {
    match info.view() {
        lean::SourceInfoView::Original(o) => o.end_pos().to_machine::<u32>(),
        lean::SourceInfoView::Synthetic(s) => s.end_pos().to_machine::<u32>(),
        lean::SourceInfoView::None => None,
    }
}

/// `Lean.Syntax.getTailPos? (canonicalOnly := false)` (`Init/Prelude.lean:5470`).
fn syntax_tail_pos(stx: Ref<'_, lean::Syntax>) -> Option<u32> {
    let mut stack = vec![stx];
    while let Some(cur) = stack.pop() {
        match cur.view() {
            lean::SyntaxView::Atom(a) => {
                if let Some(p) = source_info_tail_pos(a.info()) {
                    return Some(p);
                }
            }
            lean::SyntaxView::Ident(i) => {
                if let Some(p) = source_info_tail_pos(i.info()) {
                    return Some(p);
                }
            }
            lean::SyntaxView::Node(n) => {
                if let Some(p) = source_info_tail_pos(n.info()) {
                    return Some(p);
                }
                let args = n.args();
                for idx in 0..args.len() {
                    if let Some(arg) = args.get(idx) {
                        stack.push(arg);
                    }
                }
            }
            lean::SyntaxView::Missing => {}
        }
    }
    None
}

/// `Lean.Syntax.getRange? (canonicalOnly := false)` (`Lean/Syntax.lean:466`).
fn syntax_range(stx: Ref<'_, lean::Syntax>) -> Option<(u32, u32)> {
    let start = syntax_head_info(stx).and_then(source_info_pos)?;
    let stop = syntax_tail_pos(stx)?;
    Some((start, stop))
}

fn push_syntax_token(out: &mut Vec<RawSemanticToken>, stx: Ref<'_, lean::Syntax>, token_type: u32) {
    if let Some((start_byte, stop_byte)) = syntax_range(stx) {
        out.push(RawSemanticToken {
            start_byte,
            stop_byte,
            token_type,
            priority: DEFAULT_PRIORITY,
            modifiers: 0,
        });
    }
}

/// Collect syntax-based tokens for `stx`, matching `FileWorker.collectSyntaxBasedSemanticTokens`.
/// Documentation comments and Verso nodes are delegated to stock Lean so Markdown/Verso
/// tokenization stays exact.
fn collect_syntax_tokens<C: Core>(
    rt: &mut Rt<H<C>>,
    lean_file_map: Ref<'_>,
    root: Ref<'_, lean::Syntax>,
    out: &mut Vec<RawSemanticToken>,
) -> Result<(), String> {
    enum Work<'a> {
        Visit(Ref<'a, lean::Syntax>),
        EmitProp(Ref<'a, lean::Syntax>),
    }
    let mut stack = vec![Work::Visit(root)];
    while let Some(item) = stack.pop() {
        match item {
            Work::EmitProp(stx) => push_syntax_token(out, stx, TOK_PROPERTY),
            Work::Visit(stx) => match stx.view() {
                lean::SyntaxView::Missing | lean::SyntaxView::Ident(_) => {}
                lean::SyntaxView::Atom(a) => {
                    let val = a.val().as_str();
                    let is_regular_kw = val.chars().next().is_some_and(is_id_first);
                    let is_hash_kw = val
                        .strip_prefix('#')
                        .and_then(|rest| rest.chars().next())
                        .is_some_and(is_id_first);
                    if is_regular_kw || is_hash_kw {
                        let token_type = match val {
                            "sorry" | "admit" | "stop" | "#exit" => TOK_LEAN_SORRY_LIKE,
                            _ => TOK_KEYWORD,
                        };
                        push_syntax_token(out, stx, token_type);
                    }
                }
                lean::SyntaxView::Node(n) => {
                    let kind = n.kind();
                    let args = n.args();
                    // `($e.$id:ident)`
                    if name_eq_parts(kind, &["Lean", "Parser", "Term", "proj"])
                        && args.len() == 3
                        && let Some(e) = args.get(0)
                        && let Some(id) = args.get(2)
                        && matches!(id.view(), lean::SyntaxView::Ident(_))
                    {
                        stack.push(Work::EmitProp(id));
                        stack.push(Work::Visit(e));
                        continue;
                    }
                    // `($e |>.$field:ident)` (no explicit universes, no trailing args)
                    if name_eq_parts(kind, &["Lean", "Parser", "Term", "pipeProj"])
                        && args.len() == 5
                        && let Some(e) = args.get(0)
                        && let Some(field) = args.get(2)
                        && let Some(opt_univ) = args.get(3)
                        && let Some(extra_args) = args.get(4)
                        && matches!(field.view(), lean::SyntaxView::Ident(_))
                        && is_empty_null_node(opt_univ)
                        && is_empty_null_node(extra_args)
                    {
                        stack.push(Work::EmitProp(field));
                        stack.push(Work::Visit(e));
                        continue;
                    }
                    if is_no_highlight_kind(kind) {
                        continue;
                    }
                    if is_doc_kind(kind) || name_has_prefix(kind, &["Lean", "Doc", "Parser"]) {
                        let flat = lsp_server::collect_syntax_semantic_tokens(rt, lean_file_map, stx)?;
                        let flat_ref = flat.borrow();
                        let len = flat_ref.len();
                        let mut idx = 0;
                        while idx + 5 <= len {
                            let start_byte = flat_ref.get(idx).and_then(|n| n.to_machine::<u32>()).unwrap_or(0);
                            let stop_byte = flat_ref.get(idx + 1).and_then(|n| n.to_machine::<u32>()).unwrap_or(0);
                            let token_type = flat_ref.get(idx + 2).and_then(|n| n.to_machine::<u32>()).unwrap_or(0);
                            let priority = flat_ref.get(idx + 3).and_then(|n| n.to_machine::<u32>()).unwrap_or(0);
                            let modifiers = flat_ref.get(idx + 4).and_then(|n| n.to_machine::<u32>()).unwrap_or(0);
                            out.push(RawSemanticToken {
                                start_byte,
                                stop_byte,
                                token_type,
                                priority,
                                modifiers,
                            });
                            idx += 5;
                        }
                        continue;
                    }
                    if name_eq_parts(kind, &["choice"]) {
                        if let Some(first) = args.get(0) {
                            stack.push(Work::Visit(first));
                        }
                        continue;
                    }
                    for idx in (0..args.len()).rev() {
                        if let Some(arg) = args.get(idx) {
                            stack.push(Work::Visit(arg));
                        }
                    }
                }
            },
        }
    }
    Ok(())
}

fn info_node_token<C: Core>(rt: &mut Rt<H<C>>, info: Ref<'_, lean::Info>) -> Option<RawSemanticToken> {
    let lean::InfoView::OfTermInfo(ti) = info.view() else {
        return None;
    };
    let ti = ti.i();
    let stx = ti.to_elab_info().stx();
    let head = syntax_head_info(stx)?;
    if !matches!(head.view(), lean::SourceInfoView::Original(_)) {
        return None;
    }
    if matches!(stx.view(), lean::SyntaxView::Ident(_))
        && let Ok(lean::ExprView::Fvar(fv)) = ti.expr().view(rt)
        && let Ok(fvar_id) = fv.fvar_id(rt)
        && let Some(decl) = phm::id_value(ti.lctx().fvar_id_to_decl(), fvar_id)
    {
        let kind = match decl.view() {
            lean::LocalDeclView::Cdecl(c) => c.kind(),
            lean::LocalDeclView::Ldecl(l) => l.kind(),
        };
        if kind == LOCAL_DECL_AUX_DECL {
            if ti.is_binder() {
                let (start_byte, stop_byte) = syntax_range(stx)?;
                return Some(RawSemanticToken {
                    start_byte,
                    stop_byte,
                    token_type: TOK_FUNCTION,
                    priority: DEFAULT_PRIORITY,
                    modifiers: 0,
                });
            }
        } else if kind == LOCAL_DECL_DEFAULT {
            let (start_byte, stop_byte) = syntax_range(stx)?;
            return Some(RawSemanticToken {
                start_byte,
                stop_byte,
                token_type: TOK_VARIABLE,
                priority: DEFAULT_PRIORITY,
                modifiers: 0,
            });
        }
    }
    if let lean::SyntaxView::Node(n) = stx.view()
        && name_eq_parts(n.kind(), &["Lean", "Parser", "Term", "identProj"])
    {
        let (start_byte, stop_byte) = syntax_range(stx)?;
        return Some(RawSemanticToken {
            start_byte,
            stop_byte,
            token_type: TOK_PROPERTY,
            priority: DEFAULT_PRIORITY,
            modifiers: 0,
        });
    }
    None
}

/// Collect info-based tokens from `trees`, matching `FileWorker.collectInfoBasedSemanticTokens`
/// (`InfoTree.deepestNodes` over the combined command info tree).
fn collect_info_tokens<C: Core>(
    rt: &mut Rt<H<C>>,
    trees: Ref<'_, Array<lean::InfoTree>>,
    out: &mut Vec<RawSemanticToken>,
) {
    enum Work<'a> {
        Visit(Ref<'a, lean::InfoTree>),
        FinishNode { info: Ref<'a, lean::Info>, tokens_before: usize },
    }
    let mut stack = Vec::new();
    let mut children = Vec::new();
    for tree in trees.iter() {
        stack.push(Work::Visit(tree));
        while let Some(item) = stack.pop() {
            match item {
                Work::Visit(t) => match t.view() {
                    lean::InfoTreeView::Context(c) => stack.push(Work::Visit(c.t())),
                    lean::InfoTreeView::Hole(_) => {}
                    lean::InfoTreeView::Node(n) => {
                        stack.push(Work::FinishNode { info: n.i(), tokens_before: out.len() });
                        children.clear();
                        state::pa_elems(n.children(), &mut children);
                        for &ch in children.iter().rev() {
                            stack.push(Work::Visit(ch));
                        }
                    }
                },
                Work::FinishNode { info, tokens_before } => {
                    if out.len() == tokens_before
                        && let Some(tok) = info_node_token(rt, info)
                    {
                        out.push(tok);
                    }
                }
            }
        }
    }
}

/// Collect all raw semantic tokens (`syntaxBased ++ infoBased`) for one command or header snapshot.
pub(crate) fn collect_command_semantic_tokens<C: Core>(
    rt: &mut Rt<H<C>>,
    lean_file_map: Ref<'_>,
    stx: Ref<'_, lean::Syntax>,
    trees: Ref<'_, Array<lean::InfoTree>>,
) -> Result<Vec<RawSemanticToken>, String> {
    let mut out = Vec::new();
    collect_syntax_tokens(rt, lean_file_map, stx, &mut out)?;
    collect_info_tokens(rt, trees, &mut out);
    Ok(out)
}

/// Port of `HandleOverlapState` / `handleOverlappingSemanticTokens` (`SemanticHighlighting.lean:119-306`).
fn handle_overlapping_semantic_tokens(mut tokens: Vec<AbsSemanticToken>) -> Vec<AbsSemanticToken> {
    fn insert_surrounding(surrounding: &mut Vec<AbsSemanticToken>, s: AbsSemanticToken) {
        let idx = surrounding
            .iter()
            .position(|x| pos_key(s.tail_pos) < pos_key(x.tail_pos))
            .unwrap_or(surrounding.len());
        surrounding.insert(idx, s);
    }

    fn take_best(surrounding: &[AbsSemanticToken]) -> Option<AbsSemanticToken> {
        let mut best: Option<AbsSemanticToken> = None;
        for &t in surrounding {
            best = match best {
                None => Some(t),
                Some(so_far) => {
                    if t.priority > so_far.priority
                        || (t.priority == so_far.priority && pos_key(t.tail_pos) < pos_key(so_far.tail_pos))
                    {
                        Some(t)
                    } else {
                        Some(so_far)
                    }
                }
            };
        }
        best
    }

    fn until_token(
        non_overlapping: &mut Vec<AbsSemanticToken>,
        current: &mut Option<AbsSemanticToken>,
        surrounding: &mut Vec<AbsSemanticToken>,
        next_token: Option<AbsSemanticToken>,
    ) {
        loop {
            if let Some(curr) = *current {
                let drop_n = surrounding
                    .iter()
                    .take_while(|x| pos_key(x.tail_pos) <= pos_key(curr.tail_pos))
                    .count();
                if drop_n > 0 {
                    surrounding.drain(..drop_n);
                }
                let end_now = match next_token {
                    Some(t) => pos_key(curr.tail_pos) <= pos_key(t.pos),
                    None => true,
                };
                if end_now {
                    non_overlapping.push(curr);
                    *current = take_best(surrounding).map(|mut b| {
                        b.pos = curr.tail_pos;
                        b
                    });
                } else {
                    break;
                }
            } else if let Some(best) = take_best(surrounding) {
                *current = Some(best);
            } else {
                break;
            }
        }
    }

    // Stable sort preserves input order as the final tie-breaker.
    tokens.sort_by(|a, b| pos_key(a.pos).cmp(&pos_key(b.pos)).then_with(|| pos_key(a.tail_pos).cmp(&pos_key(b.tail_pos))));

    let mut non_overlapping = Vec::with_capacity((tokens.len() * 11) / 10);
    let mut current: Option<AbsSemanticToken> = None;
    let mut surrounding: Vec<AbsSemanticToken> = Vec::new();

    for t in tokens {
        until_token(&mut non_overlapping, &mut current, &mut surrounding, Some(t));
        let Some(curr) = current else {
            current = Some(t);
            continue;
        };
        if curr.priority > t.priority {
            insert_surrounding(&mut surrounding, t);
            continue;
        }
        if curr.priority == t.priority && curr.pos == t.pos && pos_key(curr.tail_pos) < pos_key(t.tail_pos) {
            insert_surrounding(&mut surrounding, t);
            continue;
        }
        let clipped = AbsSemanticToken { tail_pos: t.pos, ..curr };
        if pos_key(clipped.pos) < pos_key(clipped.tail_pos) {
            non_overlapping.push(clipped);
        }
        current = Some(t);
        if pos_key(curr.tail_pos) > pos_key(t.tail_pos) {
            insert_surrounding(&mut surrounding, curr);
        }
    }
    until_token(&mut non_overlapping, &mut current, &mut surrounding, None);
    non_overlapping
}

/// Port of `computeAbsoluteLspSemanticTokens` + `handleOverlappingSemanticTokens` +
/// `computeDeltaLspSemanticTokens` (`SemanticHighlighting.lean:94-327`), returning the flat
/// LSP `SemanticTokens.data` vector.
pub(crate) fn compute_delta_tokens(
    file_map: &FileMap,
    begin_pos: u32,
    end_pos: Option<u32>,
    chunks: &[&[RawSemanticToken]],
) -> Vec<u32> {
    let total: usize = chunks.iter().map(|c| c.len()).sum();
    let mut abs = Vec::with_capacity(total);
    for &chunk in chunks {
        for &tok in chunk {
            if tok.start_byte < begin_pos {
                continue;
            }
            if let Some(end_p) = end_pos
                && tok.start_byte >= end_p
            {
                continue;
            }
            if tok.start_byte >= tok.stop_byte {
                continue;
            }
            abs.push(AbsSemanticToken {
                pos: file_map.utf8_to_lsp(tok.start_byte as usize),
                tail_pos: file_map.utf8_to_lsp(tok.stop_byte as usize),
                token_type: tok.token_type,
                priority: tok.priority,
                modifiers: tok.modifiers,
            });
        }
    }
    let mut non_overlapping = handle_overlapping_semantic_tokens(abs);
    non_overlapping.sort_by(|a, b| {
        pos_key(a.pos)
            .cmp(&pos_key(b.pos))
            .then_with(|| pos_key(a.tail_pos).cmp(&pos_key(b.tail_pos)))
    });
    let mut data = Vec::with_capacity(non_overlapping.len() * 5);
    let mut last_pos = Position { line: 0, character: 0 };
    for tok in non_overlapping {
        let delta_line = tok.pos.line.saturating_sub(last_pos.line);
        let delta_start = tok
            .pos
            .character
            .saturating_sub(if tok.pos.line == last_pos.line { last_pos.character } else { 0 });
        let length = tok.tail_pos.character.saturating_sub(tok.pos.character);
        data.push(delta_line);
        data.push(delta_start);
        data.push(length);
        data.push(tok.token_type);
        data.push(tok.modifiers);
        last_pos = tok.pos;
    }
    data
}

/// Format LSP `SemanticTokens` response envelope (`{"ok":{"data":[...]}}`, plus `"isComplete"` when
/// `is_complete` is `Some`).
pub(crate) fn encode_semantic_tokens_envelope(data: &[u32], is_complete: Option<bool>) -> String {
    let mut out = String::with_capacity(32 + data.len() * 4);
    out.push_str("{\"ok\":{\"data\":[");
    for (i, &v) in data.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(out, "{v}");
    }
    out.push_str("]}");
    if let Some(complete) = is_complete {
        out.push_str(",\"isComplete\":");
        out.push_str(if complete { "true" } else { "false" });
    }
    out.push('}');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tok(start: u32, stop: u32, token_type: u32, priority: u32, modifiers: u32) -> RawSemanticToken {
        RawSemanticToken { start_byte: start, stop_byte: stop, token_type, priority, modifiers }
    }

    #[test]
    fn overlap_resolution_matches_stock_doc_example() {
        // Stock doc example: A=[0,12) prio 1, B=[4,20) prio 2, C=[8,14) prio 3, D=[16,24) prio 1.
        // Expected: A=[0,4), B=[4,8), C=[8,14), B=[14,20), D=[20,24).
        let fm = FileMap::new("012345678901234567890123456789");
        let raw = [
            tok(0, 12, 10, 1, 0),
            tok(4, 20, 20, 2, 1),
            tok(8, 14, 30, 3, 2),
            tok(16, 24, 40, 1, 0),
        ];
        let data = compute_delta_tokens(&fm, 0, None, &[&raw]);
        assert_eq!(
            data,
            vec![
                0, 0, 4, 10, 0,
                0, 4, 4, 20, 1,
                0, 4, 6, 30, 2,
                0, 6, 6, 20, 1,
                0, 6, 4, 40, 0,
            ]
        );
    }

    #[test]
    fn overlap_equal_priority_tiebreakers() {
        // Equal priority:
        // - Same start, shorter wins (then longer resumes after shorter ends).
        // - Same start & end, later input token wins (duplicates removed).
        // - Later start in middle overrides earlier token.
        let fm = FileMap::new("01234567890123456789");
        let raw = [
            tok(0, 6, 1, 5, 0),
            tok(0, 3, 2, 5, 0),
            tok(0, 3, 3, 5, 0),
            tok(10, 18, 4, 5, 0),
            tok(13, 16, 5, 5, 0),
        ];
        let data = compute_delta_tokens(&fm, 0, None, &[&raw]);
        assert_eq!(
            data,
            vec![
                0, 0, 3, 3, 0,  // [0,3): later duplicate (type 3) beats earlier [0,3) (type 2) and longer [0,6)
                0, 3, 3, 1, 0,  // [3,6): [0,6) resumes
                0, 7, 3, 4, 0,  // [10,13): [10,18) before [13,16)
                0, 3, 3, 5, 0,  // [13,16): later start overrides
                0, 3, 2, 4, 0,  // [16,18): [10,18) resumes
            ]
        );
    }

    #[test]
    fn range_filter_utf16_and_multiline_delta() {
        // Line 0: "α def x\n" (bytes: α=0..2, ' '=2, def=3..6, ' '=6, x=7..8, '\n'=8)
        // Line 1: "😀 sorry\n" (bytes: 😀=9..13 (utf16 len 2), ' '=13, sorry=14..19)
        let fm = FileMap::new("α def x\n😀 sorry\n");
        let c0 = [tok(3, 6, TOK_KEYWORD, 5, 0), tok(7, 8, TOK_VARIABLE, 5, 0)];
        let c1 = [tok(14, 19, TOK_LEAN_SORRY_LIKE, 5, 0)];
        // Full document:
        let full = compute_delta_tokens(&fm, 0, None, &[&c0, &c1]);
        assert_eq!(
            full,
            vec![
                0, 2, 3, TOK_KEYWORD, 0,         // line 0, col 2 ("α "), len 3
                0, 4, 1, TOK_VARIABLE, 0,        // line 0, col 6, len 1
                1, 3, 5, TOK_LEAN_SORRY_LIKE, 0, // line 1, col 3 ("😀 "), len 5
            ]
        );
        // Range starting at byte 7 ("x") and ending at byte 14 (exclusive of "sorry"):
        let ranged = compute_delta_tokens(&fm, 7, Some(14), &[&c0, &c1]);
        assert_eq!(ranged, vec![0, 6, 1, TOK_VARIABLE, 0]);
        assert_eq!(
            encode_semantic_tokens_envelope(&ranged, Some(false)),
            r#"{"ok":{"data":[0,6,1,1,0]},"isComplete":false}"#
        );
    }
}
