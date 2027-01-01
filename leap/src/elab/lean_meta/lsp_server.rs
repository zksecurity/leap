//! Rust <-> `LeapServer.lean` bridge for LSP interactive requests (hover, go-to-definition,
//! plainGoal / plainTermGoal, completion, and `$/lean/rpc/*`).
#![forbid(unsafe_code)]
use super::lend::Lend as _;
use super::{MetaHost, fun, syntax};
use crate::core::Core;
use crate::name::Name;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::{Erased, Value};
use lean_rt::view::{Array, Nat, Prod, Str};
use lean_rt::views as lean;
use rustc_hash::{FxHashMap, FxHashSet};

type H<C> = MetaHost<C>;

/// A string argument.
fn string(s: &str) -> Value {
    Value::Obj(Obj::<Str>::string_of(s).erase())
}

/// A borrowed object argument, held for the call.
fn held(o: Ref<'_>) -> Value {
    Value::Obj(o.to_owned())
}

/// A `Nat` argument.
fn nat(n: usize) -> Value {
    Value::Obj(Obj::<Nat>::small(n).erase())
}

/// An `Array` argument of the borrowed objects `os`.
fn array(os: &[Ref<'_>]) -> Value {
    Value::Obj(Obj::array_of(os.iter().map(|&o| o.to_owned())).erase())
}

fn call_pure<C: Core>(rt: &mut Rt<H<C>>, name: &str, args: Vec<Value>) -> Result<Obj, String> {
    let f = fun(rt, name);
    rt.call_values(f, args).map_err(|Trap(t)| format!("{name}: {t}"))
}

fn call_io<C: Core>(rt: &mut Rt<H<C>>, name: &str, mut args: Vec<Value>) -> Result<Obj, String> {
    let saved = if rt.host.sync.versions.is_empty() {
        let m_saved = rt.elab().m.save();
        let env_saved = rt.elab().m.environment_checkpoint();
        let aux_len = rt.elab().aux_decls.len();
        let compile_len = rt.elab().compile_queue.len();
        let entries_len = rt.elab().new_entries.len();
        let _ = super::state::record_base(rt).map_err(|Trap(t)| format!("{name}: {t}"))?;
        Some((m_saved, env_saved, aux_len, compile_len, entries_len))
    } else {
        None
    };
    let res = (|| {
        let f = fun(rt, name);
        args.push(Value::Obj(Obj::scalar(0)));
        let out = rt.call_values(f, args).map_err(|Trap(t)| format!("{name}: {t}"))?;
        if out.borrow().tag() != 0 {
            let error = out.borrow().field(0).to_owned();
            let msg = rt.call_values(rt.host.fns.io_error_to_string, vec![Value::Obj(error)])
                .map_err(|Trap(t)| format!("{name} error format: {t}"))?;
            return Err(msg.borrow().str().to_owned());
        }
        Ok(out.borrow().field(0).to_owned())
    })();
    if let Some((m_saved, env_saved, aux_len, compile_len, entries_len)) = saved {
        rt.host.sync.clear();
        let elab = rt.elab();
        let dropped: Vec<crate::name::Name> = elab.aux_decls[aux_len.min(elab.aux_decls.len())..]
            .iter()
            .map(|d| d.name)
            .collect();
        for &name in &dropped {
            elab.branch_decls.remove(&name);
        }
        elab.aux_decls.truncate(aux_len);
        if !dropped.is_empty() {
            elab.m.retract_pending_decide(&dropped);
        }
        elab.compile_queue.truncate(compile_len);
        elab.new_entries.truncate(entries_len);
        elab.m.restore_environment(&env_saved);
        elab.m.restore(m_saved);
    }
    res
}

pub(crate) fn mk_file_map<C: Core>(rt: &mut Rt<H<C>>, src: &str) -> Result<Obj, String> {
    call_pure(rt, "LeapServer.mkFileMap", vec![string(src)])
}

pub(crate) fn parse_init_params<C: Core>(rt: &mut Rt<H<C>>, json: &str) -> Result<Obj, String> {
    call_io(rt, "LeapServer.parseInitParams", vec![string(json)])
}

pub(crate) fn msg_to_interactive_diag<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    msg: Ref<'_, lean::BaseMessage<lean::MessageData>>,
    has_widgets: bool,
) -> Result<Obj, String> {
    call_io(rt, "LeapServer.msgToInteractiveDiag", vec![held(file_map), held(msg.erase()), Value::Scalar(has_widgets as u64)])
}

/// A message for the info view, and its text, which is that one's without the embedded terms and widgets
/// (`InteractiveDiagnostic.toDiagnostic`).
pub(super) fn write_message<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    msg: Ref<'_, lean::BaseMessage<lean::MessageData>>,
    has_widgets: bool,
) -> Result<(Obj, String), String> {
    let interactive = msg_to_interactive_diag(rt, file_map, msg, has_widgets)?;
    let plain = call_pure(rt, "Lean.Widget.InteractiveDiagnostic.toDiagnostic", vec![held(interactive.borrow())])?;
    // `DiagnosticWith`: range, fullRange?, severity?, isSilent?, code?, source?, message
    let text = plain.borrow().field(6).str().to_owned();
    Ok((interactive, text))
}

pub(crate) fn mk_snap_input<C: Core>(
    rt: &mut Rt<H<C>>,
    stx: Ref<'_, lean::Syntax>,
    end_pos: usize,
    env_obj: Ref<'_>,
    trees: Obj<Array<lean::InfoTree>>,
    messages: &[Ref<'_>],
    report_messages: &[Ref<'_>],
) -> Result<Obj, String> {
    call_pure(
        rt,
        "LeapServer.mkSnapInput",
        vec![
            held(stx.erase()),
            nat(end_pos),
            held(env_obj),
            Value::Obj(trees.erase()),
            array(messages),
            array(report_messages),
        ],
    )
}

/// The environment of no imports.
pub(crate) fn empty_environment<C: Core>(rt: &mut Rt<H<C>>) -> Result<Obj, String> {
    call_io(rt, "Lean.mkEmptyEnvironment", vec![Value::Scalar(0)])
}

pub(crate) fn mk_sticky_diag<C: Core>(rt: &mut Rt<H<C>>, file_map: Ref<'_>, msg: &str) -> Result<Obj, String> {
    call_pure(rt, "LeapServer.mkStickyDiag", vec![held(file_map), string(msg)])
}

pub(crate) fn prepare_cmd_snap<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    snap: Ref<'_>,
) -> Result<Obj, String> {
    call_io(rt, "LeapServer.prepareCmdSnap", vec![held(file_map), held(snap)])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_document<C: Core>(
    rt: &mut Rt<H<C>>,
    uri: &str,
    mod_name: &str,
    version: i64,
    file_map: Ref<'_>,
    header: Ref<'_>,
    snaps: &[Ref<'_>],
    diags: &[Ref<'_>],
    sticky_diags: &[Ref<'_>],
    is_complete: bool,
) -> Result<Obj, String> {
    let module = Value::Obj(Obj::<lean::Name>::of_str(mod_name).erase());
    let version = version.max(0) as usize;
    call_io(rt, "LeapServer.buildDocument", vec![
        string(uri),
        module,
        nat(version),
        held(file_map),
        held(header),
        array(snaps),
        array(diags),
        array(sticky_diags),
        Value::Scalar(is_complete as u64),
    ])
}

pub(crate) fn rpc_connect<C: Core>(rt: &mut Rt<H<C>>, session_id: u64, init_params: Ref<'_>) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.rpcConnect", vec![Value::Scalar(session_id), held(init_params)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn rpc_keep_alive<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    call_io(rt, "LeapServer.rpcKeepAlive", vec![string(params_json)]).map(drop)
}

pub(crate) fn rpc_release<C: Core>(rt: &mut Rt<H<C>>, params_json: &str) -> Result<(), String> {
    call_io(rt, "LeapServer.rpcRelease", vec![string(params_json)]).map(drop)
}

pub(crate) fn handle_hover<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleHover", doc, init_params, params_json)
}

pub(crate) fn handle_definition<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: Ref<'_>,
    init_params: Ref<'_>,
    kind: usize,
    params_json: &str,
) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.handleDefinition", vec![held(doc), held(init_params), nat(kind), string(params_json)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_plain_goal<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handlePlainGoal", doc, init_params, params_json)
}

pub(crate) fn handle_plain_term_goal<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handlePlainTermGoal", doc, init_params, params_json)
}

pub(crate) fn handle_rpc_call<C: Core>(rt: &mut Rt<H<C>>, doc: Ref<'_>, init_params: Ref<'_>, params_json: &str) -> Result<String, String> {
    handle_json_request(rt, "LeapServer.handleRpcCall", doc, init_params, params_json)
}

pub(crate) fn handle_json_request<C: Core>(
    rt: &mut Rt<H<C>>,
    fn_name: &str,
    doc: Ref<'_>,
    init_params: Ref<'_>,
    params_json: &str,
) -> Result<String, String> {
    let out = call_io(rt, fn_name, vec![held(doc), held(init_params), string(params_json)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn collect_syntax_semantic_tokens<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    stx: Ref<'_, lean::Syntax>,
) -> Result<Obj<Array<Nat>>, String> {
    call_pure(
        rt,
        "LeapServer.collectSyntaxSemanticTokens",
        vec![held(file_map), held(stx.erase())],
    )?
    .downcast::<Array<Nat>>()
}

pub(crate) fn init_inlay_hint_state<C: Core>(rt: &mut Rt<H<C>>, first_after_edit: bool) -> Result<Obj, String> {
    call_io(rt, "LeapServer.initInlayHintState", vec![Value::Scalar(first_after_edit as u64)])
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn handle_inlay_hints_did_change<C: Core>(
    rt: &mut Rt<H<C>>,
    uri: &str,
    mod_name: &str,
    version: i64,
    file_map: Ref<'_>,
    init_params: Ref<'_>,
    state: Ref<'_>,
    params_json: &str,
) -> Result<(Obj, bool), String> {
    let module = Value::Obj(Obj::<lean::Name>::of_str(mod_name).erase());
    let version = version.max(0) as usize;
    let out = call_io(
        rt,
        "LeapServer.handleInlayHintsDidChange",
        vec![
            string(uri),
            module,
            nat(version),
            held(file_map),
            held(init_params),
            held(state),
            string(params_json),
        ],
    )?;
    let new_state = out.borrow().field(0).to_owned();
    let is_insertion = out.borrow().field(1).unbox() != 0;
    Ok((new_state, is_insertion))
}

pub(crate) fn handle_inlay_hints_cancelled<C: Core>(
    rt: &mut Rt<H<C>>,
    file_map: Ref<'_>,
    state: Ref<'_>,
) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.handleInlayHintsCancelled", vec![held(file_map), held(state)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn handle_inlay_hints<C: Core>(
    rt: &mut Rt<H<C>>,
    doc: Ref<'_>,
    init_params: Ref<'_>,
    state: Ref<'_>,
    params_json: &str,
    is_complete: bool,
) -> Result<(String, Obj), String> {
    let out = call_io(
        rt,
        "LeapServer.handleInlayHints",
        vec![
            held(doc),
            held(init_params),
            held(state),
            string(params_json),
            Value::Scalar(is_complete as u64),
        ],
    )?;
    let json = out.borrow().field(0).str().to_owned();
    let new_state = out.borrow().field(1).to_owned();
    Ok((json, new_state))
}

pub(crate) fn encode_snap_refs<C: Core>(rt: &mut Rt<H<C>>, file_map: Ref<'_>, snap: Ref<'_>) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.encodeSnapRefs", vec![held(file_map), held(snap)])?;
    Ok(out.borrow().str().to_owned())
}

pub(crate) fn encode_direct_imports<C: Core>(rt: &mut Rt<H<C>>, header: Ref<'_>) -> Result<String, String> {
    let out = call_io(rt, "LeapServer.encodeDirectImports", vec![held(header)])?;
    Ok(out.borrow().str().to_owned())
}

/// LSP `CompletionItemKind` 1-based JSON numbers (matching `Lean.Lsp.CompletionItemKind`).
const KIND_UNKNOWN: u8 = 0;
const KIND_SKIP: u8 = u8::MAX;
const KIND_FUNCTION: u8 = 3;
const KIND_CONSTRUCTOR: u8 = 4;
const KIND_FIELD: u8 = 5;
const KIND_CLASS: u8 = 7;
const KIND_ENUM: u8 = 13;
const KIND_CONSTANT: u8 = 21;
const KIND_STRUCT: u8 = 22;
const KIND_EVENT: u8 = 23;

#[derive(Clone, Copy)]
struct DeclEntry {
    name: Name,
    deprecated: bool,
}

enum PendingItem {
    Decl {
        c_pos: usize,
        label: Name,
        decl: Name,
        kind: u8,
        deprecated: bool,
    },
    Raw {
        label: String,
        edit_key: String,
        json: String,
    },
}

/// Per-worker completion state: lazy imported-declaration index plus the in-flight request's pending items.
#[derive(Default)]
pub(super) struct CompletionState {
    index: Option<CompletionIndex>,
    pending: Vec<PendingItem>,
}

/// Lazy index over imported declarations for fast LSP `textDocument/completion`: every constant before the current
/// module's own, filtered by `Lean.Meta.allowCompletion` with precomputed `(CompletionItemKind, deprecated)` metadata
/// so broad queries do not materialize or `whnf` tens of thousands of declarations in interpreted Lean.
struct CompletionIndex {
    imports_end: usize,
    decls: Vec<DeclEntry>,
    by_prefix: FxHashMap<Name, Vec<u32>>,
    /// Permanently cached `CompletionItemKind` (1-based) for declarations that required MetaM `whnf`.
    kind_overrides: FxHashMap<Name, u8>,
}

/// The position of the current module's first constant: the constants before it are the imports'.
fn imports_end<C: Core>(rt: &mut Rt<H<C>>) -> usize {
    let m = &rt.elab().m;
    let env = m.env();
    (env.imported_len()..env.len()).find(|&i| m.module_of(env.name_at(i)).is_none()).unwrap_or(env.len())
}

fn is_prop_expr(st: &crate::env::Store, e: crate::expr::Expr) -> bool {
    matches!(st.get(e), crate::expr::E::Sort(l) if st.lv.is_zero(l))
}

fn unwrap_mdata(st: &crate::env::Store, mut e: crate::expr::Expr) -> crate::expr::Expr {
    while let crate::expr::E::MData(_, inner) = st.get(e) {
        e = inner;
    }
    e
}

fn head_of_app(st: &crate::env::Store, mut e: crate::expr::Expr) -> crate::expr::Expr {
    loop {
        e = unwrap_mdata(st, e);
        match st.get(e) {
            crate::expr::E::App(f, _) => e = f,
            _ => return e,
        }
    }
}

/// Whether `e` cannot reduce to a `Pi` or unfold to another type under `whnf` / `unfoldDefinition?`.
/// `Kind::Axiom` is excluded because under `import all` a module's exported definition can appear
/// as an axiom in the public view while unfolding under `whnf`.
fn is_non_reducible_head<C: Core>(m: &C, e: crate::expr::Expr) -> bool {
    use crate::env::Kind;
    use crate::expr::E;
    let st = m.st_ref();
    match st.get(head_of_app(st, e)) {
        E::Sort(_) | E::Nat(_) | E::BigNat(_) | E::Str(_) | E::BVar(_) | E::FVar(_) => true,
        E::Const(head, _) => matches!(
            m.env().get(st, head).map(|c| &c.kind),
            Some(Kind::Induct { .. } | Kind::Ctor { .. } | Kind::Opaque { .. } | Kind::Quot(_))
        ),
        _ => false,
    }
}

/// Port of `Lean.isEnumType` (`MonadEnv.lean:210`).
fn is_enum_type<C: Core>(m: &C, c: &crate::env::Const) -> bool {
    use crate::env::Kind;
    let st = m.st_ref();
    let Kind::Induct { nparams, nindices, all, ctors, is_rec, .. } = &c.kind else {
        return false;
    };
    if is_prop_expr(st, c.ty)
        || all.len() != 1
        || *nindices != 0
        || *nparams != 0
        || ctors.is_empty()
        || *is_rec
        || c.unsafe_
    {
        return false;
    }
    ctors.iter().all(|&cn| {
        matches!(m.env().get(st, cn).map(|cc| &cc.kind), Some(Kind::Ctor { nfields: 0, .. }))
    })
}

/// Classify `CompletionItemKind` (1-based) from native `Const` when `whnf` / `wasOriginallyTheorem` is
/// unnecessary; returns `KIND_SKIP` for recursors and `KIND_UNKNOWN` (`0`) when Lean MetaM resolution is needed.
fn classify_decl_kind<C: Core>(m: &C, n: Name, c: &crate::env::Const) -> u8 {
    use crate::env::Kind;
    use crate::expr::E;
    match &c.kind {
        Kind::Rec { .. } => KIND_SKIP,
        Kind::Ctor { .. } => KIND_CONSTRUCTOR,
        Kind::Induct { .. } => {
            if m.info().classes.contains_key(&n) {
                KIND_CLASS
            } else if is_enum_type(m, c) {
                KIND_ENUM
            } else {
                KIND_STRUCT
            }
        }
        Kind::Thm { .. } => KIND_EVENT,
        // Under the module system, imported theorems are exported as `Kind::Axiom` and distinguished via
        // `Lean.wasOriginallyTheorem`, so resolve axioms lazily through Lean's `getCompletionKindForDecl`.
        Kind::Axiom => KIND_UNKNOWN,
        _ => {
            if m.info().projections.contains_key(&n) {
                return KIND_FIELD;
            }
            let ty = unwrap_mdata(m.st_ref(), c.ty);
            if matches!(m.st_ref().get(ty), E::Pi(..)) {
                KIND_FUNCTION
            } else if is_non_reducible_head(m, ty) {
                KIND_CONSTANT
            } else {
                KIND_UNKNOWN
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DotCheck {
    Yes,
    No,
    Maybe,
}

/// Sound syntactic pre-filter for `isDotCompletionMethod`: returns `Yes` if a leading `Pi` domain
/// syntactically has head `type_name`, `No` if neither any domain nor the return type can unfold,
/// and `Maybe` when `MetaM` unfolding is needed.
fn classify_dot_method<C: Core>(m: &C, c: &crate::env::Const, type_name: Name) -> DotCheck {
    use crate::expr::E;
    let st = m.st_ref();
    let mut ty = unwrap_mdata(st, c.ty);
    let mut any_dom_reducible = false;
    while let E::Pi(_, _, dom, body) = st.get(ty) {
        let h = head_of_app(st, dom);
        if let E::Const(head, _) = st.get(h)
            && head == type_name
        {
            return DotCheck::Yes;
        }
        if !is_non_reducible_head(m, dom) {
            any_dom_reducible = true;
        }
        ty = unwrap_mdata(st, body);
    }
    if !any_dom_reducible && is_non_reducible_head(m, ty) {
        DotCheck::No
    } else {
        DotCheck::Maybe
    }
}

/// Sound syntactic pre-filter for `isDotIdCompletionMethod`.
fn classify_dot_id_method<C: Core>(m: &C, c: &crate::env::Const, type_names: &[Name]) -> DotCheck {
    use crate::expr::E;
    let st = m.st_ref();
    let mut ty = unwrap_mdata(st, c.ty);
    while let E::Pi(_, _, _, body) = st.get(ty) {
        ty = unwrap_mdata(st, body);
    }
    let h = head_of_app(st, ty);
    if let E::Const(head, _) = st.get(h)
        && type_names.contains(&head)
    {
        return DotCheck::Yes;
    }
    if is_non_reducible_head(m, ty) {
        DotCheck::No
    } else {
        DotCheck::Maybe
    }
}

fn format_lean_name(names: &crate::name::Names, n: Name, out: &mut String) {
    use crate::name::Part;
    use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
    if n.is_anon() {
        out.push_str("[anonymous]");
        return;
    }
    let parts = names.parts(n);
    for (i, p) in parts.into_iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        match p {
            Part::Str(sym) => {
                let s = names.sym_str(sym);
                let mut chars = s.chars();
                let no_escape = chars.next().is_some_and(is_id_first) && chars.all(is_id_rest);
                if no_escape || s.contains(ID_END_ESCAPE) {
                    out.push_str(s);
                } else {
                    out.push(ID_BEGIN_ESCAPE);
                    out.push_str(s);
                    out.push(ID_END_ESCAPE);
                }
            }
            Part::Num(k) => {
                use std::fmt::Write as _;
                let _ = write!(out, "{k}");
            }
        }
    }
}

fn push_json_str(out: &mut String, s: &str) {
    use std::fmt::Write as _;
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

impl CompletionIndex {
    fn build<C: Core>(rt: &mut Rt<H<C>>, env_obj: Ref<'_>, imports_end: usize) -> R<Self> {
        let f = fun(rt, "LeapServer.importedCompletionSets");
        let sets = rt.call_values(f, vec![held(env_obj)])?;
        let bl_arr = sets.borrow().field(0).downcast::<Array<lean::Name>>().map_err(Trap)?;
        let rest = sets.borrow().field(1);
        let dep_arr = rest.field(0).downcast::<Array<lean::Name>>().map_err(Trap)?;
        let mod_arr = rest.field(1).downcast::<Array<lean::Name>>().map_err(Trap)?;
        let blacklisted: FxHashSet<Name> = bl_arr.iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
        let deprecated: FxHashSet<Name> = dep_arr.iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();
        let imported_modules: FxHashSet<Name> = mod_arr.iter().map(|n| syntax::native_name_ref(&mut rt.host, n)).collect();

        let (eq_ndrec, eq_ndrec_symm, eq_ndrec_on) = {
            let names = &rt.elab().m.st_ref().names;
            let eq = names.find_str(Name::ANON, "Eq");
            (
                eq.and_then(|e| names.find_str(e, "ndrec")),
                eq.and_then(|e| names.find_str(e, "ndrec_symm")),
                eq.and_then(|e| names.find_str(e, "ndrecOn")),
            )
        };

        // Index by name only (zero constant decoding upfront), restricted to modules actually imported
        // by this document (excluding `LeapServer` and its `Lean.*` imports that share the template `m.env()`).
        // `classify_lazy` decodes and caches `CompletionItemKind` (and skips recursors) only for matched decls.
        let m = &rt.elab().m;
        let env = m.env();
        let names = &m.st_ref().names;
        let info = m.info();
        let mut by_prefix: FxHashMap<Name, Vec<u32>> = FxHashMap::default();
        let mut decls = Vec::with_capacity(imports_end / 2);
        for i in 0..imports_end {
            let n = env.name_at(i);
            let Some(owner) = m.module_of(n) else { continue };
            if !imported_modules.contains(&owner) {
                continue;
            }
            // Imported `_private.*` names are always rejected by `normPrivateName?`, and internal
            // names (any component starting with `_`) are blacklisted by `isInternalNameModuloPrivate`.
            if names.is_internal(n) || names.last_str(n).is_none() {
                continue;
            }
            if info.aux_recursors.contains(&n)
                || Some(n) == eq_ndrec
                || Some(n) == eq_ndrec_symm
                || Some(n) == eq_ndrec_on
                || info.no_confusion.contains(&n)
                || info.matchers.contains_key(&n)
                || blacklisted.contains(&n)
            {
                continue;
            }
            let is_dep = deprecated.contains(&n);
            let idx = decls.len() as u32;
            decls.push(DeclEntry { name: n, deprecated: is_dep });
            let prefix = names.prefix(n);
            by_prefix.entry(prefix).or_default().push(idx);
        }
        Ok(Self {
            imports_end,
            decls,
            by_prefix,
            kind_overrides: FxHashMap::default(),
        })
    }

    fn classify_lazy<C: Core>(&mut self, m: &C, name: Name) -> u8 {
        if let Some(&k) = self.kind_overrides.get(&name) {
            return k;
        }
        let Some(c) = m.env().get(m.st_ref(), name) else {
            self.kind_overrides.insert(name, KIND_SKIP);
            return KIND_SKIP;
        };
        let k = classify_decl_kind(m, name, c);
        if k != KIND_UNKNOWN {
            self.kind_overrides.insert(name, k);
        }
        k
    }
}

fn ensure_completion_index<C: Core>(rt: &mut Rt<H<C>>, env_obj: Ref<'_>) -> R<CompletionIndex> {
    let end = imports_end(rt);
    if let Some(index) = rt.host.completion.index.take()
        && index.imports_end == end
    {
        return Ok(index);
    }
    CompletionIndex::build(rt, env_obj, end)
}

/// Case-insensitive subsequence match matching `Lean.String.charactersIn`.
fn characters_in(pattern: &str, text: &str) -> bool {
    if pattern.is_empty() {
        return true;
    }
    if pattern.is_ascii() && text.is_ascii() {
        let p = pattern.as_bytes();
        let t = text.as_bytes();
        let mut ti = 0;
        for &pb in p {
            let lo = pb.to_ascii_lowercase();
            let hi = pb.to_ascii_uppercase();
            while ti < t.len() && t[ti] != lo && t[ti] != hi {
                ti += 1;
            }
            if ti == t.len() {
                return false;
            }
            ti += 1;
        }
        return true;
    }
    let mut t_chars = text.chars().map(|c| c.to_lowercase());
    'outer: for pc in pattern.chars() {
        let mut p_low = pc.to_lowercase();
        let first = p_low.next();
        let second = p_low.next();
        for mut tc in t_chars.by_ref() {
            if tc.next() == first && tc.next() == second {
                continue 'outer;
            }
        }
        return false;
    }
    true
}

/// Relevance tier for ordering completion candidates (lower is better).
fn match_rank(pattern: &str, leaf: &str) -> u8 {
    if pattern.is_empty() {
        return 0;
    }
    if leaf == pattern {
        return 0;
    }
    if leaf.starts_with(pattern) {
        return 1;
    }
    if leaf.len() >= pattern.len()
        && leaf.is_char_boundary(pattern.len())
        && leaf[..pattern.len()].eq_ignore_ascii_case(pattern)
    {
        return 2;
    }
    if leaf.contains(pattern) {
        return 3;
    }
    if pattern.is_ascii()
        && leaf.is_ascii()
        && leaf
            .as_bytes()
            .windows(pattern.len())
            .any(|w| w.eq_ignore_ascii_case(pattern.as_bytes()))
    {
        return 4;
    }
    5
}

fn read_name_array<C: Core>(h: &mut MetaHost<C>, arr: Ref<'_, Array<lean::Name>>) -> Vec<Name> {
    arr.iter().map(|n| syntax::native_name_ref(h, n)).collect()
}

fn match_name_in_namespaces(
    names: &mut crate::name::Names,
    ns_list: &[(Name, Vec<Name>)],
    id_name: Name,
    dangling_dot: bool,
    cand: Name,
) -> Option<Name> {
    if dangling_dot {
        for (ns, exs) in ns_list {
            if exs.contains(&cand) {
                continue;
            }
            let target = if ns.is_anon() {
                id_name
            } else if id_name.is_anon() {
                *ns
            } else {
                names.append(*ns, id_name)
            };
            if names.prefix(cand) == target {
                let leaf = names.last_str(cand)?.to_owned();
                return Some(names.str(Name::ANON, &leaf));
            }
        }
        return None;
    }
    let s1 = names.last_str(id_name)?.to_owned();
    let p1 = names.prefix(id_name);
    let leaf_owned = names.last_str(cand)?.to_owned();
    if !characters_in(&s1, &leaf_owned) {
        return None;
    }
    if !p1.is_anon() {
        for (ns, exs) in ns_list {
            if exs.contains(&cand) {
                continue;
            }
            let target = if ns.is_anon() { p1 } else { names.append(*ns, p1) };
            if names.prefix(cand) == target {
                return Some(names.str(Name::ANON, &leaf_owned));
            }
        }
        return None;
    }
    let mut best: Option<(usize, Name)> = None;
    for (ns, exs) in ns_list {
        if exs.contains(&cand) {
            continue;
        }
        if ns.is_anon() {
            let parts = names.num_parts(cand);
            if best.is_none_or(|(bp, _)| parts < bp) {
                best = Some((parts, cand));
            }
        } else if names.is_prefix_of(*ns, cand)
            && let Some(stripped) = names.strip_prefix(*ns, cand)
            && !stripped.is_anon()
        {
            let parts = names.num_parts(stripped);
            if best.is_none_or(|(bp, _)| parts < bp) {
                best = Some((parts, stripped));
            }
        }
    }
    best.map(|(_, label)| label)
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionBegin : BaseIO Unit`
    fn fast_completion_begin[C: Core](rt: H<C>, _w: Erased) -> Obj {
        rt.host.completion.pending.clear();
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionHasItems : BaseIO Bool`
    fn fast_completion_has_items[C: Core](rt: H<C>, _w: Erased) -> bool {
        Ok(!rt.host.completion.pending.is_empty())
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionPushItems (items : @& Array (String × String × String)) : BaseIO Unit`
    fn fast_completion_push_items[C: Core](rt: H<C>, items: Ref, _w: Erased) -> Obj {
        let arr = items.downcast::<Array<Prod<Str, Prod<Str, Str>>>>().map_err(Trap)?;
        rt.host.completion.pending.reserve(arr.len());
        for entry in arr.iter() {
            let label = entry.fst().as_str().to_owned();
            let rest = entry.snd();
            let edit_key = rest.fst().as_str().to_owned();
            let json = rest.snd().as_str().to_owned();
            rt.host.completion.pending.push(PendingItem::Raw { label, edit_key, json });
        }
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionPushId (env : @& Environment) (cPos : Nat) (namespaces : @& Array (Name × Array Name)) (id : @& Name) (danglingDot : Bool) : BaseIO (Array Name × Array (Name × Name))`
    fn fast_completion_push_id[C: Core](
        rt: H<C>,
        env_obj: Ref,
        c_pos: Ref,
        namespaces: Ref,
        id: Ref,
        dangling_dot: u8,
        _w: Erased,
    ) -> Obj<Prod<Array<lean::Name>, Array<Prod<lean::Name, lean::Name>>>> {
        let c_pos_usize = c_pos.downcast::<Nat>().map_err(Trap)?.to_machine::<usize>().unwrap_or(0);
        let namespaces = namespaces.downcast::<Array<Prod<lean::Name, Array<lean::Name>>>>().map_err(Trap)?;
        let id = id.downcast::<lean::Name>().map_err(Trap)?;
        let ns_list: Vec<(Name, Vec<Name>)> = namespaces
            .iter()
            .map(|pair| (syntax::native_name_ref(&mut rt.host, pair.fst()), read_name_array(&mut rt.host, pair.snd())))
            .collect();
        let id_name = syntax::native_name_ref(&mut rt.host, id);
        let mut index = ensure_completion_index(rt, env_obj)?;

        let mut matches: FxHashMap<Name, (Name, DeclEntry)> = FxHashMap::default();
        let mut pattern = String::new();
        let mut matched_ns: Vec<(Name, Name)> = Vec::new();
        {
            let all_namespaces: Vec<Name> = rt.elab().m.info().namespaces.to_vec();
            let names = &mut rt.elab().m.st().names;
            if dangling_dot != 0 {
                for (ns, exs) in &ns_list {
                    let target = if ns.is_anon() {
                        id_name
                    } else if id_name.is_anon() {
                        *ns
                    } else {
                        names.append(*ns, id_name)
                    };
                    if let Some(bucket) = index.by_prefix.get(&target) {
                        for &idx in bucket {
                            let entry = index.decls[idx as usize];
                            if exs.contains(&entry.name) {
                                continue;
                            }
                            let Some(leaf) = names.last_str(entry.name) else { continue };
                            let leaf_owned = leaf.to_owned();
                            let label = names.str(Name::ANON, &leaf_owned);
                            matches.entry(entry.name).or_insert((label, entry));
                        }
                    }
                }
            } else if let Some(s1) = names.last_str(id_name).map(str::to_owned) {
                let p1 = names.prefix(id_name);
                if !p1.is_anon() {
                    for (ns, exs) in &ns_list {
                        let target = if ns.is_anon() { p1 } else { names.append(*ns, p1) };
                        if let Some(bucket) = index.by_prefix.get(&target) {
                            for &idx in bucket {
                                let entry = index.decls[idx as usize];
                                if exs.contains(&entry.name) {
                                    continue;
                                }
                                let Some(leaf) = names.last_str(entry.name) else { continue };
                                if characters_in(&s1, leaf) {
                                    let leaf_owned = leaf.to_owned();
                                    let label = names.str(Name::ANON, &leaf_owned);
                                    matches.entry(entry.name).or_insert((label, entry));
                                }
                            }
                        }
                    }
                } else {
                    for &entry in &index.decls {
                        let decl = entry.name;
                        let Some(leaf) = names.last_str(decl) else { continue };
                        if !characters_in(&s1, leaf) {
                            continue;
                        }
                        let mut best: Option<(usize, Name)> = None;
                        for (ns, exs) in &ns_list {
                            if exs.contains(&decl) {
                                continue;
                            }
                            if ns.is_anon() {
                                let parts = names.num_parts(decl);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, decl));
                                }
                            } else if names.is_prefix_of(*ns, decl)
                                && let Some(stripped) = names.strip_prefix(*ns, decl)
                                && !stripped.is_anon()
                            {
                                let parts = names.num_parts(stripped);
                                if best.is_none_or(|(bp, _)| parts < bp) {
                                    best = Some((parts, stripped));
                                }
                            }
                        }
                        if let Some((_, label)) = best {
                            matches.insert(decl, (label, entry));
                        }
                    }
                }
                pattern = s1;
            }
            for ns in all_namespaces {
                if names.is_internal(ns) {
                    continue;
                }
                if let Some(label) = match_name_in_namespaces(names, &ns_list, id_name, dangling_dot != 0, ns) {
                    matched_ns.push((ns, label));
                }
            }
        }

        let mut pairs: Vec<(Name, DeclEntry)> = matches.into_values().collect();
        {
            let names = &rt.elab().m.st_ref().names;
            pairs.sort_by(|&(l1, e1), &(l2, e2)| {
                let s1 = names.last_str(l1).unwrap_or("");
                let s2 = names.last_str(l2).unwrap_or("");
                let r1 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s1) };
                let r2 = if dangling_dot != 0 { 0 } else { match_rank(&pattern, s2) };
                r1.cmp(&r2)
                    .then_with(|| names.num_parts(l1).cmp(&names.num_parts(l2)))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| e1.name.0.cmp(&e2.name.0))
            });
            matched_ns.sort_by(|&(n1, l1), &(n2, l2)| {
                let s1 = names.last_str(l1).unwrap_or("");
                let s2 = names.last_str(l2).unwrap_or("");
                s1.cmp(s2).then_with(|| n1.0.cmp(&n2.0))
            });
        }

        let mut unknown_kinds: Vec<Name> = Vec::new();
        let mut to_push = Vec::with_capacity(pairs.len());
        {
            let m = &rt.elab().m;
            for (label, entry) in pairs {
                let kind = index.classify_lazy(m, entry.name);
                if kind == KIND_SKIP {
                    continue;
                }
                if kind == KIND_UNKNOWN {
                    unknown_kinds.push(entry.name);
                }
                to_push.push(PendingItem::Decl {
                    c_pos: c_pos_usize,
                    label,
                    decl: entry.name,
                    kind,
                    deprecated: entry.deprecated,
                });
            }
        }
        rt.host.completion.pending.extend(to_push);
        rt.host.completion.index = Some(index);

        let unk_arr = Obj::array_of(
            unknown_kinds.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)),
        );
        let ns_arr = Obj::array_of(
            matched_ns.into_iter().map(|(ns, label)| {
                Obj::pair(
                    syntax::lean_name_owned(&mut rt.host, ns),
                    syntax::lean_name_owned(&mut rt.host, label),
                )
            }),
        );
        Ok(Obj::pair(unk_arr, ns_arr))
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionPushDot (env : @& Environment) (cPos : Nat) (typeNames : @& Array Name) : BaseIO (Array Name × Array Name)`
    fn fast_completion_push_dot[C: Core](
        rt: H<C>,
        env_obj: Ref,
        c_pos: Ref,
        type_names: Ref,
        _w: Erased,
    ) -> Obj<Prod<Array<lean::Name>, Array<lean::Name>>> {
        let c_pos_usize = c_pos.downcast::<Nat>().map_err(Trap)?.to_machine::<usize>().unwrap_or(0);
        let prefixes = type_names.downcast::<Array<lean::Name>>().map_err(Trap)?;
        let prefix_list = read_name_array(&mut rt.host, prefixes);
        let mut index = ensure_completion_index(rt, env_obj)?;

        let mut seen: FxHashSet<Name> = FxHashSet::default();
        let mut definite: Vec<DeclEntry> = Vec::new();
        let mut ambiguous: Vec<Name> = Vec::new();
        {
            let m = &rt.elab().m;
            let env = m.env();
            let st = m.st_ref();
            for &p in &prefix_list {
                if let Some(bucket) = index.by_prefix.get(&p) {
                    for &idx in bucket {
                        let entry = index.decls[idx as usize];
                        if !seen.insert(entry.name) {
                            continue;
                        }
                        let Some(c) = env.get(st, entry.name) else { continue };
                        if matches!(c.kind, crate::env::Kind::Rec { .. }) {
                            continue;
                        }
                        match classify_dot_method(m, c, p) {
                            DotCheck::Yes => definite.push(entry),
                            DotCheck::No => {}
                            DotCheck::Maybe => ambiguous.push(entry.name),
                        }
                    }
                }
            }
            let names = &st.names;
            definite.sort_by(|e1, e2| {
                let s1 = names.last_str(e1.name).unwrap_or("");
                let s2 = names.last_str(e2.name).unwrap_or("");
                s1.len().cmp(&s2.len()).then_with(|| s1.cmp(s2)).then_with(|| e1.name.0.cmp(&e2.name.0))
            });
            ambiguous.sort_by(|&d1, &d2| {
                let s1 = names.last_str(d1).unwrap_or("");
                let s2 = names.last_str(d2).unwrap_or("");
                s1.len().cmp(&s2.len()).then_with(|| s1.cmp(s2)).then_with(|| d1.0.cmp(&d2.0))
            });
        }

        let mut unknown_kinds: Vec<Name> = Vec::new();
        let mut classified: Vec<(DeclEntry, u8)> = Vec::with_capacity(definite.len());
        {
            let m = &rt.elab().m;
            for entry in definite {
                let kind = index.classify_lazy(m, entry.name);
                if kind == KIND_SKIP {
                    continue;
                }
                if kind == KIND_UNKNOWN {
                    unknown_kinds.push(entry.name);
                }
                classified.push((entry, kind));
            }
        }
        let mut to_push = Vec::with_capacity(classified.len());
        {
            let names = &mut rt.elab().m.st().names;
            for (entry, kind) in classified {
                let Some(leaf) = names.last_str(entry.name).map(str::to_owned) else { continue };
                let label = names.str(Name::ANON, &leaf);
                to_push.push(PendingItem::Decl {
                    c_pos: c_pos_usize,
                    label,
                    decl: entry.name,
                    kind,
                    deprecated: entry.deprecated,
                });
            }
        }
        rt.host.completion.pending.extend(to_push);
        rt.host.completion.index = Some(index);

        let unk_arr = Obj::array_of(
            unknown_kinds.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)),
        );
        let amb_arr = Obj::array_of(
            ambiguous.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)),
        );
        Ok(Obj::pair(unk_arr, amb_arr))
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionPushDotId (env : @& Environment) (cPos : Nat) (typeNames : @& Array Name) (filter : @& String) : BaseIO (Array Name × Array Name)`
    fn fast_completion_push_dot_id[C: Core](
        rt: H<C>,
        env_obj: Ref,
        c_pos: Ref,
        type_names: Ref,
        filter: Ref,
        _w: Erased,
    ) -> Obj<Prod<Array<lean::Name>, Array<lean::Name>>> {
        let c_pos_usize = c_pos.downcast::<Nat>().map_err(Trap)?.to_machine::<usize>().unwrap_or(0);
        let prefixes = type_names.downcast::<Array<lean::Name>>().map_err(Trap)?;
        let filter_str = filter.downcast::<Str>().map_err(Trap)?.as_str().to_owned();
        let prefix_list = read_name_array(&mut rt.host, prefixes);
        let mut index = ensure_completion_index(rt, env_obj)?;

        let mut seen: FxHashSet<Name> = FxHashSet::default();
        let mut definite: Vec<DeclEntry> = Vec::new();
        let mut ambiguous: Vec<Name> = Vec::new();
        {
            let m = &rt.elab().m;
            let env = m.env();
            let st = m.st_ref();
            let names = &st.names;
            for &p in &prefix_list {
                if let Some(bucket) = index.by_prefix.get(&p) {
                    for &idx in bucket {
                        let entry = index.decls[idx as usize];
                        if !seen.insert(entry.name) {
                            continue;
                        }
                        if !filter_str.is_empty() {
                            let Some(leaf) = names.last_str(entry.name) else { continue };
                            if !characters_in(&filter_str, leaf) {
                                continue;
                            }
                        }
                        let Some(c) = env.get(st, entry.name) else { continue };
                        if matches!(c.kind, crate::env::Kind::Rec { .. }) {
                            continue;
                        }
                        match classify_dot_id_method(m, c, &prefix_list) {
                            DotCheck::Yes => definite.push(entry),
                            DotCheck::No => {}
                            DotCheck::Maybe => ambiguous.push(entry.name),
                        }
                    }
                }
            }
            definite.sort_by(|e1, e2| {
                let s1 = names.last_str(e1.name).unwrap_or("");
                let s2 = names.last_str(e2.name).unwrap_or("");
                match_rank(&filter_str, s1)
                    .cmp(&match_rank(&filter_str, s2))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| e1.name.0.cmp(&e2.name.0))
            });
            ambiguous.sort_by(|&d1, &d2| {
                let s1 = names.last_str(d1).unwrap_or("");
                let s2 = names.last_str(d2).unwrap_or("");
                match_rank(&filter_str, s1)
                    .cmp(&match_rank(&filter_str, s2))
                    .then_with(|| s1.len().cmp(&s2.len()))
                    .then_with(|| s1.cmp(s2))
                    .then_with(|| d1.0.cmp(&d2.0))
            });
        }

        let mut unknown_kinds: Vec<Name> = Vec::new();
        let mut classified: Vec<(DeclEntry, u8)> = Vec::with_capacity(definite.len());
        {
            let m = &rt.elab().m;
            for entry in definite {
                let kind = index.classify_lazy(m, entry.name);
                if kind == KIND_SKIP {
                    continue;
                }
                if kind == KIND_UNKNOWN {
                    unknown_kinds.push(entry.name);
                }
                classified.push((entry, kind));
            }
        }
        let mut to_push = Vec::with_capacity(classified.len());
        {
            let names = &mut rt.elab().m.st().names;
            for (entry, kind) in classified {
                let Some(leaf) = names.last_str(entry.name).map(str::to_owned) else { continue };
                let label = names.str(Name::ANON, &leaf);
                to_push.push(PendingItem::Decl {
                    c_pos: c_pos_usize,
                    label,
                    decl: entry.name,
                    kind,
                    deprecated: entry.deprecated,
                });
            }
        }
        rt.host.completion.pending.extend(to_push);
        rt.host.completion.index = Some(index);

        let unk_arr = Obj::array_of(
            unknown_kinds.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)),
        );
        let amb_arr = Obj::array_of(
            ambiguous.into_iter().map(|n| syntax::lean_name_owned(&mut rt.host, n)),
        );
        Ok(Obj::pair(unk_arr, amb_arr))
    }
}

lean_rt::prim! {
    /// `LeapServer.fastCompletionFinish (uri : @& String) (line col : Nat) (isIncomplete : Bool) (resolvedKinds : @& Array (Name × UInt8)) : BaseIO String`
    fn fast_completion_finish[C: Core](
        rt: H<C>,
        uri: Ref,
        line: Ref,
        col: Ref,
        is_incomplete: u8,
        resolved_kinds: Ref,
        _w: Erased,
    ) -> Obj<Str> {
        use std::fmt::Write as _;
        let uri_str = uri.downcast::<Str>().map_err(Trap)?.as_str().to_owned();
        let line_n = line.downcast::<Nat>().map_err(Trap)?.to_machine::<usize>().unwrap_or(0);
        let col_n = col.downcast::<Nat>().map_err(Trap)?.to_machine::<usize>().unwrap_or(0);
        let resolved_arr = resolved_kinds.downcast::<Array<Prod<lean::Name, Any>>>().map_err(Trap)?;
        let mut resolved: Vec<(Name, u8)> = Vec::with_capacity(resolved_arr.len());
        for pair in resolved_arr.iter() {
            let n = syntax::native_name_ref(&mut rt.host, pair.fst());
            let k = pair.snd().unbox() as u8;
            resolved.push((n, k));
        }

        let mut index = rt.host.completion.index.take();
        let mut resolved_map: FxHashMap<Name, u8> = FxHashMap::with_capacity_and_hasher(resolved.len(), Default::default());
        for (n, k) in resolved {
            resolved_map.insert(n, k);
            if k != KIND_UNKNOWN
                && k != KIND_SKIP
                && let Some(ref mut idx) = index
            {
                idx.kind_overrides.insert(n, k);
            }
        }
        let pending = std::mem::take(&mut rt.host.completion.pending);
        let names = &rt.elab().m.st_ref().names;

        let mut uri_json = String::with_capacity(uri_str.len() + 2);
        push_json_str(&mut uri_json, &uri_str);

        let mut out = String::with_capacity(pending.len().saturating_mul(96) + 64);
        out.push_str("{\"ok\":{\"isIncomplete\":");
        out.push_str(if is_incomplete != 0 { "true" } else { "false" });
        out.push_str(",\"items\":[");

        let mut seen: FxHashSet<(String, String)> = FxHashSet::with_capacity_and_hasher(pending.len(), Default::default());
        let mut first = true;
        let mut label_buf = String::new();
        let mut decl_buf = String::new();
        for item in pending {
            match item {
                PendingItem::Raw { label, edit_key, json } => {
                    if !seen.insert((label, edit_key)) {
                        continue;
                    }
                    if !first {
                        out.push(',');
                    }
                    first = false;
                    out.push_str(&json);
                }
                PendingItem::Decl { c_pos, label, decl, kind, deprecated } => {
                    let kind = if kind != KIND_UNKNOWN {
                        kind
                    } else {
                        resolved_map
                            .get(&decl)
                            .copied()
                            .or_else(|| index.as_ref().and_then(|idx| idx.kind_overrides.get(&decl).copied()))
                            .unwrap_or(KIND_SKIP)
                    };
                    if kind == KIND_SKIP || kind == KIND_UNKNOWN {
                        continue;
                    }
                    label_buf.clear();
                    format_lean_name(names, label, &mut label_buf);
                    if !seen.insert((label_buf.clone(), String::new())) {
                        continue;
                    }
                    if !first {
                        out.push(',');
                    }
                    first = false;
                    out.push_str("{\"label\":");
                    push_json_str(&mut out, &label_buf);
                    let _ = write!(out, ",\"kind\":{kind},\"data\":[{uri_json},{line_n},{col_n},{c_pos},");
                    decl_buf.clear();
                    decl_buf.push('c');
                    format_lean_name(names, decl, &mut decl_buf);
                    push_json_str(&mut out, &decl_buf);
                    out.push(']');
                    if deprecated {
                        out.push_str(",\"tags\":[1]");
                    }
                    out.push('}');
                }
            }
        }
        out.push_str("]}}");

        rt.host.completion.index = index;
        Ok(Obj::<Str>::string_of(&out))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("LeapServer.fastCompletionBegin", fast_completion_begin::<C>());
    rt.over_typed("LeapServer.fastCompletionHasItems", fast_completion_has_items::<C>());
    rt.over_typed("LeapServer.fastCompletionPushItems", fast_completion_push_items::<C>());
    rt.over_typed("LeapServer.fastCompletionPushId", fast_completion_push_id::<C>());
    rt.over_typed("LeapServer.fastCompletionPushDot", fast_completion_push_dot::<C>());
    rt.over_typed("LeapServer.fastCompletionPushDotId", fast_completion_push_dot_id::<C>());
    rt.over_typed("LeapServer.fastCompletionFinish", fast_completion_finish::<C>());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn completion_characters_in_and_rank() {
        assert!(characters_in("", "anything"));
        assert!(characters_in("add_", "add_assoc"));
        assert!(characters_in("add_", "lt_sub_iff_add_lt"));
        assert!(characters_in("Add", "add_comm"));
        assert!(!characters_in("add_z", "add_comm"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "lt_sub_iff_add_lt"));
        assert!(match_rank("add_", "add_assoc") < match_rank("add_", "pow_add_one'"));
        assert_eq!(match_rank("add", "add"), 0);
        assert_eq!(match_rank("add_", "add_comm"), 1);
        assert_eq!(match_rank("ADD_", "add_comm"), 2);
        assert_eq!(match_rank("add_", "pow_add_one'"), 3);
        assert_eq!(match_rank("add_", "lt_sub_iff_add_lt"), 3);
        assert_eq!(match_rank("add_", "a_d_d_x"), 5);
    }
}
