//! A callback sees its caller's persistent Lean message log, including edits and captures.
//! Native checkpoints retain that same value and the rendered diagnostics for the module.
use super::*;
use crate::elab::log::{Message, MessageLog, Severity};
use crate::expr::Expr;
use lean_rt::interp::R as RuntimeResult;
use std::rc::{Rc, Weak};

#[derive(Default, Clone, Copy)]
pub(super) struct Functions {
    empty: u32,
    add: u32,
    has_errors: u32,
    set: u32,
    parts: u32,
    text: u32,
    data_text: u32,
    force: u32,
    core_get: u32,
    core_set: u32,
    command_get: u32,
    command_set: u32,
    core_tasks: u32,
    core_set_tasks: u32,
    command_tasks: u32,
    command_set_tasks: u32,
    snapshot_messages: u32,
    append_native_task: u32,
}

impl Functions {
    pub(super) fn load<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Self {
        Self {
            empty: fun(rt, "Lean.MessageLog.empty"),
            add: fun(rt, "Lean.MessageLog.add"),
            has_errors: fun(rt, "Lean.MessageLog.hasErrors"),
            set: fun(rt, "Leap.setMessage"),
            parts: fun(rt, "Leap.messageParts"),
            text: fun(rt, "Leap.messageText"),
            data_text: fun(rt, "Leap.messageDataText"),
            force: fun(rt, "Leap.forceDiagnostic"),
            core_get: fun(rt, "Leap.coreStateMessages"),
            core_set: fun(rt, "Leap.setCoreMessages"),
            command_get: fun(rt, "Leap.commandStateMessages"),
            command_set: fun(rt, "Leap.setCommandMessages"),
            core_tasks: fun(rt, "Leap.coreStateSnapshotTasks"),
            core_set_tasks: fun(rt, "Leap.setCoreSnapshotTasks"),
            command_tasks: fun(rt, "Leap.commandStateSnapshotTasks"),
            command_set_tasks: fun(rt, "Leap.setCommandSnapshotTasks"),
            snapshot_messages: fun(rt, "Leap.snapshotMessages"),
            append_native_task: fun(rt, "Leap.appendNativeSnapshotTask"),
        }
    }
}

pub(super) fn initial_file<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
    let get = fun(rt, "Leap.diagnosticFile");
    Ok(env::State(rt.call(get, &[bx(0) as u64])? as O))
}

/// An exception owns its suspended computation and, once observed, the message it produced.
#[derive(Clone)]
pub(crate) struct StructuredMessage(Rc<std::cell::RefCell<Diagnostic>>);

enum Diagnostic {
    Native(Rc<crate::meta::projection::DiagnosticReader>, crate::meta::Msg),
    Deferred(Rc<Deferred>),
    Pending(Rc<Captured>),
    Ready(env::State),
    /// An exception's `MessageData` Lean code threw, with the live environment it was thrown in, in which it is
    /// formatted, as Lean's message keeps its environment value. `LiveThrown` holds the raw Lean object while the
    /// current declaration's handles are live and only copies out declaration-local handles if the exception is
    /// observed or survives to declaration teardown (`freeze`).
    LiveThrown(env::State, Rc<LiveEnvironment>),
    Thrown(env::State, Rc<LiveEnvironment>),
    Invalid(String),
}

/// A native reader and action retained without projecting their terms into Lean.
struct Deferred {
    environment: env::DiagnosticEnvironmentInput,
    options: options::ScopeOptions,
    inherited: options::SavedOptions,
    opens: Rc<Vec<crate::elab::OpenDecl>>,
    recursive_locals: Rc<Vec<(u32, crate::name::Name)>>,
    namespace: crate::name::Name,
    module: crate::name::Name,
    exporting: bool,
    reference: crate::syntax::Syntax,
    file: env::State,
    context: Rc<crate::meta::projection::DiagnosticReader>,
    action: NativeAction,
}

pub(super) enum NativeAction {
    Text(Box<str>),
    Throw(crate::meta::Msg),
    Ambiguity(Vec<crate::meta::ErrMsg>),
    Rewrite {
        cause: crate::meta::ErrMsg,
        function: &'static str,
        roots: Vec<Expr>,
    },
    Hint(crate::meta::ErrMsg, crate::meta::DiagnosticHint),
}

impl NativeAction {
    /// Whether the action shows Lean `MessageData` that Lean code made rather than the engine.
    fn shows_lean_data(&self) -> bool {
        let mut lean = false;
        let mut check = |e: &crate::meta::ErrMsg| lean |= e.structure().is_some_and(StructuredMessage::is_lean_data);
        match self {
            Self::Throw(crate::meta::Msg::Data { data, .. }) => {
                if data.has_lean_universe_context() { return true; }
                data.for_each_captured(&mut check);
            }
            Self::Hint(message, hint) => {
                if hint.text.has_lean_universe_context() { return true; }
                check(message);
                hint.text.for_each_captured(&mut check);
            }
            Self::Text(_) | Self::Throw(_) | Self::Ambiguity(_) | Self::Rewrite { .. } => {}
        }
        lean
    }

    fn roots(&self, st: &mut crate::env::Store) -> std::borrow::Cow<'_, [Expr]> {
        match self {
            Self::Throw(msg) => msg.roots(st),
            Self::Rewrite { roots, .. } => std::borrow::Cow::Borrowed(roots),
            Self::Hint(_, hint) => {
                let mut roots = Vec::new();
                hint.text.roots(st, &mut roots);
                std::borrow::Cow::Owned(roots)
            }
            _ => std::borrow::Cow::Borrowed(&[]),
        }
    }

    fn lower<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Action> {
        Ok(match self {
            Self::Text(text) => Action::Throw(boundary::throw_action(rt, text, &crate::meta::Msg::Text)?),
            Self::Throw(msg) => Action::Throw(boundary::throw_action(rt, "", msg)?),
            Self::Ambiguity(messages) => Action::Ambiguity(messages.clone()),
            Self::Rewrite { cause, function, roots } => boundary::wrap_diagnostic(rt, cause, function, roots)?,
            Self::Hint(message, hint) => Action::Throw(boundary::hint_action(rt, message, hint)?),
        })
    }
}

/// Weak references keep discarded diagnostics out of declaration teardown.
#[derive(Default)]
pub(in crate::elab) struct Captures(Vec<Weak<std::cell::RefCell<Diagnostic>>>);

impl Captures {
    pub(super) fn has_live(&mut self) -> bool {
        while self.0.last().is_some_and(|m| m.strong_count() == 0) { self.0.pop(); }
        !self.0.is_empty()
    }

    fn record(&mut self, msg: &StructuredMessage) {
        self.has_live();
        if self.0.len() == self.0.capacity() && self.0.len() >= 64 {
            self.0.retain(|m| m.strong_count() > 0);
        }
        self.0.push(Rc::downgrade(&msg.0));
    }
}

pub(super) fn freeze<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let captures = std::mem::take(&mut rt.elab().pending_diagnostics);
    for msg in captures.0.into_iter().filter_map(|m| m.upgrade()).map(StructuredMessage) {
        if let Err(Trap(error)) = msg.materialize(rt) {
            *msg.0.borrow_mut() = Diagnostic::Invalid(error);
        }
    }
}

/// Lean values containing engine terms own their declaration-local handles. The file map,
/// options, names and positioned syntax consist entirely of ordinary immutable Lean data.
struct Captured {
    file: env::State,
    environment: env::State,
    options: env::State,
    traces: env::State,
    namespace: env::State,
    opens: env::State,
    reference: env::State,
    lctx: env::State,
    insts: env::State,
    mctx: env::State,
    config: u64,
    exporting: bool,
    action: Action,
}

pub(super) enum Action {
    Throw(env::State),
    Ambiguity(Vec<crate::meta::ErrMsg>),
    Rewrite {
        cause: StructuredMessage,
        function: &'static str,
        arguments: Vec<env::State>,
    },
}

impl Action {
    fn retain<C: Core>(self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Self> {
        let mut keep = |value: env::State| env::retain_value(rt, value.ref_handle()).map(|v| env::State(v.into_raw()));
        Ok(match self {
            Self::Throw(action) => Self::Throw(keep(action)?),
            Self::Ambiguity(causes) => Self::Ambiguity(causes),
            Self::Rewrite { cause, function, arguments } => Self::Rewrite {
                cause, function, arguments: arguments.into_iter().map(keep).collect::<RuntimeResult<_>>()?,
            },
        })
    }

    fn prepare<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        match self {
            Self::Throw(action) => Ok(action.clone()),
            Self::Ambiguity(causes) => boundary::ambiguity_action(rt, causes),
            Self::Rewrite { cause, function, arguments } => {
                let cause = cause.data(rt)?;
                let action = boundary::meta_action(rt, "Leap.raiseDiagnostic", &mut vec![cause])?;
                let mut fixed = vec![action];
                fixed.extend(arguments.iter().cloned());
                boundary::meta_action(rt, function, &mut fixed)
            }
        }
    }
}

impl Captured {
    fn force<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, action: &env::State) -> RuntimeResult<env::State> {
        let args = [self.file.0 as u64, self.environment.0 as u64, self.options.0 as u64,
            self.traces.0 as u64, self.namespace.0 as u64, self.opens.0 as u64, self.reference.0 as u64,
            self.lctx.0 as u64, self.insts.0 as u64, self.mctx.0 as u64, self.config,
            self.exporting as u64, action.0 as u64, bx(0) as u64];
        let r = rt.call_borrowing(rt.host.fns.messages.force, &args)?;
        let out = env::State(env::est_value(rt, r as O, "a diagnostic")?);
        env::retain_value(rt, out.ref_handle()).map(|v| env::State(v.into_raw()))
    }
}

impl StructuredMessage {
    pub(crate) fn native(ctx: crate::meta::projection::DiagnosticReader, msg: crate::meta::Msg) -> Self {
        Self(Rc::new(std::cell::RefCell::new(Diagnostic::Native(Rc::new(ctx), msg))))
    }

    /// Complete the reader at the native Meta to Elab boundary. The inference telescope and
    /// the reachable assignments come from the exception even if inference has unwound.
    pub(super) fn bind<C: Core>(
        &self, rt: &mut Rt<MetaHost<C>>, reference: &crate::syntax::Syntax,
    ) -> RuntimeResult<()> {
        let (context, action) = {
            let current = self.0.borrow();
            let Diagnostic::Native(ctx, msg) = &*current else { return Ok(()) };
            (ctx.clone(), NativeAction::Throw(msg.clone()))
        };
        let pending = Self::reader(rt, reference.clone(), context, action)?;
        *self.0.borrow_mut() = Diagnostic::Deferred(Rc::new(pending));
        rt.elab().pending_diagnostics.record(self);
        Ok(())
    }

    /// Whether the message is Lean code's `MessageData`, formatted in the context of the message that shows it.
    fn is_lean_data(&self) -> bool {
        matches!(&*self.0.borrow(), Diagnostic::Ready(_) | Diagnostic::LiveThrown(..) | Diagnostic::Thrown(..))
    }

    pub(super) fn needs_reader(&self) -> bool {
        matches!(&*self.0.borrow(), Diagnostic::Native(..))
    }

    pub(super) fn retained<C: Core>(rt: &mut Rt<MetaHost<C>>, data: Ref<'_>) -> RuntimeResult<Self> {
        let data = env::State(env::retain_value(rt, data)?.into_raw());
        Ok(Self(Rc::new(std::cell::RefCell::new(Diagnostic::Ready(data)))))
    }

    /// The `MessageData` (borrowed) of an exception Lean code threw, in the live environment it was thrown in.
    /// Kept live without copying declaration-local handles so discarded backtracking exceptions (`first`, `try`,
    /// `repeat'`) pay O(1); materialized into `Thrown` only if observed or surviving declaration teardown.
    pub(super) fn thrown<C: Core>(rt: &mut Rt<MetaHost<C>>, data: Ref<'_>) -> RuntimeResult<Self> {
        let data = env::State::retain(data.raw());
        let environment = Rc::new(LiveEnvironment::capture(&mut rt.host.exts));
        let msg = Self(Rc::new(std::cell::RefCell::new(Diagnostic::LiveThrown(data, environment))));
        rt.elab().pending_diagnostics.record(&msg);
        Ok(msg)
    }

    /// The live environment a thrown exception's message is formatted in.
    pub(super) fn environment(&self) -> Option<Rc<LiveEnvironment>> {
        match &*self.0.borrow() {
            Diagnostic::LiveThrown(_, environment) | Diagnostic::Thrown(_, environment) => Some(environment.clone()),
            _ => None,
        }
    }

    /// The message's text (`Leap.messageDataText`), in the environment it was thrown in; a formatter that fails leaves
    /// its error as the text, as for a logged message.
    pub(super) fn text<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> String {
        let formatted = (|| {
            let data = self.data(rt)?;
            let f = rt.host.fns.messages.data_text;
            let format = |rt: &mut Rt<MetaHost<C>>| rt.call_borrowing(f, &[data.0 as u64, bx(0) as u64]);
            let text = match self.environment() {
                Some(environment) => environment.with(rt, format),
                None => format(rt),
            };
            let text = env::State(text? as O);
            Ok(unsafe { str_ref(text.0) }.to_owned())
        })();
        formatted.unwrap_or_else(|Trap(error)| error)
    }

    pub(super) fn capture<C: Core>(
        rt: &mut Rt<MetaHost<C>>, reference: crate::syntax::Syntax, action: NativeAction,
    ) -> RuntimeResult<Self> {
        let context = Rc::new(rt.elab().m.diagnostic_reader());
        let deferred = Self::reader(rt, reference, context, action)?;
        let message = Self(Rc::new(std::cell::RefCell::new(Diagnostic::Deferred(Rc::new(deferred)))));
        rt.elab().pending_diagnostics.record(&message);
        Ok(message)
    }

    fn reader<C: Core>(
        rt: &mut Rt<MetaHost<C>>, reference: crate::syntax::Syntax,
        context: Rc<crate::meta::projection::DiagnosticReader>, action: NativeAction,
    ) -> RuntimeResult<Deferred> {
        let e = rt.elab();
        let module = e.module;
        let (namespace, exporting) = (e.scope.ns, e.exporting());
        let options = e.scope.options.clone();
        let opens = e.scope.opens.clone();
        let recursive_locals = e.aux_rec_decls.clone();
        let inherited = options::SavedOptions::capture();
        let environment = env::capture_diagnostic_environment(rt, module)?;
        let file = rt.host.diagnostic_file.clone();
        if let NativeAction::Rewrite { cause, .. } = &action
            && let Some(cause) = cause.structure()
        {
            cause.bind(rt, &reference)?;
        }
        Ok(Deferred {
            module, options, opens, recursive_locals, namespace, exporting, inherited, environment, file,
            reference, context, action,
        })
    }

    fn materialize<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<()> {
        let live_thrown = match &*self.0.borrow() {
            Diagnostic::LiveThrown(data, environment) => Some((data.clone(), environment.clone())),
            _ => None,
        };
        if let Some((data, environment)) = live_thrown {
            let owned = env::State(env::retain_value(rt, data.ref_handle())?.into_raw());
            *self.0.borrow_mut() = Diagnostic::Thrown(owned, environment);
            return Ok(());
        }
        let deferred = match &*self.0.borrow() {
            Diagnostic::Deferred(deferred) => deferred.clone(),
            _ => return Ok(()),
        };
        // Lean's `MessageData` in the message names metavariables of Lean's whole context, in which Lean formats it
        // (`addMessageContext`): the context has every metavariable Lean code has a name for.
        let named = deferred.action.shows_lean_data().then(|| {
            let hs = &rt.host.hs;
            (hs.mvar_bindings().values().copied().collect::<Vec<_>>(), hs.lmvar_bindings().values().copied().collect::<Vec<_>>())
        });
        let m = &mut rt.elab().m;
        let mut roots = deferred.action.roots(m.st()).into_owned();
        if let Some((exprs, levels)) = named {
            let st = m.st();
            roots.extend(exprs.into_iter().map(|j| st.mvar(j)));
            roots.extend(levels.into_iter().map(|j| { let l = st.lv.mvar(j); st.sort(l) }));
        }
        let ctx = m.project_diagnostic(&deferred.context, &roots);
        let recursive_locals = std::mem::replace(&mut rt.elab().aux_rec_decls, deferred.recursive_locals.clone());
        let context = (|| {
            Ok::<_, Trap>((
                env::State(state::captured_context(rt, &ctx)?.into_raw()),
                state::lean_insts(rt, ctx.local)?,
                state::lean_lctx(rt, ctx.local)?,
            ))
        })();
        rt.elab().aux_rec_decls = recursive_locals;
        let (mctx, insts, lctx) = context?;
        let options = deferred.inherited.with(|| options::caller_scope(rt, &deferred.options))?;
        let environment = env::own_diagnostic_environment(rt, deferred.environment.clone(), deferred.module, &ctx.auxiliary)?;
        let namespace = env::State(syntax::lean_name(&mut rt.host, deferred.namespace));
        let opens = env::State(super::scopes::open_decls(&mut rt.host, &deferred.opens).into_raw());
        let reference = env::State(syntax::to_lean(&mut rt.host, &deferred.reference));
        let pending = Captured {
            file: deferred.file.clone(),
            environment,
            options: env::State(options.into_raw()),
            traces: env::State(trace_classes()),
            namespace,
            opens,
            reference,
            lctx: env::State(env::retain_value(rt, lctx.borrow())?.into_raw()),
            insts: env::State(env::retain_value(rt, insts.borrow())?.into_raw()),
            mctx: env::State(env::retain_value(rt, mctx.ref_handle())?.into_raw()),
            config: ctx.config,
            exporting: deferred.exporting,
            action: deferred.action.lower(rt)?.retain(rt)?,
        };
        *self.0.borrow_mut() = Diagnostic::Pending(Rc::new(pending));
        Ok(())
    }

    pub(super) fn data<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        if self.needs_reader() {
            let reference = rt.elab().get_ref().clone();
            self.bind(rt, &reference)?;
        }
        self.materialize(rt)?;
        let pending = match &*self.0.borrow() {
            Diagnostic::Native(..) | Diagnostic::Deferred(_) | Diagnostic::LiveThrown(..) => unreachable!("materialized diagnostic"),
            Diagnostic::Ready(data) | Diagnostic::Thrown(data, _) => return Ok(data.clone()),
            Diagnostic::Pending(pending) => pending.clone(),
            Diagnostic::Invalid(error) => return Err(Trap(error.clone())),
        };
        // A wrapped tactic error may be discarded before either reader runs.
        let action = pending.action.prepare(rt)?;
        let out = state::isolated(rt, |rt| pending.force(rt, &action))?;
        let (data, trees) = unsafe { (env::State::retain(ctor_get(out.0, 0)), info::lean_trees(ctor_get(out.0, 1))) };
        rt.elab().push_lean_info_trees(trees);
        *self.0.borrow_mut() = Diagnostic::Ready(data.clone());
        Ok(data)
    }
}

/// A Lean message, with the live environment it was logged in until its text is formatted (`render_texts`).
pub(in crate::elab) struct LeanMessage {
    message: env::State,
    environment: std::cell::Cell<Option<Rc<LiveEnvironment>>>,
}

impl LeanMessage {
    pub(crate) fn raw(&self) -> O { self.message.0 }
}
#[derive(Clone)]
pub(in crate::elab) struct LeanMessageLog(env::State);
/// The snapshot tasks Lean code logged (`Core.State.snapshotTasks`, `logSnapshotTask`), reported after the messages of
/// the log they were logged in, in the order logged (`report_task_logs`), as stock's frontend reports them.
#[derive(Clone)]
pub(in crate::elab) struct LeanSnapshotTasks(env::State);

/// The suspended Lean caller owns the state reference for the duration of the native call.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Caller { Core(O), Command(O) }

impl Caller {
    pub(super) fn cell(self) -> O { match self { Self::Core(cell) | Self::Command(cell) => cell } }

    fn get<C: Core>(self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        let fns = &rt.host.fns.messages;
        let get = match self { Self::Core(_) => fns.core_get, Self::Command(_) => fns.command_get };
        let state = unsafe { *cell_val(self.cell()) };
        Ok(env::State(rt.call_borrowing(get, &[state as u64])? as O))
    }

    fn set<C: Core>(self, rt: &mut Rt<MetaHost<C>>, log: LeanMessageLog) -> RuntimeResult<()> {
        let fns = &rt.host.fns.messages;
        let set = match self { Self::Core(_) => fns.core_set, Self::Command(_) => fns.command_set };
        self.update(rt, set, log.0.0)
    }

    fn get_tasks<C: Core>(self, rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
        let fns = &rt.host.fns.messages;
        let get = match self { Self::Core(_) => fns.core_tasks, Self::Command(_) => fns.command_tasks };
        let state = unsafe { *cell_val(self.cell()) };
        Ok(env::State(rt.call_borrowing(get, &[state as u64])? as O))
    }

    fn set_tasks<C: Core>(self, rt: &mut Rt<MetaHost<C>>, tasks: LeanSnapshotTasks) -> RuntimeResult<()> {
        let fns = &rt.host.fns.messages;
        let set = match self { Self::Core(_) => fns.core_set_tasks, Self::Command(_) => fns.command_set_tasks };
        self.update(rt, set, tasks.0.0)
    }

    /// The caller's state replaced by `set (state) (value)` (`value` borrowed).
    fn update<C: Core>(self, rt: &mut Rt<MetaHost<C>>, set: u32, value: O) -> RuntimeResult<()> {
        let cell = unsafe { cell_val(self.cell()) };
        let state = unsafe { *cell };
        let updated = rt.call_borrowing(set, &[state as u64, value as u64])? as O;
        unsafe { *cell = updated; }
        dec(state);
        Ok(())
    }
}

pub(super) struct SavedScope {
    caller: Option<Caller>,
    messages: MessageLog,
}

pub(super) fn enter<C: Core>(rt: &mut Rt<MetaHost<C>>, caller: Caller) -> SavedScope {
    SavedScope { caller: rt.host.message_scope.replace(caller), messages: std::mem::take(&mut rt.elab().messages) }
}

pub(super) fn leave<C: Core>(rt: &mut Rt<MetaHost<C>>, saved: SavedScope) -> RuntimeResult<()> {
    let caller = std::mem::replace(&mut rt.host.message_scope, saved.caller).expect("suspended Lean caller");
    let messages = std::mem::replace(&mut rt.elab().messages, saved.messages);
    if let Some(log) = messages.lean { caller.set(rt, log)?; }
    if let Some(tasks) = messages.snapshot_tasks { caller.set_tasks(rt, tasks)?; }
    Ok(())
}

/// The command's snapshot tasks as Lean code running now sees them: the native elaborator's, else its Lean caller's.
pub(super) fn current_snapshot_tasks<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
    if let Some(tasks) = &rt.elab().messages.snapshot_tasks { return Ok(tasks.0.clone()); }
    if let Some(caller) = rt.host.message_scope { return caller.get_tasks(rt); }
    Ok(env::State(lean_rt::prims::array::mk_array(&[])))
}

pub(super) fn current<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<env::State> {
    if let Some(log) = &rt.elab().messages.lean { return Ok(log.0.clone()); }
    if let Some(caller) = rt.host.message_scope { return caller.get(rt); }
    Ok(env::State(rt.call(rt.host.fns.messages.empty, &[])? as O))
}

/// The message log and snapshot tasks a suspended Lean callback resumed with ([`resume_core`]).
pub(super) struct Resumed {
    messages: env::State,
    tasks: env::State,
}

/// The message log and snapshot tasks Lean code running now starts from.
pub(super) fn current_logs<C: Core>(rt: &mut Rt<MetaHost<C>>) -> RuntimeResult<Resumed> {
    Ok(Resumed { messages: current(rt)?, tasks: current_snapshot_tasks(rt)? })
}

/// Expose native writes before re-entering a suspended Lean callback on its original state cell.
pub(super) fn resume_core<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: O) -> RuntimeResult<Resumed> {
    let caller = Caller::Core(cell);
    let messages = current(rt)?;
    if rt.host.message_scope != Some(caller) || rt.elab().messages.lean.is_some() {
        caller.set(rt, LeanMessageLog(messages.clone()))?;
    }
    let tasks = current_snapshot_tasks(rt)?;
    if rt.host.message_scope != Some(caller) || rt.elab().messages.snapshot_tasks.is_some() {
        caller.set_tasks(rt, LeanSnapshotTasks(tasks.clone()))?;
    }
    Ok(Resumed { messages, tasks })
}

pub(super) fn finish_core<C: Core>(rt: &mut Rt<MetaHost<C>>, initial: Resumed, cell: O) -> RuntimeResult<()> {
    let log = Caller::Core(cell).get(rt)?;
    if log.0 != initial.messages.0 {
        install(rt, log.0)?;
    }
    let tasks = Caller::Core(cell).get_tasks(rt)?;
    if tasks.0 != initial.tasks.0 {
        rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(tasks));
    }
    Ok(())
}

/// Run a diagnostic at its source location and keep the resulting message log and info leaves: its value, or the
/// exception it threw.
pub(super) fn run_frame<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: &crate::syntax::Syntax, lctx: crate::meta::Ctx, roots: &[Expr],
    run: impl FnOnce(&mut Rt<MetaHost<C>>, Ref<'_, lean_rt::views::FrameSpec>) -> RuntimeResult<Obj>,
) -> crate::meta::R<env::State> {
    let caller = rt.host.sync.suspend();
    let result = (|| {
        let ref_stx = syntax::to_lean(&mut rt.host, reference);
        let epoch0 = rt.host.exts.newest_epoch();
        let spec = frame::current_scope_spec(rt, frame::FrameIn { lctx, roots, ref_stx, command: false })?;
        let out = run(rt, spec.borrow())?;
        let env0 = env::State::retain(spec.borrow().env().raw());
        let out: Obj<lean_rt::views::EstOut<Any, Any, lean_rt::views::FrameOut<Any>>> =
            unsafe { out.cast() };
        let ran = frame::finish(rt, &env0, out, epoch0)?;
        Ok(ran.result().map(|value| env::State::retain(value.raw())).map_err(Clone::clone))
    })();
    rt.host.sync.resume(caller);
    result.unwrap_or_else(|t| Err(crate::meta::Ex::trap(t)))
}

impl<C: Core> Elab<C> {
    /// Lean's snapshot tasks `tasks` reported, each run to its end in the order logged: their trees' messages added
    /// to the log (`SnapshotTree.runAndReport`).
    pub(in crate::elab) fn report_snapshot_tasks(&mut self, tasks: LeanSnapshotTasks) -> Result<(), String> {
        let Some(mut meta) = Meta::enter(self) else { return Ok(()) };
        let rt = &mut meta.rt;
        let reported = (|| {
            let f = rt.host.fns.messages.snapshot_messages;
            let messages = env::State(rt.call_borrowing(f, &[tasks.0.0 as u64, bx(0) as u64])? as O);
            let n = unsafe { array_size(messages.0) };
            if n == 0 { return Ok(()); }
            let mut log = current(rt)?;
            for i in 0..n {
                let message = unsafe { array_get(messages.0, i) };
                log = env::State(rt.call_borrowing(rt.host.fns.messages.add, &[message as u64, log.0 as u64])? as O);
            }
            install(rt, log.0)
        })();
        drop(meta);
        reported.map_err(|Trap(t)| t)
    }

    /// Start the empty log of a speculative computation, including inside a Lean callback.
    pub(in crate::elab) fn isolate_messages(&mut self) -> R<()> {
        let mut log = MessageLog::default();
        if Meta::<C>::loaded() && let Some(mut meta) = Meta::enter(self)
            && meta.reentered() && meta.rt.host.message_scope.is_some()
        {
            let rt = &mut meta.rt;
            let empty = rt.call(rt.host.fns.messages.empty, &[]).map_err(|Trap(t)| crate::meta::Ex::error(t))?;
            log.lean = Some(LeanMessageLog(env::State(empty as O)));
            log.snapshot_tasks = Some(LeanSnapshotTasks(env::State(lean_rt::prims::array::mk_array(&[]))));
        }
        self.messages = log;
        Ok(())
    }

    /// Isolate the log of a snapshot task, as `wrapAsyncAsSnapshot` starts one: from the log so far with its messages
    /// reported, whose errors count for `has_errors` and which the task doesn't report again. Returns whether the
    /// task has a Lean caller.
    pub(in crate::elab) fn isolate_task_messages(&mut self) -> R<bool> {
        let mut log = MessageLog::default();
        log.reported_errors = has_errors(self)?;
        if Meta::<C>::loaded() && let Some(mut meta) = Meta::enter(self)
            && meta.reentered() && meta.rt.host.message_scope.is_some()
        {
            let rt = &mut meta.rt;
            let marked = (|| {
                let original = current(rt)?;
                let mark = fun(rt, "Lean.MessageLog.markAllReported");
                rt.call_borrowing(mark, &[original.0 as u64])
            })().map_err(|Trap(t)| crate::meta::Ex::error(t))?;
            log.lean = Some(LeanMessageLog(env::State(marked as O)));
            log.snapshot_tasks = Some(LeanSnapshotTasks(env::State(lean_rt::prims::array::mk_array(&[]))));
        }
        let lean_caller = log.lean.is_some();
        self.messages = log;
        Ok(lean_caller)
    }

    /// Return a completed native task to its Lean caller as a snapshot task.
    pub(in crate::elab) fn append_native_snapshot_task(&mut self, task: MessageLog) -> R<()> {
        let mut meta = Meta::enter(self).expect("a Lean snapshot task belongs to a live runtime");
        let rt = &mut meta.rt;
        let log = task.lean.expect("a Lean snapshot task has a Lean log");
        let children = task.snapshot_tasks.expect("a Lean snapshot task has a child task array");
        let appended = (|| {
            let tasks = current_snapshot_tasks(rt)?;
            let f = rt.host.fns.messages.append_native_task;
            let next = env::State(rt.call_borrowing(f, &[tasks.0 as u64, log.0.0 as u64, children.0.0 as u64, bx(0) as u64])? as O);
            if next.0 != tasks.0 {
                rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(next));
            }
            Ok(())
        })();
        appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
    }

    /// Append the messages a snapshot task logged ([`Self::isolate_task_messages`]) to the caller's log: those it
    /// didn't start with.
    pub(in crate::elab) fn append_task_messages(&mut self, task: MessageLog) -> R<()> {
        self.append_with(task, "Leap.appendTaskLog")
    }

    /// Append the messages of an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_messages(&mut self, branch: MessageLog) -> R<()> {
        self.append_with(branch, "Lean.MessageLog.append")
    }

    fn append_with(&mut self, branch: MessageLog, append: &str) -> R<()> {
        if branch.len() == 0 {
            return Ok(());
        }
        if let Some(log) = &branch.lean {
            let mut meta = Meta::enter(self).expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let appended = (|| {
                let original = current(rt)?;
                let append = fun(rt, append);
                let merged = env::State(rt.call_borrowing(append, &[original.0 as u64, log.0.0 as u64])? as O);
                install(rt, merged.0)
            })();
            drop(meta);
            appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
        } else {
            for m in branch.iter() {
                self.messages.push_shared(m.clone());
            }
            Ok(())
        }
    }

    /// Append the unreported warnings from an isolated log to the restored caller's log.
    pub(in crate::elab) fn append_warning_messages(&mut self, branch: MessageLog) -> R<()> {
        if !branch.iter().any(|m| m.severity == Severity::Warning) {
            return Ok(());
        }
        if let Some(log) = &branch.lean {
            let mut meta = Meta::enter(self).expect("a Lean message log belongs to a live runtime");
            let rt = &mut meta.rt;
            let appended = (|| {
                let original = current(rt)?;
                let filter = fun(rt, "Lean.MessageLog.getWarningMessages");
                let warnings = env::State(rt.call_borrowing(filter, &[log.0.0 as u64])? as O);
                let append = fun(rt, "Lean.MessageLog.append");
                let merged = env::State(rt.call_borrowing(append, &[original.0 as u64, warnings.0 as u64])? as O);
                install(rt, merged.0)
            })();
            drop(meta);
            appended.map_err(|Trap(t)| crate::meta::Ex::error(t))
        } else {
            for m in branch.iter().filter(|m| m.severity == Severity::Warning) {
                self.messages.push_shared(m.clone());
            }
            Ok(())
        }
    }
}

lean_rt::prim! {
    /// `Leap.currentMessages : BaseIO MessageLog`.
    pub(super) fn current_prim[C: Core](rt: MetaHost<C>, _w: lean_rt::typed::Erased) -> Obj {
        Ok(unsafe { Obj::from_raw(current(rt)?.into_object()) })
    }
}

pub(in crate::elab) fn has_errors<C: Core>(el: &mut Elab<C>) -> R<bool> {
    if el.messages.lean.is_some() { return Ok(el.messages.has_errors()); }
    if Meta::<C>::loaded() && let Some(mut meta) = Meta::enter(el)
        && meta.reentered() && let Some(caller) = meta.rt.host.message_scope
    {
        let rt = &mut meta.rt;
        let result = caller.get(rt).and_then(|log| rt.call_borrowing(rt.host.fns.messages.has_errors, &[log.0 as u64]));
        return result.map(|b| b != 0).map_err(|Trap(text)| crate::meta::Ex::error(text));
    }
    Ok(el.messages.has_errors())
}

/// Lean's message `message` (borrowed), logged in `environment`, for the native log, one Lean's log has `reported` or
/// not.
fn render<C: Core>(
    rt: &mut Rt<MetaHost<C>>, message: O, environment: &Rc<LiveEnvironment>, reported: bool,
) -> RuntimeResult<Rc<Message>> {
    let parts = rt.call_borrowing(rt.host.fns.messages.parts, &[message as u64])?;
    let result = env::State(parts as O);
    // `(severity, line, column, end position?, error name?, isSilent)`.
    let (severity, line, column, end, name, silent) = unsafe {
        let nat = |o| super::nat(o, "message position out of range");
        let rest = ctor_get(result.0, 1);
        let (line, rest) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let (column, rest) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let (end, rest) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let (name, silent) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let end = if is_scalar(end) { None } else {
            let p = ctor_get(end, 0);
            Some((nat(ctor_get(p, 0))?, nat(ctor_get(p, 1))?))
        };
        let name = (!is_scalar(name)).then(|| str_ref(ctor_get(name, 0)).to_owned());
        (super::nat::<u8>(ctor_get(result.0, 0), "invalid MessageSeverity")?, nat(line)?, nat(column)?, end, name, unbx(silent) != 0)
    };
    let severity = match severity {
        0 => Severity::Information, 1 => Severity::Warning, 2 => Severity::Error,
        _ => return Err(Trap("invalid MessageSeverity".into())),
    };
    let flags = unsafe { extract_message_flags(message) };
    let lean = Some(LeanMessage { message: env::State::retain(message), environment: Some(environment.clone()).into() });
    Ok(Rc::new(Message { severity, line, column, end, name, silent, flags, text: Default::default(), lean, reported }))
}

/// Compare a Lean `Name` object against dot-separated string components (outermost first).
unsafe fn lean_name_matches(mut o: O, parts: &[&str]) -> bool {
    for &part in parts.iter().rev() {
        if is_scalar(o) || unsafe { tag(o) } != 1 {
            return false;
        }
        let s = unsafe { str_ref(ctor_get(o, 1)) };
        if s != part {
            return false;
        }
        o = unsafe { ctor_get(o, 0) };
    }
    is_scalar(o)
}

/// Extract `keepFullRange` and `MessageData` diagnostic tags (`Tactic.unsolvedGoals`,
/// `goalsAccomplished`, `Lean.Linter.deprecatedAttr`, `linter.unusedVariables`) from a `Lean.Message`.
unsafe fn extract_message_flags(message: O) -> crate::elab::log::MessageFlags {
    use crate::elab::log::MessageFlags;
    if is_scalar(message) {
        return MessageFlags::default();
    }
    let keep_full_range = unsafe { *(ctor_scalar(message, 5, 0) as *const u8) != 0 };
    let mut flags = MessageFlags { keep_full_range, ..Default::default() };
    let mut stack = vec![unsafe { ctor_get(message, 4) }];
    let mut steps = 0usize;
    while let Some(node) = stack.pop() {
        if is_scalar(node) || steps >= 4096 {
            continue;
        }
        steps += 1;
        match unsafe { tag(node) } {
            // ofWidget(wi, d), withContext(ctx, d), withNamingContext(nctx, d), nest(n, d), ofOriginatingSyntax(stx, d)
            2 | 3 | 4 | 5 | 11 => stack.push(unsafe { ctor_get(node, 1) }),
            // group(d)
            6 => stack.push(unsafe { ctor_get(node, 0) }),
            // compose(d1, d2)
            7 => {
                stack.push(unsafe { ctor_get(node, 1) });
                stack.push(unsafe { ctor_get(node, 0) });
            }
            // tagged(name, d)
            8 => {
                let name = unsafe { ctor_get(node, 0) };
                if unsafe { lean_name_matches(name, &["Tactic", "unsolvedGoals"]) } {
                    flags.unsolved_goals = true;
                } else if unsafe { lean_name_matches(name, &["goalsAccomplished"]) } {
                    flags.goals_accomplished = true;
                } else if unsafe { lean_name_matches(name, &["Lean", "Linter", "deprecatedAttr"]) } {
                    flags.deprecated = true;
                } else if unsafe { lean_name_matches(name, &["linter", "unusedVariables"]) } {
                    flags.unused_variable = true;
                } else if unsafe { lean_name_matches(name, &["hasSorry"]) } {
                    flags.has_sorry = true;
                }
                stack.push(unsafe { ctor_get(node, 1) });
            }
            // trace(data, header, children)
            9 => {
                stack.push(unsafe { ctor_get(node, 1) });
                let children = unsafe { ctor_get(node, 2) };
                if !is_scalar(children) {
                    let n = unsafe { array_size(children) };
                    for i in 0..n {
                        stack.push(unsafe { array_get(children, i) });
                    }
                }
            }
            _ => {}
        }
    }
    flags
}

/// Format the texts of the native log's messages that have none yet (`Leap.messageText`), as Lean formats a logged
/// message only when it is reported: a message a backtracking point drops is never formatted. Each is formatted in the
/// live environment it was logged in, which its environment objects read as they did then, as Lean's message keeps
/// its environment value. A formatter that fails leaves its error as the text, as `messageText` does for an `IO` error.
pub(super) fn render_texts<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    let unrendered: Vec<Rc<Message>> = rt.elab().messages.iter().filter(|m| m.text.get().is_none()).cloned().collect();
    for m in unrendered {
        let lean = m.lean.as_ref().expect("a message without text is Lean's");
        let environment = lean.environment.take().expect("an unformatted message keeps its environment");
        let text = environment.with(rt, |rt| rt.call_borrowing(rt.host.fns.messages.text, &[lean.message.0 as u64, bx(0) as u64]));
        let text = match text {
            Ok(text) => { let text = env::State(text as O); unsafe { str_ref(text.0) }.to_owned() }
            Err(Trap(e)) => e,
        };
        m.text.set(text).expect("the message's text is unset");
    }
}

/// Lean's `MessageLog` as the native log mirrors it: `reported ++ unreported`, two `PersistentArray`s.
mod sequence {
    use lean_rt::interp::{R, Trap};
    use lean_rt::obj::*;
    use super::super::nat;

    const BRANCH_BITS: usize = 5;

    fn size(pa: O) -> R<usize> { nat(unsafe { ctor_get(pa, 2) }, "message log size out of range") }
    fn tail_offset(pa: O) -> R<usize> { nat(unsafe { ctor_get(pa, 3) }, "message log tail offset out of range") }
    fn shift(pa: O) -> usize { unsafe { *(ctor_scalar(pa, 4, 0) as *const usize) } }
    fn children(node: O) -> O { unsafe { ctor_get(node, 0) } }

    /// Element `i` of a `PersistentArray` (borrowed).
    fn get(pa: O, i: usize) -> R<O> {
        unsafe {
            let offset = tail_offset(pa)?;
            if i >= offset { return Ok(array_get(ctor_get(pa, 1), i - offset)); }
            let (mut node, mut shift) = (ctor_get(pa, 0), shift(pa));
            while tag(node) == 0 {
                node = array_get(children(node), (i >> shift) & ((1 << BRANCH_BITS) - 1));
                shift -= BRANCH_BITS;
            }
            Ok(array_get(children(node), i & ((1 << BRANCH_BITS) - 1)))
        }
    }

    /// How many leading elements, of the first `limit`, the trees `a` and `b` (borrowed, both at `shift`) share.
    /// Physically equal subtrees are not visited.
    fn tree_prefix(a: O, b: O, shift: usize, limit: usize) -> usize {
        if a == b || limit == 0 { return limit; }
        unsafe {
            let (xs, ys) = (children(a), children(b));
            if tag(a) != 0 {
                return (0..limit).take_while(|&i| array_get(xs, i) == array_get(ys, i)).count();
            }
            let span = 1 << shift;
            let mut shared = 0;
            for i in 0..array_size(xs).min(array_size(ys)) {
                let want = (limit - shared).min(span);
                if want == 0 { break; }
                let got = tree_prefix(array_get(xs, i), array_get(ys, i), shift - BRANCH_BITS, want);
                shared += got;
                if got < want { break; }
            }
            shared
        }
    }

    /// How many leading elements the `PersistentArray`s `a` and `b` (borrowed) share: subtrees they share physically
    /// are skipped, so an array grown from another by pushes compares in logarithmic time.
    fn array_prefix(a: O, b: O) -> R<usize> {
        if a == b { return size(a); }
        let limit = tail_offset(a)?.min(tail_offset(b)?);
        let (mut ra, mut sa, mut rb, mut sb) = unsafe { (ctor_get(a, 0), shift(a), ctor_get(b, 0), shift(b)) };
        // The deeper tree's leftmost subtree at the other's height holds the same leading elements.
        while sa > sb { ra = unsafe { array_get(children(ra), 0) }; sa -= BRANCH_BITS; }
        while sb > sa { rb = unsafe { array_get(children(rb), 0) }; sb -= BRANCH_BITS; }
        let mut shared = if limit == 0 { 0 } else { tree_prefix(ra, rb, sa, limit) };
        if shared < limit { return Ok(shared); }
        let end = size(a)?.min(size(b)?);
        while shared < end && get(a, shared)? == get(b, shared)? { shared += 1; }
        Ok(shared)
    }

    /// How many of a `MessageLog`'s (borrowed) messages are reported.
    pub(super) fn reported_len(log: O) -> R<usize> { unsafe { size(ctor_get(log, 0)) } }

    /// The length of a `MessageLog` (borrowed).
    pub(super) fn len(log: O) -> R<usize> {
        unsafe { add_sizes(size(ctor_get(log, 0))?, size(ctor_get(log, 1))?) }
    }

    fn add_sizes(a: usize, b: usize) -> R<usize> {
        a.checked_add(b).ok_or_else(|| Trap("message log size out of range".into()))
    }

    /// Message `i` of a `MessageLog` (borrowed).
    pub(super) fn message(log: O, i: usize) -> R<O> {
        let reported = unsafe { ctor_get(log, 0) };
        let n = size(reported)?;
        if i < n { get(reported, i) } else { get(unsafe { ctor_get(log, 1) }, i - n) }
    }

    /// How many leading messages the logs `a` and `b` (borrowed) share.
    pub(super) fn prefix(a: O, b: O) -> R<usize> {
        let (ra, rb) = unsafe { (ctor_get(a, 0), ctor_get(b, 0)) };
        if ra == rb { return add_sizes(size(ra)?, array_prefix(unsafe { ctor_get(a, 1) }, unsafe { ctor_get(b, 1) })?); }
        let shared = array_prefix(ra, rb)?;
        if shared < size(ra)? && shared < size(rb)? { return Ok(shared); }
        // One log's reported messages continue in the other's unreported ones (`markAllReported`, say).
        let end = len(a)?.min(len(b)?);
        for i in shared..end {
            if message(a, i)? != message(b, i)? { return Ok(i); }
        }
        Ok(end)
    }
}

/// Format a message using its saved Lean contexts. Assignments made by recovery in the
/// current native context are outside the formatter's reader.
pub(super) fn format_message<C: Core>(rt: &mut Rt<MetaHost<C>>, args: &[u64]) -> RuntimeResult<u64> {
    if !rt.host.has_elab() || rt.host.formatting_message {
        return rt.fallback(args);
    }
    rt.host.formatting_message = true;
    let result = state::isolated_metavariables(rt, |rt| rt.fallback(args));
    rt.host.formatting_message = false;
    result
}

/// Make `log` (borrowed) the native log's Lean log. The messages it shares with the current Lean log, in order from
/// the start, keep their native entries; each later one is retained and rendered.
fn install<C: Core>(rt: &mut Rt<MetaHost<C>>, log: O) -> RuntimeResult<()> {
    let mut updated = rt.elab().messages.clone();
    let shared = match &updated.lean {
        Some(previous) => sequence::prefix(previous.0.0, log)?.min(updated.len()),
        None => 0,
    };
    updated.truncate(shared);
    // A log's messages are its only parts that can hold declaration-local handles: lazy printers can close over them,
    // including through a saved metavariable context.
    let mut log = env::State::retain(log);
    let environment = logging_environment(rt);
    for i in shared..sequence::len(log.0)? {
        let message = sequence::message(log.0, i)?;
        let kept = env::State(env::publish_value(rt, message)?);
        if kept.0 != message {
            let index = env::State(lean_rt::prims::num::mk_nat_u64(i as u64));
            log = env::State(rt.call_borrowing(rt.host.fns.messages.set, &[log.0 as u64, index.0 as u64, kept.0 as u64])? as O);
        }
        updated.push_shared(render(rt, kept.0, &environment, i < sequence::reported_len(log.0)?)?);
    }
    updated.lean = Some(LeanMessageLog(log));
    rt.elab().messages = updated;
    Ok(())
}

lean_rt::prim! {
    pub(super) fn render_captured_prim[C: Core](rt: MetaHost<C>, render: Obj, ctx: Obj, _w: lean_rt::typed::Erased) -> Obj {
        state::isolated(rt, |rt| {
            let result = rt.apply(render.into_raw(), &[ctx.into_raw(), bx(0)])?;
            let result = env::State(result);
            env::retain_value(rt, result.ref_handle())
        })
    }
}

lean_rt::prim! {
    /// `Leap.currentSnapshotTasks : BaseIO (Array (SnapshotTask SnapshotTree))`.
    pub(super) fn current_snapshot_tasks_prim[C: Core](rt: MetaHost<C>, _w: lean_rt::typed::Erased) -> Obj {
        Ok(unsafe { Obj::from_raw(current_snapshot_tasks(rt)?.into_object()) })
    }
}

lean_rt::prim! {
    /// `Leap.commitSnapshotTasks (initial final) : BaseIO Unit`.
    pub(super) fn commit_snapshot_tasks_prim[C: Core](rt: MetaHost<C>, initial: Obj, last: Obj, _w: lean_rt::typed::Erased) -> Obj {
        if !initial.borrow().same(last.borrow()) {
            rt.elab().messages.snapshot_tasks = Some(LeanSnapshotTasks(env::State(last.into_raw())));
        }
        Ok(Obj::scalar(0))
    }
}

lean_rt::prim! {
    /// `Leap.commitMessages (initial final) : BaseIO Unit`.
    pub(super) fn commit_prim[C: Core](rt: MetaHost<C>, initial: Obj, last: Obj, _w: lean_rt::typed::Erased) -> Obj {
        // Governs only the cost of importing a new immutable value. Equal contents at two addresses
        // take the same path as a changed log and produce the same messages.
        if !initial.borrow().same(last.borrow()) {
            install(rt, last.borrow().raw())?;
        }
        Ok(Obj::scalar(0))
    }
}

/// The text of `msg`: a Lean exception's formatted on first use (`StructuredMessage::text`).
pub(super) fn error_text<'a, C: Core>(rt: &mut Rt<MetaHost<C>>, msg: &'a crate::meta::ErrMsg) -> &'a str {
    msg.text_or_format(|data| data.text(rt))
}

/// What `ex` says, for a failure that is not an elaboration error (a diagnostic's renderer that threw, a trace).
pub(super) fn ex_text<C: Core>(rt: &mut Rt<MetaHost<C>>, ex: &crate::meta::Ex) -> String {
    match ex {
        crate::meta::Ex::Error(msg) => error_text(rt, msg).to_owned(),
        ex => format!("{ex:?}"),
    }
}

/// The live environment a message logged now is formatted in: a Lean exception's that native code logs, the one it was
/// thrown in; else the current one.
fn logging_environment<C: Core>(rt: &mut Rt<MetaHost<C>>) -> Rc<LiveEnvironment> {
    match &rt.host.thrown_environment {
        Some(environment) => environment.clone(),
        None => Rc::new(LiveEnvironment::capture(&mut rt.host.exts)),
    }
}

/// Run `log`, which logs `data`'s message, with its messages formatted in the environment `data` was thrown in.
pub(super) fn logging<C: Core, T>(rt: &mut Rt<MetaHost<C>>, data: &StructuredMessage, log: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let outer = std::mem::replace(&mut rt.host.thrown_environment, data.environment());
    let out = log(rt);
    rt.host.thrown_environment = outer;
    out
}

pub(super) fn append<C: Core>(rt: &mut Rt<MetaHost<C>>, message: O) -> RuntimeResult<()> {
    let old = current(rt)?;
    let new = env::State(rt.call_borrowing(rt.host.fns.messages.add, &[message as u64, old.0 as u64])? as O);
    // On a callback's first write its caller can already have messages of its own.
    if rt.host.message_scope.is_some() && rt.elab().messages.lean.is_none() {
        return install(rt, new.0);
    }
    let environment = logging_environment(rt);
    let item = render(rt, message, &environment, false)?;
    let log = &mut rt.elab().messages;
    log.push_shared(item);
    log.lean = Some(LeanMessageLog(new));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{env::{Env, Store}, syntax::{Info, Node, Syntax}};

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn projection_error_keeps_the_inference_telescope_and_unsolved_type() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::meta::{Ctx, Ex, Meta as Native};
            use crate::meta::msg_data::MsgData;
            use crate::expr::{BI, E};
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            el.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Projection.lean", "example").unwrap();
            let ty = el.m.new_type_mvar();
            let E::MVar(id) = el.m.st.get(ty) else { unreachable!() };
            let name = el.m.n("operand");
            let operand = el.m.push_local(name, ty, None, BI::Default, false);
            let struct_name = el.m.n("Prod");
            let proj = el.m.st.proj(struct_name, 0, operand);
            let expected = el.message_from_parts(vec![
                MsgData::Text("invalid projection".into()), MsgData::Indent(proj),
                MsgData::Text("\nfrom type".into()), MsgData::Indent(ty),
            ]);
            let Ex::Error(actual) = el.m.infer(proj).unwrap_err() else { panic!("expected projection error") };
            {
                let data = actual.structure().expect("structured projection error");
                let message = data.0.borrow();
                let Diagnostic::Native(reader, msg) = &*message else { panic!("expected native diagnostic") };
                let roots = msg.roots(el.m.st());
                let ctx = reader.project(&mut el.m, &roots);
                assert_eq!(ctx.local, el.m.lctx());
                assert!(ctx.exprs.iter().any(|(i, _, val, _)| *i == id && val.is_none()));
            }
            el.m.set_lctx(Ctx(0));
            let prop = el.m.st.prop();
            el.m.assign(id, prop);
            el.log_at(&Syntax::missing(), Severity::Error, expected).unwrap();
            el.log_at(&Syntax::missing(), Severity::Error, actual).unwrap();
            let errors = el.command_logged_errors();
            assert_eq!(errors.len(), 2);
            assert!(errors[0].contains("invalid projection"), "{}", errors[0]);
            assert_eq!(errors[0], errors[1]);
            assert_eq!(el.m.assignment(id), Some(prop));
            assert_eq!(el.m.lctx(), Ctx(0));
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn delayed_native_message_keeps_expression_and_universe_assignments() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::meta::{LeanThrow, MKind, Msg};
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            // The fixture has an empty environment; raw printing needs only the captured expressions.
            el.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Capture.lean", "test").unwrap();
            let prop = el.m.st.prop();
            let u = el.m.new_lmvar();
            let crate::level::LNode::MVar(uid) = el.m.st.lv.get(u) else { unreachable!() };
            let sort = el.m.st.sort(u);
            let var = el.m.new_mvar(sort, MKind::Natural);
            let crate::expr::E::MVar(id) = el.m.st.get(var) else { unreachable!() };
            let capture = |el: &mut Elab<Native>| el.structured_message("annotation mismatch".to_owned(),
                Msg::Throw { lean: LeanThrow::IntroAnnotation, args: vec![var, sort, prop] });
            let record = |el: &mut Elab<Native>, msg: crate::meta::ErrMsg| {
                assert!(msg.structure().is_some(), "{msg:?}");
                el.log_at(&Syntax::missing(), Severity::Error, msg).unwrap();
                el.command_logged_errors().pop().unwrap()
            };
            let early = capture(&mut el);
            let across_reset = capture(&mut el);
            let wrapped = el.with_rewrite_diagnostic(across_reset.clone(), "Leap.withInstancesNote", &[sort]);
            assert!(matches!(&*across_reset.structure().unwrap().0.borrow(), Diagnostic::Deferred(_)));
            let capture_before = capture(&mut el);
            let unassigned = record(&mut el, capture_before);
            let base = el.m.save();
            let one = el.m.st.lv.succ(crate::level::Level(0));
            el.m.lassign_set(uid, one);
            let with_level = capture(&mut el);
            let capture_level = capture(&mut el);
            let assigned_level = record(&mut el, capture_level);
            el.m.assign(id, prop);
            let late = capture(&mut el);
            let across_rollback = capture(&mut el);
            let capture_both = capture(&mut el);
            let assigned_both = record(&mut el, capture_both);
            assert_ne!(unassigned, assigned_level);
            assert_ne!(assigned_level, assigned_both);
            assert_eq!(record(&mut el, early.clone()), unassigned);
            assert_eq!(record(&mut el, with_level), assigned_level);
            assert_eq!(record(&mut el, late), assigned_both);
            assert_eq!(el.m.assignment(id), Some(prop));
            let assigned = el.m.lassignment(uid).unwrap();
            let crate::level::LNode::Succ(zero) = el.m.st.lv.get(assigned) else { panic!("expected universe one") };
            assert_eq!(el.m.st.lv.get(zero), crate::level::LNode::Zero);
            el.m.restore(base);
            assert_eq!(el.m.assignment(id), None);
            assert_eq!(el.m.lassignment(uid), None);
            assert_eq!(record(&mut el, across_rollback), assigned_both);
            el.reset();
            assert_eq!(record(&mut el, wrapped), unassigned);
            assert_eq!(record(&mut el, across_reset), unassigned);
            assert_eq!(record(&mut el, early), unassigned);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn native_log_uses_lean_file_positions_options_and_forwarding() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            diagnostic_file(&mut el, "Diagnostic.lean", "α\nβγz").unwrap();
            let r = Syntax::with_info(Node::Atom("z".into()), Info::Synth { pos: 7, end: 8, canonical: true });
            let err = el.with_ref(&r, |_| crate::meta::err::<()>("term failed")).unwrap_err();
            el.scope.options.push(("warningAsError".into(), "true".into()));
            el.with_ref(&r, |el| el.log_at(&Syntax::missing(), Severity::Warning, "warning".into())).unwrap();

            let mut meta = Meta::enter(&mut el).unwrap();
            let rt = &mut meta.rt;
            let spec = env::State(frame::spec(rt, frame::FrameIn {
                lctx: crate::meta::Ctx(0), roots: &[], ref_stx: bx(0), command: false,
            }).unwrap().into_raw());
            let init = fun(rt, "Leap.FrameSpec.coreState");
            let state = rt.call_borrowing(init, &[spec.0 as u64, bx(0) as u64]).unwrap() as O;
            let cell = env::State(unsafe { alloc_cell(REF, state, bx(0)) });
            let caller = Caller::Core(cell.0);
            let before = current(rt).unwrap();
            let saved = enter(rt, caller);
            assert_eq!(current(rt).unwrap().0, before.0);
            assert!(rt.elab().has_errors().unwrap());
            let unreported = fun(rt, "Lean.MessageLog.toArray");
            let rows = env::State(rt.call_borrowing(unreported, &[before.0 as u64]).unwrap() as O);
            assert_eq!(unsafe { array_size(rows.0) }, 1);

            let checkpoint = rt.elab().save_elab();
            let mark = fun(rt, "Lean.MessageLog.markAllReported");
            let reported = env::State(rt.call_borrowing(mark, &[before.0 as u64]).unwrap() as O);
            install(rt, reported.0).unwrap();
            assert!(rt.elab().has_errors().unwrap());
            let now = current(rt).unwrap();
            let rows = env::State(rt.call_borrowing(unreported, &[now.0 as u64]).unwrap() as O);
            assert_eq!(unsafe { array_size(rows.0) }, 0);
            let empty = env::State(rt.call(rt.host.fns.messages.empty, &[]).unwrap() as O);
            install(rt, empty.0).unwrap();
            assert!(!rt.elab().has_errors().unwrap());
            rt.elab().restore_elab(&checkpoint);
            assert_eq!(current(rt).unwrap().0, before.0);
            rt.elab().log_exception(&err).unwrap();
            let after = current(rt).unwrap();
            leave(rt, saved).unwrap();
            assert_eq!(caller.get(rt).unwrap().0, after.0);
            assert_eq!(current(rt).unwrap().0, before.0);

            install(rt, after.0).unwrap();
            drop(meta);
            assert_eq!(el.command_logged_errors(), ["warning", "term failed"]);
            assert_eq!(el.take_module_messages(), ["2:2-2:3: error: warning", "2:2-2:3: error: term failed"]);
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with LeapMeta"]
    fn thrown_message_stays_live_until_observed_or_frozen() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::expr::BI;
            type Native = crate::meta::Meta;
            set_imports(&["Lean".into()]);
            let mut el = Elab::new(Native::new(Store::empty(), Env::new(Vec::new()), Default::default()));
            el.scope.options.push(("pp.raw".into(), "true".into()));
            diagnostic_file(&mut el, "Thrown.lean", "test").unwrap();

            let prop = el.m.st.prop();
            let local_x_name = el.m.n("local_x");
            let local_x = el.m.push_local(local_x_name, prop, None, BI::Default, false);

            let (surviving, from_isolated, expected_surviving, expected_isolated) = {
                let mut meta = Meta::enter(&mut el).unwrap();
                let rt = &mut meta.rt;
                let of_expr = fun(rt, "Lean.MessageData.ofExpr");

                let x_handle = handles::expr(&mut rt.host, local_x);
                assert_eq!(unsafe { handles::handle_kind(x_handle.borrow().raw()) }, handles::K_EXPR);
                assert_ne!(unsafe { external_data(x_handle.borrow().raw()) } & handles::LOCAL, 0);
                let x_msg_data = env::State(rt.call_borrowing(of_expr, &[x_handle.borrow().raw() as u64]).unwrap() as O);

                // A discarded backtracking exception stays LiveThrown without copying and is pruned on drop.
                let discarded = StructuredMessage::thrown(rt, x_msg_data.ref_handle()).unwrap();
                assert!(matches!(&*discarded.0.borrow(), Diagnostic::LiveThrown(..)));
                assert!(rt.elab().pending_diagnostics.has_live());
                drop(discarded);
                assert!(!rt.elab().pending_diagnostics.has_live());

                // A surviving exception stays LiveThrown until observed or frozen at declaration teardown.
                let surviving = StructuredMessage::thrown(rt, x_msg_data.ref_handle()).unwrap();
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));

                // Formatting a second copy while live gives the baseline expected output.
                let observed_live = StructuredMessage::thrown(rt, x_msg_data.ref_handle()).unwrap();
                let expected_surviving = observed_live.text(rt);
                assert!(matches!(&*observed_live.0.borrow(), Diagnostic::Thrown(..)));
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));

                // A thrown exception escaping `state::isolated` is materialized before `isolated`'s handles die.
                let (from_isolated, expected_isolated) = state::isolated(rt, |rt| {
                    let p = rt.elab().m.st.prop();
                    let inner_mvar = rt.elab().m.new_mvar(p, crate::meta::MKind::Natural);
                    let m_handle = handles::expr(&mut rt.host, inner_mvar);
                    assert_ne!(unsafe { external_data(m_handle.borrow().raw()) } & handles::LOCAL, 0);
                    let m_msg_data = env::State(rt.call_borrowing(of_expr, &[m_handle.borrow().raw() as u64])? as O);
                    let msg = StructuredMessage::thrown(rt, m_msg_data.ref_handle())?;
                    assert!(matches!(&*msg.0.borrow(), Diagnostic::LiveThrown(..)));
                    let expected = StructuredMessage::thrown(rt, m_msg_data.ref_handle())?.text(rt);
                    Ok((msg, expected))
                }).unwrap();
                assert!(matches!(&*from_isolated.0.borrow(), Diagnostic::Thrown(..)));
                assert!(matches!(&*surviving.0.borrow(), Diagnostic::LiveThrown(..)));
                (surviving, from_isolated, expected_surviving, expected_isolated)
            };

            // Declaration teardown freezes surviving LiveThrown diagnostics before `m.reset()` / `hs.end_declaration()`.
            el.reset();
            assert!(matches!(&*surviving.0.borrow(), Diagnostic::Thrown(..)));

            let mut meta = Meta::enter(&mut el).unwrap();
            let rt = &mut meta.rt;
            assert_eq!(surviving.text(rt), expected_surviving);
            assert_eq!(from_isolated.text(rt), expected_isolated);
            assert!(!expected_surviving.is_empty());
            assert!(!expected_isolated.is_empty());
        }).unwrap().join().unwrap();
    }
}
