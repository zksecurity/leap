//! Options at native/Lean entry points and re-entry: source scopes extend the enclosing Lean snapshot.
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, env};
use crate::core::Core;
use crate::elab::Elab;
use lean_rt::interp::{Host, R, Rt};
use lean_rt::obj::*;
use lean_rt::typed::Erased;
use lean_rt::view::{IoResult, Str};
use lean_rt::views as lean;
use std::{cell::Cell, rc::Rc};

thread_local! {
    // Native elaboration re-enters the interpreter through its thread-local pointer. Keep this snapshot
    // outside the borrowed runtime so its installation remains observable across native calls.
    // With the count of Lean snapshots made when it was installed: a scope's snapshot made later already has it.
    static INHERITED: Cell<Option<(O, usize, u64)>> = const { Cell::new(None) };
    // How many scope snapshots Lean's commands gave back (`ScopeOptions::forwarded`).
    static SNAPSHOTS: Cell<u64> = const { Cell::new(0) };
    static SMART_UNFOLDING: env::State = env::State(lean_rt::images::mk_name("smartUnfolding"));
}

/// The direct reader matters for commands such as `#reduce` that set this option via `withTheReader`.
pub(super) fn smart_unfolding(core: O) -> bool {
    let opts = unsafe { ctor_get(ctor_get(core, 0), 2) }; // Core.Context.Cold.options
    SMART_UNFOLDING.with(|key| bool_value(opts, key.0, 1) != 0)
}

/// The Lean option reader inherited by a native term and the extent of its source option scope.
pub(in crate::elab) struct SavedOptions(Option<(env::State, usize, u64)>);

impl std::fmt::Debug for SavedOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("SavedOptions").field(&self.0.as_ref().map(|(_, from, _)| from)).finish()
    }
}

impl SavedOptions {
    pub(in crate::elab) fn capture() -> Self {
        Self(INHERITED.get().map(|(opts, from, seq)| (env::State::retain(opts), from, seq)))
    }

    pub(in crate::elab) fn with<T>(&self, f: impl FnOnce() -> T) -> T {
        let outer = INHERITED.replace(self.0.as_ref().map(|(opts, from, seq)| (opts.0, *from, *seq)));
        let r = f();
        INHERITED.set(outer);
        r
    }
}

/// A command scope's native settings and the immutable Lean Options they project.
#[derive(Clone, Default)]
pub struct ScopeOptions {
    entries: Rc<Vec<(String, String)>>,
    /// The Lean options the scope's first entries project, with how many, and their place among the snapshots.
    snapshot: Option<(env::State, usize, u64)>,
}

/// A command scope's options with its Lean snapshot published for a proof runtime.
pub(in crate::elab) struct BranchScopeOptions {
    entries: Vec<(String, String)>,
    snapshot: Option<(PublishedObj<lean_rt::views::Options>, usize, u64)>,
    inherited: Option<(PublishedObj<lean_rt::views::Options>, usize, u64)>,
}

impl BranchScopeOptions {
    /// Capture the same command scope and inherited reader that `caller_scope` observes on this thread.
    pub(in crate::elab) fn capture<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Self> {
        let scope = rt.elab().scope.options.clone();
        let mut publish = |value: O| -> R<PublishedObj<lean_rt::views::Options>> {
            let lasting = <MetaHost<C> as Host>::retain_cell_value(rt, value, bx(0))?;
            // Options contain DataValues, with no local handles or runtime-specific payloads. Conversion certifies
            // the object before shared reference counting is enabled.
            let shared = unsafe { PublishedObj::new(Obj::from_raw(lasting).cast()) };
            Ok(shared)
        };
        let snapshot = scope.snapshot.as_ref().map(|(value, prefix, seq)| {
            publish(value.0).map(|shared| (shared, *prefix, *seq))
        }).transpose()?;
        let inherited = INHERITED.get().map(|(value, from, seq)| {
            publish(value).map(|shared| (shared, from, seq))
        }).transpose()?;
        Ok(Self { entries: scope.entries.as_ref().clone(), snapshot, inherited })
    }

    pub(in crate::elab) fn install(self) -> (ScopeOptions, SavedOptions) {
        let scope_seq = self.snapshot.as_ref().map(|(_, _, seq)| *seq);
        let inherited_seq = self.inherited.as_ref().map(|(_, _, seq)| *seq);
        let first = SNAPSHOTS.get() + 1;
        // `with_snapshot` ties with the last forwarded scope and wins that tie in `caller_scope`.
        let scope_next = first + u64::from(matches!((scope_seq, inherited_seq), (Some(s), Some(i)) if s > i));
        let inherited_next = first + u64::from(matches!((scope_seq, inherited_seq), (Some(s), Some(i)) if i > s));
        if scope_seq.is_some() || inherited_seq.is_some() {
            SNAPSHOTS.set(scope_next.max(inherited_next));
        }
        let snapshot = self.snapshot.map(|(value, prefix, _)| {
            (env::State(value.into_obj().into_raw()), prefix, scope_next)
        });
        let inherited = self.inherited.map(|(value, from, _)| {
            (env::State(value.into_obj().into_raw()), from, inherited_next)
        });
        (ScopeOptions { entries: Rc::new(self.entries), snapshot }, SavedOptions(inherited))
    }
}

impl std::fmt::Debug for ScopeOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.entries.fmt(f)
    }
}

impl ScopeOptions {
    pub(super) fn forwarded(options: Ref<'_, lean_rt::views::Options>, entries: Vec<(String, String)>) -> Self {
        let seq = SNAPSHOTS.get() + 1;
        SNAPSHOTS.set(seq);
        let snapshot = Some((env::State::retain(options.raw()), entries.len(), seq));
        Self { entries: Rc::new(entries), snapshot }
    }

    fn source(&self) -> &[(String, String)] {
        let start = self.snapshot.as_ref().map_or(0, |(_, prefix, _)| *prefix);
        &self.entries[start..]
    }

    pub(in crate::elab) fn iter(&self) -> std::slice::Iter<'_, (String, String)> {
        self.entries.iter()
    }

    pub(in crate::elab) fn push(&mut self, setting: (String, String)) {
        Rc::make_mut(&mut self.entries).push(setting);
    }

    pub(in crate::elab) fn pop(&mut self) {
        Rc::make_mut(&mut self.entries).pop();
    }
}

/// `NameMap` lookup in the immutable tree selected by the caller.
fn find<'a, V>(mut tree: Ref<'a, lean::TreeImpl<lean::Name, V>>, key: Ref<'_, lean::Name>) -> Option<Ref<'a, V>> {
    loop {
        let lean::TreeImplView::Inner(node) = tree.view() else { return None };
        match lean_rt::name::name_quick_cmp(key.erase(), node.k().erase()) {
            std::cmp::Ordering::Less => tree = node.l(),
            std::cmp::Ordering::Greater => tree = node.r(),
            std::cmp::Ordering::Equal => return Some(node.v()),
        }
    }
}

/// `getOptionDecl name`: `OptionDecls` uses a name tree ordered by `Name.quickCmp`; read its current root on every
/// query.
fn declaration_in<C: Core>(rt: &mut Rt<MetaHost<C>>, name: Ref<'_, lean::Name>) -> R<Obj<IoResult<Any>>> {
    let registry = match lean_rt::calls::get_option_decls(rt, Erased)?.into_result() {
        Ok(registry) => registry,
        Err(e) => return Ok(Obj::<IoResult<Any>>::error(e)),
    };
    if let Some(value) = find(registry.borrow(), name) {
        return Ok(Obj::<IoResult<Any>>::ok(value.to_owned()));
    }
    let text = lean_rt::calls::name_to_string(rt, name.to_owned(), true)?;
    // SAFETY: an `IO` error result.
    Ok(unsafe { Obj::from_raw(lean_rt::prims::sys::io_error_msg(&format!("Unknown option `{}`", text.borrow().as_str()))).cast() })
}

/// The `Bool` option `name` of `opts`, or `default`.
pub(super) fn bool_in(opts: Ref<'_, lean::Options>, name: Ref<'_, lean::Name>, default: bool) -> bool {
    match find(opts.map(), name).map(|v| v.view()) {
        Some(lean::DataValueView::OfBool(b)) => b.v(),
        _ => default,
    }
}

pub(super) fn bool_value(opts: O, name: O, default: u64) -> u64 {
    // SAFETY: the caller's options and option name, borrowed.
    let (opts, name) = unsafe { (Ref::from_raw(opts).cast(), Ref::from_raw(name).cast()) };
    bool_in(opts, name, default != 0) as u64
}

fn bool_option_in<C: Core>(_: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    unsafe { Ok(bool_value(a[0] as O, ctor_get(a[1] as O, 0), unbx(ctor_get(a[1] as O, 1)) as u64)) }
}

fn nat_option_in<C: Core>(_: &mut Rt<MetaHost<C>>, a: &[u64]) -> R<u64> {
    unsafe {
        let option = a[1] as O;
        let value = match find(Ref::from_raw(a[0] as O).cast::<lean::Options>().map(), Ref::from_raw(ctor_get(option, 0)).cast()).map(|v| v.view()) {
            Some(lean::DataValueView::OfNat(n)) => n.v().raw(),
            _ => ctor_get(option, 1),
        };
        inc(value);
        Ok(value as u64)
    }
}

lean_rt::prim! {
    /// `getOptionDecl (name) : IO OptionDecl`.
    fn declaration[C: Core](rt: MetaHost<C>, name: Obj<lean::Name>, _w: Erased) -> Obj {
        declaration_in(rt, name.borrow()).map(Obj::erase)
    }
}

lean_rt::prim! {
    /// `Option.get (opts : @&) (opt : @&)` of a `Bool` option.
    fn bool_option[C: Core](rt: MetaHost<C>, opts: Ref, opt: Ref) -> u8 {
        bool_option_in(rt, &[opts.raw() as u64, opt.raw() as u64]).map(|r| r as u8)
    }
}

lean_rt::prim! {
    /// `Option.get (opts : @&) (opt : @&)` of a `Nat` option.
    fn nat_option[C: Core](rt: MetaHost<C>, opts: Ref, opt: Ref) -> Obj {
        super::owned(nat_option_in(rt, &[opts.raw() as u64, opt.raw() as u64]))
    }
}

lean_rt::prim! {
    /// `Options.getBool (opts : @&) (k : @&) (defVal)`.
    fn get_bool[C: Core](rt: MetaHost<C>, opts: Ref, name: Ref, default: u8) -> u8 {
        Ok(bool_value(opts.raw(), name.raw(), default as u64) as u8)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_typed("Lean.getOptionDecl", declaration::<C>());
    rt.over_typed("Lean.Options.getBool", get_bool::<C>());
    // This core specialization fixes `KVMap.Value Bool` to Lean's built-in dictionary.
    rt.over_typed("Lean.Option.get._at_.Lean.Meta.Simp.userPreSimprocs.spec_0", bool_option::<C>());
    rt.over_typed("Lean.Option.get._at_.Lean.Core.getMaxHeartbeats.spec_0", nat_option::<C>());
}

/// Keep the raw setup snapshot for import initializers, extension states and imported realizations.
/// Commands receive the reparsed snapshot after import.
pub(super) fn prepare_import<C: Core>(rt: &mut Rt<MetaHost<C>>, settings: &str) -> R<()> {
    if rt.host.file_setup.as_ref().map(|(json, _)| json.as_str()) == Some(settings) { return Ok(()); }
    env::forget_import_option_states(rt);
    let f = super::fun(rt, "Leap.importOptions");
    let input = env::State(mk_string(settings));
    let out = rt.call_borrowing(f, &[input.0 as u64, bx(0) as u64])?;
    rt.host.file_setup = Some((settings.to_owned(), env::State(env::est_value(rt, out as O, "Lake setup options")?)));
    Ok(())
}

pub(super) fn in_server<C: Core>(rt: &Rt<MetaHost<C>>) -> bool {
    let Some((_, setup)) = &rt.host.file_setup else { return false };
    let key = env::State(lean_rt::images::mk_name("Elab.inServer"));
    bool_value(unsafe { ctor_get(setup.0, 1) }, key.0, 0) != 0
}

pub(super) fn header<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<O> {
    if let Some((_, setup)) = &rt.host.file_setup {
        return Ok(env::State::retain(unsafe { ctor_get(setup.0, 1) }).into_object());
    }
    Ok(lean_rt::calls::options_empty(rt)?.into_raw())
}

/// Configure the module only after its imported initializers have registered their options.
pub(super) fn apply_module<C: Core>(rt: &mut Rt<MetaHost<C>>, environment: &env::State) -> R<()> {
    let f = super::fun(rt, "Leap.moduleOptions");
    let setup = rt.host.file_setup.as_ref().expect("prepared file options").1.0;
    let out = rt.call_borrowing(f, &[environment.0 as u64, setup as u64, bx(0) as u64])?;
    let entries = env::State(env::est_value(rt, out as O, "module options")?);
    let e = rt.elab();
    e.project_options = unsafe { (0..array_size(entries.0)).map(|i| {
        let pair = array_get(entries.0, i);
        (str_ref(ctor_get(pair, 0)).to_owned(), str_ref(ctor_get(pair, 1)).to_owned())
    }).collect() };
    Ok(())
}

/// Set the package supplied by Lake in the current module's environment.
pub(super) fn install_package<C: Core>(rt: &mut Rt<MetaHost<C>>, environment: env::State) -> R<env::State> {
    let f = super::fun(rt, "Leap.installModulePackage");
    let setup = rt.host.file_setup.as_ref().expect("prepared file setup").1.0;
    let output = env::State(rt.call_borrowing(f, &[environment.0 as u64, setup as u64])? as O);
    let changed = env::changed_extensions(rt, environment.0, output.0)?;
    let indices: Vec<_> = changed.into_iter().map(|(_, _, index)| index).collect();
    env::carry(rt, output.0, &indices)?;
    Ok(output)
}

/// Options used when importing the module, before any source command changes them.
pub(super) fn imported<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<O> {
    if rt.host.file_setup.is_some() { return header(rt); }
    memoized(rt, Vec::new()).map(Obj::into_raw)
}

/// The caller's owned options, including source scopes added since the enclosing native entry.
pub(super) fn caller<C: Core>(rt: &mut Rt<MetaHost<C>>) -> R<Obj<lean::Options>> {
    let scope = rt.elab().scope.options.clone();
    caller_scope(rt, &scope)
}

pub(super) fn caller_scope<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: &ScopeOptions) -> R<Obj<lean::Options>> {
    // The caller's options and the settings added since, unless a Lean command gave the scope its options since then
    // (the command ran in them).
    let Some((base, from, _)) = INHERITED.get().filter(|&(_, _, seq)| !scope.snapshot.as_ref().is_some_and(|s| s.2 > seq)) else {
        return of_scope(rt, scope);
    };
    // SAFETY: the options `with_snapshot` holds while it runs.
    let base = unsafe { Ref::from_raw(base).cast::<lean::Options>() }.to_owned();
    let entries: Vec<_> = scope.source().iter().skip(from).cloned().collect();
    extend(rt, base, &entries)
}

/// Extend the typed caller scope or the project setup with its subsequent source settings.
pub(super) fn of_scope<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: &ScopeOptions) -> R<Obj<lean::Options>> {
    if let Some((base, _, _)) = &scope.snapshot {
        // SAFETY: the snapshot's options, which the scope holds.
        let base = unsafe { Ref::from_raw(base.0).cast::<lean::Options>() }.to_owned();
        extend(rt, base, scope.source())
    } else {
        memoized(rt, scope.entries.as_ref().clone())
    }
}

/// The project's options extended with the source scope's `scope` (owned): Lean's `Options` are values, so each
/// combination is made once.
fn memoized<C: Core>(rt: &mut Rt<MetaHost<C>>, scope: Vec<(String, String)>) -> R<Obj<lean::Options>> {
    let key = (rt.elab().project_options.clone(), scope);
    if let Some(o) = rt.host.options_memo.get(&key) {
        return Ok(o.clone());
    }
    let base = lean_rt::calls::options_empty(rt)?;
    let mut entries = key.0.clone();
    entries.extend(key.1.iter().cloned());
    let o = extend(rt, base, &entries)?;
    rt.host.options_memo.insert(key, o.clone());
    Ok(o)
}

#[cfg(test)]
mod branch_tests {
    use super::*;

    #[test]
    #[ignore = "requires a matching LeapMeta toolchain image"]
    fn options_snapshot_reaches_proof_runtime() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::elab::{Elab, proof_worker::ProofWorker};
            use crate::env::{Env, Store};
            use crate::info::Info;
            use crate::meta::Meta as NativeMeta;

            super::super::set_imports(&["Lean".into()]);
            let fresh = || Elab::new(NativeMeta::new(Store::empty(), Env::new(Vec::new()), Info::default()));
            let mut main = fresh();
            main.scope.options.push(("Elab.async".into(), "false".into()));
            let (plain, inherited) = {
                let mut meta = super::super::Meta::<NativeMeta>::enter(&mut main).unwrap();
                let rt = &mut meta.rt;
                let scope = rt.elab().scope.options.clone();
                let value = of_scope(rt, &scope).unwrap();
                let scope = ScopeOptions::forwarded(value.borrow(), vec![("Elab.async".into(), "false".into())]);
                rt.elab().scope.options = scope;
                let plain = BranchScopeOptions::capture(rt).unwrap();
                let mut override_scope = ScopeOptions::default();
                override_scope.push(("Elab.async".into(), "true".into()));
                let override_value = of_scope(rt, &override_scope).unwrap();
                let inherited = with_snapshot(override_value.into_raw(), 0, || {
                    BranchScopeOptions::capture(rt)
                }).unwrap();
                (plain, inherited)
            };
            let runtime = super::super::ProofRuntime::capture(&mut main).unwrap();
            let worker = ProofWorker::start_native(runtime, fresh).unwrap();
            for (packet, expected) in [(plain, 0), (inherited, 1)] {
                worker.submit(move |e| {
                    let (scope, saved) = packet.install();
                    e.scope.options = scope;
                    let mut meta = super::super::Meta::<NativeMeta>::enter(e).unwrap();
                    saved.with(|| {
                        let rt = &mut meta.rt;
                        let scope = rt.elab().scope.options.clone();
                        let value = env::State(caller_scope(rt, &scope).unwrap().into_raw());
                        let key = env::State(lean_rt::images::mk_name("Elab.async"));
                        assert_eq!(bool_value(value.0, key.0, 1), expected);
                        assert_eq!(scope.iter().count(), 1);
                    });
                }).unwrap().recv().unwrap();
            }
        }).unwrap().join().unwrap();
    }
}

fn extend<C: Core>(rt: &mut Rt<MetaHost<C>>, base: Obj<lean::Options>, entries: &[(String, String)]) -> R<Obj<lean::Options>> {
    if entries.is_empty() { return Ok(base); }
    let entries = Obj::array_of(entries.iter().map(|(key, value)| Obj::pair(Obj::<Str>::string_of(key), Obj::<Str>::string_of(value))));
    let out = lean_rt::calls::scope_options(rt, base, entries.borrow(), lean_rt::typed::Erased)?;
    out.into_result().or_else(|e| env::io_error_trap(rt, e.into_raw(), "environment options"))
}

/// Execute native work with an owned option snapshot; restore the enclosing snapshot on every result.
pub(super) fn with_inherited<C: Core, T>(rt: &mut Rt<MetaHost<C>>, opts: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> T {
    let from = rt.elab().scope.options.source().len();
    with_snapshot(opts, from, || f(rt))
}

/// Apply the caller's option changes to the native frame, preserving its other settings.
pub(super) fn with_native<C: Core, T>(rt: &mut Rt<MetaHost<C>>, opts: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let opts = env::State(opts);
    let base = env::State(caller(rt)?.into_raw());
    with_native_from(rt, base, opts, f)
}

pub(super) fn with_native_from<C: Core, T>(rt: &mut Rt<MetaHost<C>>, base: env::State, opts: env::State, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T) -> R<T> {
    let outer = *rt.elab().m.opts();
    if base.0 != opts.0 {
        let result = rt.call_borrowing(rt.host.fns.changed_native_options, &[base.0 as u64, opts.0 as u64, bx(0) as u64])? as O;
        let changes = env::State(env::est_value(rt, result, "native option changes")?);
        let native = rt.elab().m.opts_mut();
        unsafe {
            for i in 0..array_size(changes.0) {
                let pair = array_get(changes.0, i);
                native.set(str_ref(ctor_get(pair, 0)), str_ref(ctor_get(pair, 1)));
            }
        }
    }
    let result = with_inherited(rt, opts.into_object(), f);
    *rt.elab().m.opts_mut() = outer;
    Ok(result)
}

fn with_snapshot<T>(opts: O, from: usize, f: impl FnOnce() -> T) -> T {
    let outer = INHERITED.replace(Some((opts, from, SNAPSHOTS.get())));
    let result = f();
    INHERITED.set(outer);
    dec(opts);
    result
}

/// A native elaborator call made from CoreM retains the reader's options and takes up the declarations its
/// nested Lean frames keep into the caller's Core state.
pub(super) fn with_core<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: O, state: O, f: impl FnOnce(&mut Elab<C>) -> crate::meta::R<T>) -> R<crate::meta::R<T>> {
    with_core_rt(rt, ctx, state, |rt| Ok(f(rt.elab())))
}

pub(super) fn with_core_rt<C: Core, T>(rt: &mut Rt<MetaHost<C>>, ctx: O, state: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> R<T>) -> R<T> {
    // The records of what Lean code dropped with an environment the caller went back from (`SavedState.restore`) leave
    // before the work, which takes its records in a layer of its own; the engine does not see its constants
    // (`enter_caller`).
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    let engine = env::engine_environment(env);
    if engine {
        super::layers::select_environment(rt, env, super::layers::Selection::After(0)).map_err(lean_rt::interp::Trap)?;
        super::take_up_before_native(rt, state)?;
    }
    let opts = rt.call_borrowing(rt.host.fns.core_options, &[ctx as u64])? as O;
    let outer = rt.host.core_state.replace(Some(state));
    // The native elaborator names auxiliary declarations with the caller's generator, and gives it back advanced.
    super::boundary::decl_ngen_from_core(&mut rt.host, state)?;
    super::frame::take_macro_scope(state)?;
    // In the environment of the caller's Core state.
    let env = unsafe { ctor_get(*cell_val(state), 0) };
    if engine {
        env::select_constants_epoch(rt, env);
    }
    let exporting = rt.elab().replace_exporting(env::exporting(env));
    let caller = super::messages::Caller::Core(state);
    let scope = (rt.host.message_scope != Some(caller)).then(|| super::messages::enter(rt, caller));
    let outer_frames = std::mem::take(&mut rt.host.exts.frames_epoch);
    let layer = engine.then(|| super::layers::enter(rt));
    let depth = super::boundary::core_recursion_depth(ctx);
    let budget = super::boundary::core_heartbeat_budget(ctx);
    let run = |rt: &mut Rt<MetaHost<C>>| with_native(rt, opts, |rt| {
        let elab = rt.elab();
        let outer_depth = elab.m.replace_recursion_depth(depth);
        let outer_budget = elab.m.replace_core_budget(budget);
        let result = f(rt);
        rt.elab().m.replace_core_budget(outer_budget);
        rt.elab().m.replace_recursion_depth(outer_depth);
        result
    });
    // Lean code inside a term elaborator and a command shares the caller's environment with native work.
    let share_extensions = engine && super::file_build();
    let view = super::enter_caller(rt, state);
    let result = super::overlay::with(rt, env, |rt| if share_extensions { env::with_caller_extensions(rt, state, run) } else { run(rt) });
    super::leave_caller(rt, view);
    if engine {
        env::adopt_frames_epoch(rt, state);
    }
    if let Some(layer) = layer {
        super::layers::leave_into(rt, layer, state);
    }
    rt.host.exts.frames_epoch = outer_frames;
    let messages = scope.map(|s| super::messages::leave(rt, s)).transpose();
    rt.elab().set_exporting(exporting);
    super::boundary::decl_ngen_to_core(&mut rt.host, state);
    super::frame::give_macro_scope(state);
    rt.host.core_state.set(outer);
    messages?;
    result?
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn core_option_queries_match_lean_for_missing_and_mistyped_values() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let get = super::super::fun(rt, "Lean.Options.getBool");
            let option_get = super::super::fun(rt, "Lean.Option.get._at_.Lean.Meta.Simp.userPreSimprocs.spec_0");
            let nat_get = super::super::fun(rt, "Lean.Option.get._at_.Lean.Core.getMaxHeartbeats.spec_0");
            let insert = super::super::fun(rt, "Lean.NameMap.insert");
            let name = env::State(lean_rt::images::mk_name("native.option"));
            let absent = env::State(lean_rt::images::mk_name("native.absent"));
            let mut maps = vec![env::State(bx(1))];
            for kind in 0..4 {
                let value = env::State(unsafe {
                    let object = kind == 0 || kind == 3;
                    let value = alloc_ctor(if kind == 3 { 3 } else if kind == 0 { 0 } else { 1 }, usize::from(object), usize::from(!object));
                    if kind == 0 { ctor_set(value, 0, mk_string("not a Bool")); }
                    else if kind == 3 { ctor_set(value, 0, lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(1u8) << 100)); }
                    else { *ctor_scalar(value, 0, 0) = (kind == 2) as u8; }
                    value
                });
                maps.push(env::State(rt.call_borrowing(insert, &[bx(0) as u64, bx(1) as u64, name.0 as u64, value.0 as u64]).unwrap() as O));
            }
            for map in maps {
                let opts = env::State(unsafe {
                    let opts = alloc_ctor(0, 1, 1);
                    inc(map.0); ctor_set(opts, 0, map.0);
                    *ctor_scalar(opts, 1, 0) = 0;
                    opts
                });
                for key in [name.0, absent.0] {
                    for default in 0..2 {
                        let args = [opts.0 as u64, key as u64, default];
                        assert_eq!(rt.call_ir(get, &args).unwrap(), bool_value(opts.0, key, default));
                        let option = env::State(unsafe {
                            let option = alloc_ctor(0, 2, 0);
                            inc(key); ctor_set(option, 0, key);
                            ctor_set(option, 1, bx(default as usize));
                            option
                        });
                        let args = [opts.0 as u64, option.0 as u64];
                        assert_eq!(rt.call_ir(option_get, &args).unwrap(), bool_option_in(rt, &args).unwrap());
                        unsafe { ctor_set(option.0, 1, lean_rt::prims::num::mk_nat(num_bigint::BigInt::from(default + 1) << 90)); }
                        let expected = env::State(rt.call_ir(nat_get, &args).unwrap() as O);
                        let actual = env::State(nat_option_in(rt, &args).unwrap() as O);
                        assert_eq!(lean_rt::prims::num::big(actual.0), lean_rt::prims::num::big(expected.0));
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn option_declarations_match_lean_for_registered_and_unknown_names() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let registry = env::State(lean_rt::calls::get_option_decls(rt, Erased).unwrap().into_raw());
            let mut pending = vec![unsafe { ctor_get(registry.0, 0) }];
            let mut names = Vec::new();
            while let Some(tree) = pending.pop() {
                if is_scalar(tree) { continue; }
                unsafe {
                    names.push(env::State::retain(ctor_get(tree, 1)));
                    pending.extend([ctor_get(tree, 3), ctor_get(tree, 4)]);
                }
            }
            assert!(names.len() > 100);
            names.extend(["", "unknown option.with spaces", "unregistered.λ", "unregistered.0"].map(|n| env::State(lean_rt::images::mk_name(n))));
            let function = super::super::fun(rt, "Lean.getOptionDecl");
            for name in names {
                let args = [name.0 as u64, 0];
                for (p, &arg) in rt.fns[function as usize].head.as_ref().unwrap().params.iter().zip(&args) {
                    if p.ty.is_obj() && !p.borrow { inc(arg as O); }
                }
                let expected = env::State(rt.call_ir(function, &args).unwrap() as O);
                let actual = env::State(declaration_in(rt, unsafe { Ref::from_raw(name.0).cast() }).unwrap().into_raw());
                unsafe {
                    assert_eq!(tag(expected.0), tag(actual.0));
                    let (a, b) = (ctor_get(expected.0, 0), ctor_get(actual.0, 0));
                    if tag(expected.0) == 0 { assert_eq!(a, b); }
                    else {
                        assert_eq!(tag(a), tag(b));
                        assert_eq!(str_bytes(ctor_get(a, 0)), str_bytes(ctor_get(b, 0)));
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_reentry_preserves_the_lean_recursion_reader() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use super::super::{boundary, frame, fun, Meta};
            use crate::core::RecursionDepth;
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let rt = &mut layer.rt;
            rt.host.set_test_elab(&mut elab);
            let default = elab.m.replace_recursion_depth(RecursionDepth { current: 7, limit: Some(8) });
            let spec = env::State(frame::spec(rt, frame::FrameIn {
                lctx: crate::meta::Ctx(0), roots: &[], ref_stx: bx(0), command: false,
            }).unwrap().into_raw());
            let init = fun(rt, "Leap.FrameSpec.coreContext");
            let out = rt.call_borrowing(init, &[spec.0 as u64, bx(0) as u64]).unwrap() as O;
            let ctx = env::State(env::est_value(rt, out, "Core context").unwrap());
            let init = fun(rt, "Leap.FrameSpec.coreState");
            let state = rt.call_borrowing(init, &[spec.0 as u64, bx(0) as u64]).unwrap() as O;
            let state = env::State(unsafe { alloc_cell(REF, state, bx(0)) });
            elab.m.replace_recursion_depth(default);

            with_core(rt, ctx.0, state.0, |elab| {
                assert_eq!(elab.m.recursion_depth().current, 7);
                assert_eq!(elab.m.recursion_depth().limit, Some(8));
                assert_ne!(elab.m.opts().max_rec_depth, 8);
                elab.m.inc_rec_depth()?;
                assert!(elab.m.inc_rec_depth().is_err());
                elab.m.dec_rec_depth();
                Ok(())
            }).unwrap().unwrap();
            let exhausted = env::State(boundary::core_at_depth(ctx.0, 8));
            let result = with_core(rt, exhausted.0, state.0, |elab| elab.m.inc_rec_depth()).unwrap();
            assert!(result.is_err());
            assert_eq!(elab.m.recursion_depth().current, 0);
            assert_eq!(elab.m.recursion_depth().limit, None);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_reentry_applies_lean_option_changes_and_restores_nested_errors() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let rt = &mut layer.rt;
            rt.host.set_test_elab(&mut elab);
            rt.elab().m.opts_mut().elab_async = true;
            let base = env::State(caller(rt).unwrap().into_raw());
            let changes = [("backward.isDefEq.respectTransparency".into(), "false".into())];
            // SAFETY: the caller's options.
            let changed = extend(rt, unsafe { Ref::from_raw(base.0).cast::<lean::Options>() }.to_owned(), &changes).unwrap();
            with_native(rt, changed.into_raw(), |rt| {
                assert!(!rt.elab().m.opts().respect_transparency);
                let inner = with_native(rt, base.clone().into_object(), |rt| {
                    assert!(rt.elab().m.opts().respect_transparency);
                    assert!(rt.elab().m.opts().elab_async);
                    Err::<(), _>("native elaboration failed")
                }).unwrap();
                assert!(inner.is_err());
                assert!(!rt.elab().m.opts().respect_transparency);
            }).unwrap();
            assert!(rt.elab().m.opts().respect_transparency);
            assert!(rt.elab().m.opts().elab_async);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn forwarded_command_options_keep_unregistered_values_and_project_resets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), Default::default()));
            let rt = &mut layer.rt;
            rt.host.set_test_elab(&mut elab);
            rt.elab().project_options.push(("maxSynthPendingDepth".into(), "1".into()));
            let name = env::State(lean_rt::images::mk_name("elaboratingComputedFields"));
            let empty = env::State(rt.call(rt.host.fns.options_empty, &[]).unwrap() as O);
            let set_bool = super::super::fun(rt, "Lean.Options.setBool");
            let options = env::State(rt.call_borrowing(set_bool, &[empty.0 as u64, name.0 as u64, 1]).unwrap() as O);
            rt.elab().scope.options = ScopeOptions::forwarded(unsafe { Ref::from_raw(options.0).cast() }, Vec::new());
            let scopes = env::State(super::super::scopes::all(rt).unwrap().into_raw());
            super::super::scopes::set_native(rt, unsafe { Ref::from_raw(scopes.0).cast() }).unwrap().unwrap();
            let roundtrip = env::State(caller(rt).unwrap().into_raw());
            assert_eq!(roundtrip.0, options.0);
            let mut native = crate::meta::Opts::default();
            native.max_synth_pending_depth = 1;
            for (key, value) in rt.elab().scope.options.iter() { native.set(key, value); }
            assert_eq!(native.max_synth_pending_depth, crate::meta::Opts::default().max_synth_pending_depth);
            rt.elab().scope.options.push(("autoImplicit".into(), "false".into()));
            let extended = env::State(caller(rt).unwrap().into_raw());
            assert_eq!(bool_value(extended.0, name.0, 0), 1);
            let auto = env::State(lean_rt::images::mk_name("autoImplicit"));
            assert_eq!(bool_value(extended.0, auto.0, 1), 0);
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn nested_native_entries_restore_options_after_error() {
        assert_eq!(INHERITED.get(), None);
        let outer = (bx(10), 3);
        let inner = (bx(20), 5);
        let installed = || INHERITED.get().map(|(o, from, _)| (o, from));
        let result: Result<(), &str> = with_snapshot(outer.0, outer.1, || {
            assert_eq!(installed(), Some(outer));
            let result: Result<(), &str> = with_snapshot(inner.0, inner.1, || {
                assert_eq!(installed(), Some(inner));
                Err("failed native elaboration")
            });
            assert_eq!(installed(), Some(outer));
            result
        });
        assert_eq!(result, Err("failed native elaboration"));
        assert_eq!(INHERITED.get(), None);
    }
}
