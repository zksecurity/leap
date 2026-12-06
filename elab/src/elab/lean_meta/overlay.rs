//! What the environment of Lean code has beyond the module's, in force for a native run the Lean code calls
//! (`evalTactic`, `elabTerm`, `synthInstance`, …): the entries Lean code added to the extensions, global, scoped or
//! local, and the instance view (`Leap.envOverlay`, `instances::view_change`). The native elaborator's
//! records and scope come back when the run returns, whatever it returns.
use crate::elab::lean_meta::lend::Lend as _;
use super::{env::State, MetaHost};
use crate::core::{Core, EntriesSaved};
use crate::info::Red;
use crate::name::Name;
use lean_rt::{calls, interp::{R, Rt, Trap}, obj::*, typed::Erased, view::{Array, Nat, Prod, Str}};
use lean_rt::views as lean;
use std::rc::Rc;

type H<C> = MetaHost<C>;

pub(super) const UNIFICATION_HINT_EXTENSION: &str = "Lean.Meta.unificationHintExtension";
const REDUCIBILITY_SCOPE_EXTENSION: &str = "reducibilityExtra";

/// The calling environments whose additions the cache holds, at most.
const CACHED: usize = 4;

/// Environment records and scoped extension views in force for a callback.
#[derive(Default)]
pub(super) struct Additions {
    records: Vec<crate::record::Record>,
    instances: Option<Rc<crate::info::InstanceViewChange>>,
    hints: Option<crate::info::UnificationHintView>,
    reducibility: Vec<(Name, Red)>,
}

/// The additions of the latest calling environments (each retained), all of the same module environment.
#[derive(Default)]
pub(super) struct Cache {
    module_env: Option<State>,
    entries: Vec<(State, Rc<Additions>)>,
}

/// The native elaborator's state an `enter` replaced, and how many auxiliary registrations it had, for `leave`.
pub(super) struct Entered(Option<(EntriesSaved, usize)>);

/// Bring what `env` (borrowed) has beyond the module environment into force for a native run.
pub(super) fn enter<C: Core>(rt: &mut Rt<H<C>>, env: O) -> R<Entered> {
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    let module = rt.elab().module;
    let env0 = super::env::environment(rt, module)?;
    if env == env0.0 {
        return Ok(Entered(None));
    }
    let additions = additions(rt, env0, env)?;
    if additions.records.is_empty() && additions.instances.is_none() && additions.hints.is_none()
        && additions.reducibility.is_empty()
    {
        return Ok(Entered(None));
    }
    let e = rt.elab();
    let aux = e.aux_restore.len();
    let saved = e.m.enter_entries(&additions.records, additions.instances.as_ref(), additions.hints.as_ref(), &additions.reducibility);
    Ok(Entered(Some((saved, aux))))
}

/// Bring back the native elaborator's state `enter` replaced.
pub(super) fn leave<C: Core>(rt: &mut Rt<H<C>>, entered: Entered) {
    let _meter = super::meters::enter(super::meters::Kind::Overlay);
    if let Some((saved, aux)) = entered.0 {
        // The auxiliary declarations' registrations the native run made (a matcher's, sparse cases', reducibility)
        // stay with them.
        let e = rt.elab();
        let made = e.aux_registrations(aux);
        e.m.exit_entries(saved);
        e.restore_aux_registrations(made);
    }
}

/// Run `f` with what `env` (borrowed) has beyond the module environment in force, on every way out of `f`.
pub(super) fn with<C: Core, T>(rt: &mut Rt<H<C>>, env: O, f: impl FnOnce(&mut Rt<H<C>>) -> R<T>) -> R<T> {
    let entered = enter(rt, env)?;
    let r = f(rt);
    leave(rt, entered);
    r
}

/// The additions of `env` (borrowed) to `env0`, the module environment: cached while the module environment stays.
fn additions<C: Core>(rt: &mut Rt<H<C>>, env0: State, env: O) -> R<Rc<Additions>> {
    let cache = &mut rt.host.overlays;
    if cache.module_env.as_ref().is_none_or(|m| m.0 != env0.0) {
        cache.entries.clear();
        cache.module_env = Some(env0.clone());
    }
    if let Some((_, a)) = cache.entries.iter().find(|(e, _)| e.0 == env) {
        return Ok(a.clone());
    }
    let changed = super::env::changed_overlay_extensions(rt, env0.0, env)?;
    // Only the simp sets whose states the two environments may read differently are compared: comparing builds them.
    let sets = simp_set_indices(rt)?;
    let compare = super::env::differing_extension_states(rt, env0.0, env, &sets)?;
    let names = changed.iter().map(|(_, n, _)| n.ref_handle().downcast::<lean::Name>().map(|n| n.to_owned()).map_err(Trap))
        .collect::<R<Vec<_>>>()?;
    let names = Obj::array_of(names.into_iter());
    let since = rt.elab().command_records;
    let (recent, held) = super::env::recent_entries(rt, since, env)?;
    let compare = Obj::array_of(compare.iter().map(|&i| Obj::<Nat>::small(i)));
    let env = State::retain(env);
    let out = calls::env_overlay(rt, env0.ref_handle().to_owned(), env.ref_handle().to_owned(), names.borrow(),
        record_entries(recent)?, record_entries(held)?, super::file_build(), compare.borrow(), Erased)?;
    let out = super::io_value(rt, out, "Leap.envOverlay")?;
    let records = decode_records(rt, out.borrow(), "Leap.envOverlay")?;
    let instances = if changed.iter().any(|(name, _, _)| name == super::instances::EXTENSION) {
        super::instances::view_change(rt, env0.ref_handle(), env.ref_handle())?.map(Rc::new)
    } else {
        None
    };
    let hints = if changed.iter().any(|(n, _, _)| n == UNIFICATION_HINT_EXTENSION) {
        hint_overlay(rt, env0.ref_handle(), env.ref_handle())?
    } else {
        None
    };
    let reducibility = if changed.iter().any(|(name, _, _)| name == REDUCIBILITY_SCOPE_EXTENSION) {
        reducibility_changes(rt, env0.ref_handle(), env.ref_handle())?
    } else {
        Vec::new()
    };
    let a = Rc::new(Additions { records, instances, hints, reducibility });
    let cache = &mut rt.host.overlays;
    if cache.entries.len() == CACHED {
        cache.entries.remove(0);
    }
    cache.entries.push((env, a.clone()));
    Ok(a)
}

/// An array of `RecordEntry`s, held.
fn record_entries(entries: State) -> R<Obj<Array<Any>>> {
    entries.ref_handle().downcast::<Array<Any>>().map(|a| a.to_owned()).map_err(Trap)
}

fn reducibility_changes<C: Core>(rt: &mut Rt<H<C>>, base: Ref<'_>, caller: Ref<'_>) -> R<Vec<(Name, Red)>> {
    let changes = calls::reducibility_scope_changes(rt, base.to_owned(), caller.to_owned())?;
    changes.borrow().iter().map(|pair| {
        let name = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let status = match pair.snd().erase().unbox() {
            0 => Red::Reducible,
            1 => Red::Semireducible,
            2 => Red::Irreducible,
            3 => Red::ImplicitReducible,
            4 => Red::InstanceReducible,
            _ => return Err(lean_rt::interp::Trap("invalid reducibility status".into())),
        };
        Ok((name, status))
    }).collect()
}

fn decode_records<C: Core>(rt: &mut Rt<H<C>>, records: Ref<'_, Array<Str>>, f: &str) -> R<Vec<crate::record::Record>> {
    records.iter().map(|record| {
        let names = &mut rt.elab().m.st().names;
        crate::record::Record::from_json(names, &crate::json::J::parse(record.as_str()))
            .map_err(|e| lean_rt::interp::Trap(format!("{f}: {e}")))
    }).collect()
}

/// The extension indices of the simp sets (`Leap.simpSets`' pairs (name, `SimpExtension`): a `ScopedEnvExtension`'s
/// `ext`, its `toEnvExtension`, its `idx`).
fn simp_set_indices<C: Core>(rt: &mut Rt<H<C>>) -> R<Vec<usize>> {
    let sets = calls::simp_sets(rt, Erased)?;
    let sets = super::io_value(rt, sets, "Leap.simpSets")?;
    sets.borrow().iter().map(|set| set.snd().ext().to_env_extension().idx().to_machine().ok_or_else(|| Trap("extension index out of range".into()))).collect()
}

/// Take up the local simp entries Lean code added in `env` beyond `env0` (both borrowed; `Leap.localSimpRecords`): the
/// native elaborator's local simp entries of the scope the command leaves, those it already holds (its own, which it
/// gave Lean's state too) aside.
pub(super) fn take_up_local_simp<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<()> {
    // Comparing a simp set's states would build them, from all the imports, in every module: only the sets the two
    // environments may read differently are compared.
    let sets = simp_set_indices(rt)?;
    let compare = super::env::differing_extension_states(rt, env0.raw(), env.raw(), &sets)?;
    if compare.is_empty() { return Ok(()); }
    let compare = Obj::array_of(compare.iter().map(|&i| Obj::<Nat>::small(i)));
    let out = calls::local_simp_records(rt, env0.to_owned(), env.to_owned(), compare.borrow(), Erased)?;
    let out = super::io_value(rt, out, "Leap.localSimpRecords")?;
    let records = decode_records(rt, out.borrow(), "Leap.localSimpRecords")?;
    let e = rt.elab();
    let depth = e.scope.simp_depth;
    for r in records {
        use crate::record::Record;
        let held = match r {
            Record::SimpThm { set, thm: Some(origin), inv, .. } => e.with_simp_scope(|scope| e.m.simp_set(set).is_some_and(|v| v.has_lemma(origin, inv, scope))),
            Record::SimpUnfold { set, unfold, .. } => e.m.simp_set(set).is_some_and(|v| v.unfolds(unfold)),
            Record::SimpUnfoldThms { set, unfold, .. } => e.m.simp_set(set).is_some_and(|v| v.unfold_thms(unfold).is_some()),
            _ => false,
        };
        if !held {
            e.m.add_local_simp_entry(&r, depth);
        }
    }
    Ok(())
}

/// `Leap.UnificationHintView`: the hints by name with their keys, and the active scopes.
type HintView = Prod<Array<Prod<lean::Name, Array<Str>>>, Array<lean::Name>>;

fn hint_overlay<C: Core>(rt: &mut Rt<H<C>>, base: Ref<'_>, env: Ref<'_>) -> R<Option<crate::info::UnificationHintView>> {
    let view = calls::unification_hint_overlay(rt, base.to_owned(), env.to_owned())?;
    Ok(view.borrow().get().map(|v| decode_hint_view(rt, v)))
}

pub(super) fn hint_scope_views<C: Core>(
    rt: &mut Rt<H<C>>, base: Ref<'_>, env: Ref<'_>,
) -> R<Vec<(usize, crate::info::UnificationHintView)>> {
    let views = calls::unification_hint_scope_views(rt, base.to_owned(), env.to_owned())?;
    views.borrow().iter().map(|pair| {
        let depth = pair.fst().to_machine().ok_or_else(|| Trap("unification hint scope depth out of range".into()))?;
        Ok((depth, decode_hint_view(rt, pair.snd())))
    }).collect()
}

fn decode_hint_view<C: Core>(rt: &mut Rt<H<C>>, view: Ref<'_, HintView>) -> crate::info::UnificationHintView {
    let active = view.snd().iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect();
    let entries = view.fst().iter().map(|pair| {
        let name = super::syntax::native_name_ref(&mut rt.host, pair.fst());
        let keys = pair.snd().iter().map(|k| k.as_str().to_string()).collect();
        (name, keys)
    }).collect();
    crate::info::UnificationHintView { entries, active }
}
