//! A search for stale instance answers: random sequences of changes to what an answer depends on, where after each
//! change every goal is searched with the answers kept so far and by an engine that made the same changes and keeps
//! none, which must agree.
use super::{Meta, realize::Checkpoint};
use crate::core::{Core, EntriesSaved};
use crate::env::{Const, Env, Hints, Kind, Store};
use crate::expr::{BI, E, Expr};
use crate::info::{InstanceLeafChange, InstanceScopeAction, InstanceScopeEvent, InstanceViewChange, LocalInstance, Red, UnificationHintAction, UnificationHintScope, UnificationHintView};
use crate::modules::Exported;
use crate::name::Name;
use crate::record::Record;
use std::rc::Rc;
use std::sync::Arc;

const SEQUENCES: u64 = 2000;
const LENGTH: usize = 40;

/// An operation and three numbers it reads its choices from.
type Op = (Kinds, [u8; 3]);

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kinds {
    Instance, ScopedInstance, Class, Hint, Reducibility, NewConstant,
    Select, Open, Local, Erase, CloseScope, SwapScope,
    EnterOverlay, ExitOverlay, EquationView,
    Checkpoint, Restore, NextDeclaration,
    Forget, AddAgain, Repoint, Options, Exporting, EnterProof, LeaveProof, Nothing,
}

const KINDS: [Kinds; 25] = {
    use Kinds::*;
    [Instance, ScopedInstance, Class, Hint, Reducibility, NewConstant, Select, Open, Local, Erase, CloseScope, SwapScope,
        EnterOverlay, ExitOverlay, EquationView, Checkpoint, Restore, NextDeclaration,
        Forget, AddAgain, Repoint, Options, Exporting, EnterProof, LeaveProof]
};

/// The changes to definitions and what makes an answer depend on one.
const DEFINITION_KINDS: [Kinds; 6] = {
    use Kinds::*;
    [Instance, Reducibility, Select, Forget, AddAgain, Repoint]
};

/// The choice that has each of `DEFINITION_KINDS` change the same definition, its reducibility or its instance.
const SAME_DEFINITION: u8 = 7;

const NOTHING: Op = (Kinds::Nothing, [0; 3]);

struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

struct World {
    m: Meta,
    goals: Vec<(&'static str, Expr)>,
    /// Each instance with its class and keys.
    instances: Vec<(Name, Name, Vec<String>, Vec<u32>)>,
    class: Name,
    late_class: Name,
    alias: Name,
    /// The definitions that can leave and come back, each with its type, its values and the constants it had.
    definitions: Vec<(Name, Expr, [Expr; 2], Vec<usize>)>,
    hint: Name,
    namespaces: [Name; 2],
    /// The open overlays, innermost last, each with its number.
    open: Vec<(EntriesSaved, u32)>,
    /// Checkpoints with the overlays open then.
    checkpoints: Vec<(Checkpoint, Vec<u32>)>,
    /// The running proofs, each with the overlays it started in.
    proofs: Vec<(super::xcache::ProofAnswers, Vec<u32>)>,
    scopes: Vec<crate::info::InstanceScope>,
    overlays: u32,
    constants: u32,
}

impl World {
    fn new() -> Self {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let module = m.n("Module");
        let mut modules = crate::modules::Modules::empty();
        modules.add_module(module, &[], true);
        m.modules = Some(modules);
        m.enter_module(module);
        let prop = m.st.prop();
        let one = m.st.lv.one();
        let ty = m.st.sort(one);
        let (class, derived, late_class, family) = (m.n("Class"), m.n("Derived"), m.n("Late"), m.n("Family"));
        let (carrier, a, b, c) = (m.n("Carrier"), m.n("a"), m.n("b"), m.n("c"));
        axiom(&mut m, carrier, ty);
        let carrier = m.st.cnst(carrier, &[]);
        for name in [class, derived, late_class] { axiom(&mut m, name, prop); }
        let unnamed = m.n("x");
        let family_ty = m.st.pi(unnamed, BI::Default, carrier, prop);
        axiom(&mut m, family, family_ty);
        axiom(&mut m, a, carrier);
        let endo = m.st.pi(unnamed, BI::Default, carrier, carrier);
        axiom(&mut m, c, endo);
        let [class_e, derived_e, late_e, family_e, a_e, c_e] =
            [class, derived, late_class, family, a, c].map(|name| m.st.cnst(name, &[]));
        // The application that is `a` by the hint alone.
        let c_e = m.st.app(c_e, a_e);
        let alias = m.n("Alias");
        define(&mut m, alias, prop, class_e);
        define(&mut m, b, carrier, a_e);
        let eq = m.st.cnst(m.k.eq, &[one]);
        let hint_value = [carrier, c_e, a_e].into_iter().fold(eq, |f, x| m.st.app(f, x));
        let hint = m.n("hint");
        define(&mut m, hint, prop, hint_value);
        let (alias_e, b_e) = (m.st.cnst(alias, &[]), m.st.cnst(b, &[]));
        let family_of = [a_e, b_e, c_e].map(|x| m.st.app(family_e, x));
        let wrapped = m.n("Wrapped");
        axiom(&mut m, wrapped, prop);
        let wrapped_e = m.st.cnst(wrapped, &[]);
        let definitions = vec![(alias, prop, [class_e, late_e], vec![m.env.unseen_index_of(alias).unwrap()]),
            (b, carrier, [a_e, c_e], vec![m.env.unseen_index_of(b).unwrap()])];
        let goals = vec![("Class", class_e), ("Derived", derived_e), ("Late", late_e), ("Alias", alias_e),
            ("Family a", family_of[0]), ("Family b", family_of[1]), ("Family (c a)", family_of[2]), ("Wrapped", wrapped_e)];
        for name in [class, derived, family, wrapped] {
            m.add_held_entry(&Record::Class { name, out_params: vec![], out_level_params: vec![] });
        }
        let mut instances = Vec::new();
        for name in ["first", "second", "third"] {
            let name = m.n(name);
            axiom(&mut m, name, class_e);
            instances.push((name, class, vec!["const:Class:0".into()], vec![]));
        }
        let derive = m.n("derive");
        let derive_ty = m.st.pi(unnamed, BI::Inst, class_e, derived_e);
        axiom(&mut m, derive, derive_ty);
        instances.push((derive, derived, vec!["const:Derived:0".into()], vec![0]));
        let late = m.n("late");
        axiom(&mut m, late, late_e);
        instances.push((late, late_class, vec!["const:Late:0".into()], vec![]));
        // Goals that need another search, which can fail.
        for (name, needs, gives, class) in [("derive'", late_e, derived_e, derived), ("wrap", derived_e, wrapped_e, wrapped)] {
            let name = m.n(name);
            let ty = m.st.pi(unnamed, BI::Inst, needs, gives);
            axiom(&mut m, name, ty);
            let key = format!("const:{}:0", m.st.names.display(class));
            instances.push((name, class, vec![key], vec![0]));
        }
        let member = m.n("member");
        axiom(&mut m, member, family_of[0]);
        instances.push((member, family, vec!["const:Family:1".into(), "*".into()], vec![]));
        let namespaces = ["N", "M"].map(|n| m.n(n));
        World { m, goals, instances, class, late_class, alias, definitions, hint, namespaces, open: Vec::new(), checkpoints: Vec::new(), proofs: Vec::new(),
            scopes: Vec::new(), overlays: 0, constants: 0 }
    }

    fn open_overlays(&self) -> Vec<u32> {
        self.open.iter().map(|(_, id)| *id).collect()
    }

    fn held(&mut self, layer: u8, record: Record) {
        // The layers of an overlay are its own.
        let depth = self.open_overlays().len() as u32;
        let layer = if layer % 4 == 0 { crate::record::MODULE_LAYER } else { depth * 4 + (layer % 4) as u32 };
        let outer = self.m.enter_record_layer(layer);
        self.m.add_held_entry(&record);
        self.m.leave_record_layer(outer);
    }

    fn push_scope(&mut self, action: InstanceScopeAction) {
        let after = self.m.info.instance_record_count();
        let outer = self.m.local.scope.clone();
        let mut scope = outer.clone();
        Arc::make_mut(&mut scope).push(InstanceScopeEvent { after, action });
        self.scopes.push(outer);
        self.set_scope(&scope);
    }

    fn set_scope(&mut self, scope: &crate::info::InstanceScope) {
        self.m.set_instance_scope(scope);
        let after = self.m.info.unification_hints.entries.len();
        let hints = scope.iter().filter_map(|event| match event.action {
            InstanceScopeAction::Open(ns) => Some(UnificationHintScope { after, action: UnificationHintAction::Open(ns) }),
            _ => None,
        }).collect();
        Core::set_unification_hint_scope(&mut self.m, &Arc::new(hints));
    }

    fn instance(&self, i: u8, priority: u8, scope: Option<Name>) -> Option<Record> {
        let (name, class, mut keys, order) = self.instances[i as usize % self.instances.len()].clone();
        self.m.env.unseen_index_of(name)?;
        // The keys of a registration depend on the reducibility statuses then.
        if let Some(key) = keys.get_mut(1) { *key = ["*", "const:a:0", "const:b:0"][priority as usize / 3 % 3].into(); }
        Some(Record::Instance { name, class: Some(class), priority: [1000u32, 10, 2000][priority as usize % 3].into(), scope,
            synth_order: order, keys })
    }

    /// A change of the instance view an overlay makes: a leaf of the tree with an instance or without, a namespace
    /// opened, an instance erased or restored. A namespace never closes by itself: Lean restores the tree from before it
    /// was opened, so its instances' leaves change too.
    fn view_change(&self, kind: u8, z: u8) -> Option<Arc<InstanceViewChange>> {
        let mut change = InstanceViewChange { leaves: vec![], opened: vec![], closed: vec![], erased: vec![], restored: vec![] };
        let (name, _, keys, order) = self.instances[z as usize / 3 % self.instances.len()].clone();
        self.m.env.unseen_index_of(name)?;
        let namespace = self.namespaces[z as usize % 2];
        match kind % 8 {
            1 => change.leaves.push(InstanceLeafChange { keys, values: vec![(name, [1000u32, 10, 2000][z as usize % 3].into(), order)] }),
            2 => change.leaves.push(InstanceLeafChange { keys, values: vec![] }),
            3 => change.opened.push(namespace),
            4 => change.erased.push(name),
            5 => change.restored.push(name),
            _ => return None,
        }
        Some(Arc::new(change))
    }

    fn step(&mut self, (kind, [x, y, z]): Op) {
        let namespace = self.namespaces[x as usize % 2];
        match kind {
            Kinds::Instance => if let Some(record) = self.instance(x, y, None) { self.held(z, record); },
            Kinds::ScopedInstance => if let Some(record) = self.instance(y, z, Some(namespace)) { self.held(z / 3, record); },
            Kinds::Class => self.held(z, Record::Class { name: self.late_class, out_params: vec![], out_level_params: vec![] }),
            Kinds::Hint => {
                let scope = (y % 2 == 1).then_some(namespace);
                self.held(z, Record::UnificationHint { name: self.hint, scope, keys: vec!["*".into()] });
            }
            Kinds::Reducibility => {
                let names = [self.alias, argument(&self.m, self.goals[5].1), self.instances[0].0];
                let name = names[x as usize % 3];
                if self.m.env.unseen_index_of(name).is_none() { return; }
                let status = ["reducible", "semireducible", "irreducible"][y as usize % 3].into();
                self.held(z, Record::Reducibility { name, status, scope: None });
            }
            Kinds::NewConstant => {
                self.constants += 1;
                let name = self.m.n(&format!("new{}", self.constants));
                let ty = self.goals[0].1;
                axiom(&mut self.m, name, ty);
                let before = self.m.info.red.version();
                self.m.info.red.insert(name, Red::Reducible);
                Core::note_aux_reducibility(&mut self.m, name, before);
                self.instances.push((name, self.class, vec!["const:Class:0".into()], vec![]));
            }
            Kinds::Select => {
                // Select layers at both the current overlay depth and any enclosing overlay depths,
                // exercising outer-journal replay underneath active overlays as well as innermost replay.
                let depth = self.open_overlays().len() as u32;
                let target_depth = if depth == 0 { 0 } else { (y as u32) % (depth + 1) };
                self.m.select_record_layers(&|layer| (layer > target_depth * 4 && layer < target_depth * 4 + 4).then(|| x >> (layer % 4) & 1 == 1));
            }
            Kinds::Open => self.push_scope(InstanceScopeAction::Open(namespace)),
            Kinds::Local => if let Some(Record::Instance { name, class, priority, synth_order, keys, .. }) = self.instance(x, y, None) {
                self.push_scope(InstanceScopeAction::Local(Arc::new(LocalInstance { name, class, priority, synth_order, keys })));
            },
            Kinds::Erase => {
                let (name, ..) = self.instances[x as usize % self.instances.len()];
                self.push_scope(InstanceScopeAction::Erase(name));
            }
            Kinds::CloseScope => if let Some(scope) = self.scopes.pop() { self.set_scope(&scope); },
            // The same events at other positions among the registrations.
            Kinds::SwapScope => {
                let mut scope = self.m.local.scope.clone();
                let registered = self.m.info.instance_record_count();
                for event in Arc::make_mut(&mut scope) { event.after = if x % 2 == 0 { registered } else { registered.saturating_sub(1) }; }
                self.set_scope(&scope);
            }
            Kinds::EnterOverlay => {
                let records: Rc<[Record]> = (x % 2 == 0).then(|| self.instance(y, z, None)).flatten().into_iter().collect();
                let view = Arc::new(UnificationHintView { entries: vec![(self.hint, vec!["*".into()])], active: vec![] });
                let statuses: Rc<[(Name, Red)]> = if x / 6 % 3 == 0 {
                    Rc::from([(self.alias, if y % 2 == 0 { Red::Reducible } else { Red::Irreducible })])
                } else {
                    Rc::from([])
                };
                let empty_r: Rc<[Record]> = Rc::from([]);
                let empty_d: Rc<[(bool, Name)]> = Rc::from([]);
                let empty_e: Rc<[(Name, Name, bool)]> = Rc::from([]);
                let change = self.view_change(x / 18, z);
                let saved = Core::enter_entries(&mut self.m, &empty_r, &empty_d, &empty_e, &records, change.as_ref(),
                    None, (x / 2 % 3 == 0).then_some(&view), &statuses);
                self.overlays += 1;
                self.open.push((saved, self.overlays));
            }
            Kinds::ExitOverlay => if let Some((saved, _)) = self.open.pop() {
                Core::exit_entries(&mut self.m, saved);
            },
            // Work under other reducibility statuses, as an equation proof's.
            Kinds::EquationView => {
                let stash = Core::stash_xcache(&mut self.m);
                let outer = self.m.info.red.clone();
                self.m.info.red.insert(self.alias, if x % 2 == 0 { Red::Reducible } else { Red::Irreducible });
                let goal = self.goals[y as usize % self.goals.len()].1;
                if self.has_constants(goal) { self.search(goal); }
                self.m.info.red = outer;
                Core::restore_xcache(&mut self.m, stash);
            }
            Kinds::Checkpoint => self.checkpoints.push((self.m.environment_checkpoint(), self.open_overlays())),
            Kinds::Restore => {
                let open = self.open_overlays();
                let usable: Vec<_> = self.checkpoints.iter().filter(|(_, overlays)| *overlays == open).collect();
                if usable.is_empty() { return; }
                self.m.restore_environment(&usable[x as usize % usable.len()].0);
                self.scopes.clear();
            }
            Kinds::NextDeclaration => { self.m.found = Default::default(); Core::reset_command_caches(&mut self.m); }
            Kinds::Forget => {
                let name = self.definitions[x as usize % 2].0;
                Core::forget_consts(&mut self.m, &[name]).unwrap();
            }
            Kinds::AddAgain => {
                let (name, ty, values, _) = &self.definitions[x as usize % 2];
                let (name, ty, value) = (*name, *ty, values[y as usize % 2]);
                if self.m.env.unseen_index_of(name).is_some() { return; }
                define(&mut self.m, name, ty, value);
                let index = self.m.env.unseen_index_of(name).unwrap();
                self.definitions[x as usize % 2].3.push(index);
            }
            Kinds::Repoint => {
                let (name, _, _, indices) = &self.definitions[x as usize % 2];
                let (name, index) = (*name, indices[y as usize % indices.len()]);
                Core::repoint_const(&mut self.m, name, Some(index as u32)).unwrap();
            }
            Kinds::Options => match x % 3 {
                0 => self.m.opts.synth_max_size = [128, 1, 2][y as usize % 3],
                1 => self.m.opts.max_synth_pending_depth = 1 + y as u32 % 2,
                _ => self.m.opts.smart_unfolding = y % 2 == 0,
            },
            Kinds::Exporting => self.m.set_exporting(x % 2 == 0),
            Kinds::EnterProof => {
                let answers = self.m.enter_proof_answers();
                self.proofs.push((answers, self.open_overlays()));
            }
            Kinds::LeaveProof => {
                let open = self.open_overlays();
                if self.proofs.last().is_some_and(|(_, overlays)| *overlays == open) {
                    let (answers, _) = self.proofs.pop().unwrap();
                    self.m.leave_proof_answers(answers);
                }
            }
            Kinds::Nothing => {}
        }
    }

    fn search(&mut self, goal: Expr) -> String {
        // Each search has a budget of its own.
        Core::begin_heartbeats(&mut self.m);
        match self.m.synth_instance(goal) {
            Ok(Some(answer)) => self.show(answer),
            Ok(None) => "none".into(),
            Err(_) => "error".into(),
        }
    }

    fn show(&self, e: Expr) -> String {
        match self.m.st.get(e) {
            E::App(f, a) => format!("({} {})", self.show(f), self.show(a)),
            E::Const(n, _) => self.m.st.names.display(n).to_string(),
            _ => "?".into(),
        }
    }

    /// Forget every result and every list resolved so far.
    fn forget_results(&mut self) {
        self.m.xcache = self.m.xcache.environment();
        self.m.xcands = self.m.xcands.environment(self.m.info.instances.len());
        *self.m.synth = Default::default();
        self.m.clear_aux_dependent_caches();
    }

    /// Whether the environment has every constant of `e`.
    fn has_constants(&self, e: Expr) -> bool {
        match self.m.st.get(e) {
            E::App(f, a) => self.has_constants(f) && self.has_constants(a),
            E::Const(n, _) => self.m.env.unseen_index_of(n).is_some(),
            _ => true,
        }
    }
}

fn axiom(m: &mut Meta, name: Name, ty: Expr) {
    m.add_const(Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false }, Exported::AsIs);
}

fn define(m: &mut Meta, name: Name, ty: Expr, value: Expr) {
    let all = crate::env::Block::of(name, vec![name]);
    m.add_const(Const { name, lparams: vec![], ty, kind: Kind::Def { value, hints: Hints::Regular(1), all, partial: false }, unsafe_: false },
        Exported::AsIs);
}

/// The constant the application `e` is to.
fn argument(m: &Meta, e: Expr) -> Name {
    let E::App(_, a) = m.st.get(e) else { panic!("an application") };
    m.st.const_name(a).expect("a constant")
}

/// How often each goal had each result.
type Outcomes = std::collections::BTreeMap<&'static str, std::collections::BTreeMap<String, usize>>;

/// The first goal whose kept answer is not the one a new search finds, after the operation it follows.
fn stale(ops: &[Op], probes: u64) -> Option<String> { stale_among(ops, probes, &mut Default::default()) }

fn stale_among(ops: &[Op], probes: u64, outcomes: &mut Outcomes) -> Option<String> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| find_stale(ops, probes, outcomes))).unwrap_or_else(|panic| {
        Some(format!("panic: {}", panic.downcast_ref::<String>().cloned().or(panic.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default()))
    })
}

fn find_stale(ops: &[Op], probes: u64, outcomes: &mut Outcomes) -> Option<String> {
    let (mut w, mut fresh) = (World::new(), World::new());
    let mut random = Random(probes);
    for (i, &op) in ops.iter().enumerate() {
        w.step(op);
        fresh.step(op);
        // A goal not searched here is not stored here either.
        let asked = random.next();
        for g in 0..w.goals.len() {
            if asked >> g & 1 == 0 { continue; }
            let (name, goal) = w.goals[g];
            if !w.has_constants(goal) { continue; }
            let kept = w.search(goal);
            fresh.forget_results();
            let found = fresh.search(fresh.goals[g].1);
            *outcomes.entry(name).or_default().entry(found.clone()).or_default() += 1;
            if kept != found { return Some(format!("{name} after operation {i}: kept {kept}, found again {found}")); }
        }
    }
    None
}

/// `ops` without the operations the failure does not need.
fn shrink(mut ops: Vec<Op>, probes: u64) -> Vec<Op> {
    // Operations taken out in place keep the later ones' probes.
    let mut i = 0;
    while i < ops.len() {
        let mut fewer = ops.clone();
        fewer.remove(i);
        if stale(&fewer, probes).is_some() { ops = fewer; continue; }
        let mut quiet = ops.clone();
        quiet[i] = NOTHING;
        if ops[i] != NOTHING && stale(&quiet, probes).is_some() { ops = quiet; }
        i += 1;
    }
    ops
}

#[test]
fn kept_answers_are_those_a_new_search_finds() {
    let (mut failures, mut outcomes) = (Vec::new(), Outcomes::default());
    for seed in 0..SEQUENCES {
        let mut random = Random(seed);
        // Instances and a few other kinds of changes for each sequence, which reach longer chains of them
        // than all kinds do. Every fourth sequence changes definitions, mostly one: an answer about it takes several
        // changes together.
        let definitions = seed % 4 == 0;
        let kinds: Vec<_> = if definitions { DEFINITION_KINDS.to_vec() } else {
            std::iter::once(Kinds::Instance).chain((0..5).map(|_| KINDS[random.next() as usize % KINDS.len()])).collect()
        };
        let ops: Vec<Op> = (0..LENGTH).map(|_| {
            let r = random.next().to_le_bytes();
            let x = if definitions && r[4] % 4 != 0 { SAME_DEFINITION } else { r[1] };
            (kinds[r[0] as usize % kinds.len()], [x, r[2], r[3]])
        }).collect();
        if let Some(first) = stale_among(&ops, seed, &mut outcomes) {
            let ops = shrink(ops, seed);
            let steps: Vec<_> = ops.iter().enumerate().filter(|(_, op)| **op != NOTHING).collect();
            let last = stale(&ops, seed).unwrap_or_else(|| "not again".into());
            failures.push(format!("seed {seed}: {first}; with fewer steps: {last}\n    {steps:?}"));
            if failures.len() == 12 { break; }
        }
    }
    assert!(failures.is_empty(), "stale answers:\n{}", failures.join("\n"));
    // The changes reach every goal: a goal with one result would not tell a stale answer.
    for (goal, results) in &outcomes {
        assert!(results.values().filter(|&&n| n > 50).count() > 1, "{goal} has one result: {outcomes:?}");
    }
    assert_eq!(outcomes.len(), World::new().goals.len());
}

/// Two registrations that differ in their keys alone find different goals.
#[test]
fn answers_tell_registrations_with_other_keys_apart() {
    let mut w = World::new();
    let goal = w.goals[5].1;
    let name = w.m.n("memberB");
    axiom(&mut w.m, name, goal);
    let class = w.m.n("Family");
    let found = ["b", "a"].map(|key| {
        let record = Record::Instance { name, class: Some(class), priority: 1000u32.into(), scope: None, synth_order: vec![],
            keys: vec!["const:Family:1".into(), format!("const:{key}:0")] };
        let empty_r: Rc<[Record]> = Rc::from([]);
        let empty_d: Rc<[(bool, Name)]> = Rc::from([]);
        let empty_e: Rc<[(Name, Name, bool)]> = Rc::from([]);
        let empty_red: Rc<[(Name, Red)]> = Rc::from([]);
        let records: Rc<[Record]> = Rc::from([record]);
        let saved = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &records, None, None, None, &empty_red);
        w.step((Kinds::NextDeclaration, [0; 3]));
        let found = w.search(goal);
        Core::exit_entries(&mut w.m, saved);
        found
    });
    assert_eq!(found, ["memberB", "none"]);
}

/// The answers about a definition after it was forgotten and added with another value, and after the steps `then`.
fn answers_of_a_replaced_definition(then: &[Op]) -> [String; 2] {
    use Kinds::*;
    let mut w = World::new();
    let goal = w.goals[5].1;
    for op in [(Instance, [7, 0, 0]), (Reducibility, [1, 0, 0]), (Forget, [1, 0, 0]), (AddAgain, [1, 1, 0])] { w.step(op); }
    let before = w.search(goal);
    for &op in then { w.step(op); }
    [before, w.search(goal)]
}

/// Pointing a name at its earlier constant changes what the answers about it are, in the declaration that found them
/// and in the next.
#[test]
fn answers_follow_a_repointed_constant() {
    use Kinds::*;
    assert_eq!(answers_of_a_replaced_definition(&[(Repoint, [1, 0, 0])]), ["none", "member"]);
    assert_eq!(answers_of_a_replaced_definition(&[(Repoint, [1, 0, 0]), (NextDeclaration, [0; 3])]), ["none", "member"]);
}

/// So does forgetting it and adding it as it was.
#[test]
fn answers_follow_a_definition_added_again() {
    use Kinds::*;
    assert_eq!(answers_of_a_replaced_definition(&[(Forget, [1, 0, 0]), (AddAgain, [1, 0, 0])]), ["none", "member"]);
}

/// The answers set aside while a layer's instance is visible follow the constant too.
#[test]
fn answers_a_layer_set_aside_follow_a_repointed_constant() {
    use Kinds::*;
    let steps = [(Instance, [0, 0, 1]), (Repoint, [1, 0, 0]), (Select, [0; 3]), (NextDeclaration, [0; 3])];
    assert_eq!(answers_of_a_replaced_definition(&steps), ["none", "member"]);
    let steps = [(Instance, [0, 0, 1]), (Forget, [1, 0, 0]), (AddAgain, [1, 0, 0]), (Select, [0; 3]), (NextDeclaration, [0; 3])];
    assert_eq!(answers_of_a_replaced_definition(&steps), ["none", "member"]);
}

/// Selecting a layer recorded in an outer overlay depth replays that journal underneath active overlays,
/// updates each overlay's saved pre-overlay snapshot so the selection persists on exit, and preserves
/// overlay payloads and inner takes (including `MODULE_LAYER` takes inside overlays).
#[test]
fn select_record_layers_replays_outer_journal_under_active_overlays() {
    let mut w = World::new();
    let goal_class = w.goals[0].1;
    let goal_late = w.goals[2].1;
    let empty_r: Rc<[Record]> = Rc::from([]);
    let empty_d: Rc<[(bool, Name)]> = Rc::from([]);
    let empty_e: Rc<[(Name, Name, bool)]> = Rc::from([]);
    let empty_red: Rc<[(Name, Red)]> = Rc::from([]);

    // Depth 0: layer 1 registers `first : Class`.
    let first = w.instance(0, 0, None).unwrap();
    let outer0 = w.m.enter_record_layer(1);
    w.m.add_held_entry(&first);
    w.m.leave_record_layer(outer0);
    assert_eq!(w.search(goal_class), "first");

    // Depth 1 overlay registers `late : Late` (with `late_class` added inside depth 1 in `MODULE_LAYER`).
    let late = w.instance(4, 0, None).unwrap();
    let ov1_records: Rc<[Record]> = Rc::from([late]);
    let saved1 = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &ov1_records, None, None, None, &empty_red);
    w.m.add_held_entry(&Record::Class { name: w.late_class, out_params: vec![], out_level_params: vec![] });
    assert_eq!(w.search(goal_late), "late");

    // Depth 1 also adds layer 5 (`second : Class` at lower priority 10, so `first` wins while visible).
    let second = w.instance(1, 1, None).unwrap();
    let outer1 = w.m.enter_record_layer(5);
    w.m.add_held_entry(&second);
    w.m.leave_record_layer(outer1);
    assert_eq!(w.search(goal_class), "first");

    // Depth 2 overlay adds nothing to `Class`.
    let saved2 = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &empty_r, None, None, None, &empty_red);

    // Hide outer layer 1 while at depth 2: `first` leaves, `second` wins, and `late` + `late_class` stay.
    assert!(w.m.would_select_record_layers(&|l| (l == 1).then_some(false)));
    assert!(w.m.select_record_layers(&|l| (l == 1).then_some(false)));
    assert_eq!(w.search(goal_class), "second");
    assert_eq!(w.search(goal_late), "late");

    // Exiting depth 2 and depth 1 keeps layer 1 hidden at depth 0 (saved pre-overlay snapshot was updated), and what was
    // added inside them.
    Core::exit_entries(&mut w.m, saved2);
    assert_eq!(w.search(goal_class), "second");
    Core::exit_entries(&mut w.m, saved1);
    assert_eq!(w.search(goal_class), "second");

    // Re-enter an overlay while layer 1 is hidden, then restore layer 1 inside it: visible inside and after exit.
    let saved3 = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &ov1_records, None, None, None, &empty_red);
    assert_eq!(w.search(goal_class), "second");
    assert!(w.m.select_record_layers(&|l| (l == 1).then_some(true)));
    assert_eq!(w.search(goal_class), "first");
    Core::exit_entries(&mut w.m, saved3);
    assert_eq!(w.search(goal_class), "first");
}

/// Reducibility scope changes made between an outer journal's base and an overlay's entry are preserved
/// across outer-journal replay and survive overlay exit.
#[test]
fn select_record_layers_preserves_red_scope_across_outer_replay() {
    use crate::info::{RedScopeChange, RedScopeEvent};
    use std::sync::Arc;

    let mut w = World::new();
    let empty_r: Rc<[Record]> = Rc::from([]);
    let empty_d: Rc<[(bool, Name)]> = Rc::from([]);
    let empty_e: Rc<[(Name, Name, bool)]> = Rc::from([]);
    let empty_red: Rc<[(Name, Red)]> = Rc::from([]);
    let target = w.m.n("redTarget");

    // Depth 0: layer 1 creates an EntryJournal with the initial (empty) RedScope in `J0.base`.
    let first = w.instance(0, 0, None).unwrap();
    let outer0 = w.m.enter_record_layer(1);
    w.m.add_held_entry(&first);
    w.m.leave_record_layer(outer0);

    // Change RedScope at depth 0 AFTER `J0.base` was saved.
    let scope0 = Arc::new(vec![RedScopeEvent {
        after: 0,
        change: RedScopeChange::Local(target, Red::Reducible),
    }]);
    w.m.info.red.set_scope(&scope0);
    assert_eq!(w.m.info.red(target), Red::Reducible);

    // Enter depth 1 overlay, then change RedScope inside depth 1 as well.
    let saved1 = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &empty_r, None, None, None, &empty_red);
    let scope1 = Arc::new(vec![
        RedScopeEvent { after: 0, change: RedScopeChange::Local(target, Red::Reducible) },
        RedScopeEvent { after: 0, change: RedScopeChange::Local(target, Red::Irreducible) },
    ]);
    w.m.info.red.set_scope(&scope1);
    assert_eq!(w.m.info.red(target), Red::Irreducible);

    // Hide depth-0 layer 1 from inside depth 1: both depth-1 and depth-0 RedScopes must survive.
    assert!(w.m.select_record_layers(&|l| (l == 1).then_some(false)));
    assert_eq!(w.m.info.red(target), Red::Irreducible);

    Core::exit_entries(&mut w.m, saved1);
    assert_eq!(w.m.info.red(target), Red::Reducible);
}

/// Rolling back a `Checkpoint` taken inside a promoted `SimpOnly` overlay rolls back its promoted pre-overlay
/// snapshot in `open_overlays[0]` together with `entry_journals`.
#[test]
fn promoted_simp_only_snapshot_rolls_back_with_checkpoint() {
    let mut w = World::new();
    let empty_r: Rc<[Record]> = Rc::from([]);
    let empty_d: Rc<[(bool, Name)]> = Rc::from([]);
    let empty_e: Rc<[(Name, Name, bool)]> = Rc::from([]);
    let empty_red: Rc<[(Name, Red)]> = Rc::from([]);

    // Enter top-level `SimpOnly` overlay (no journals, empty `other`, no `instances`).
    let saved_simp = Core::enter_entries(&mut w.m, &empty_r, &empty_d, &empty_e, &empty_r, None, None, None, &empty_red);
    assert!(w.m.simp_only_overlay.is_some());
    assert!(w.m.open_overlays.is_empty());

    // Take checkpoint BEFORE promotion, promote via a layer take, then roll back: overlay stays open cleanly.
    let cp_before_promote = w.m.environment_checkpoint();
    let first = w.instance(0, 0, None).unwrap();
    let outer = w.m.enter_record_layer(1);
    w.m.add_held_entry(&first);
    w.m.leave_record_layer(outer);
    assert!(w.m.simp_only_overlay.is_none());
    assert_eq!(w.m.open_overlays.len(), 1);
    w.m.restore_environment(&cp_before_promote);
    assert_eq!(w.m.open_overlays.len(), 1);

    // Take checkpoint AFTER promotion, mutate `open_overlays[0]` via `patch_outer_aux`, then roll back.
    let cp_after_promote = w.m.environment_checkpoint();
    let probe = w.m.n("probeRed");
    w.m.patch_outer_aux(0, 1, false, Some(probe), &mut |info| {
        info.red.insert(probe, Red::Irreducible);
    }, &mut |_| {});
    assert_eq!(w.m.open_overlays[0].saved.entries.info().red.get(&probe).copied(), Some(Red::Irreducible));
    w.m.restore_environment(&cp_after_promote);
    assert_eq!(w.m.open_overlays[0].saved.entries.info().red.get(&probe).copied(), None);

    Core::exit_entries(&mut w.m, saved_simp);
    assert_eq!(w.m.info.red.get(&probe).copied(), None);
}
