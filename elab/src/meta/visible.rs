//! Per-module environments: a declaration of module M sees the constants and entries of M and its import closure,
//! what a build of M sees.
use super::Meta;
use crate::info::ALWAYS;
use crate::env::{Const, Kind, LazyExpr, NestedRecursors, RecRule};
use crate::expr::Expr;
use crate::modules::Exported;
use crate::name::Name;

impl crate::info::SeesEntry for Meta {
    fn sees_entry(&self, module: u32, origin: Name) -> bool {
        self.visible_entry(module, origin)
    }
}

impl Meta {
    /// Whether the current declaration sees entries module `m` added.
    #[inline]
    pub fn visible_module(&self, m: u32) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| v.contains(m))
    }
    /// Whether the current declaration sees an entry module `m` added on declaration `n`, which Lean exports only
    /// at the private level when `n` is private (the simp extension's `exportEntry?`).
    #[inline]
    pub fn visible_entry(&self, m: u32, n: Name) -> bool {
        m == ALWAYS || self.visible.as_ref().is_none_or(|v| self.modules.as_ref().expect("modules").sees_entry(v, m, || self.st.names.is_private(n)))
    }
    /// Which constant named `n` the current declaration sees (with `--module-env`, as a build of its module does: maybe
    /// none, or its axiom form) and whether as its axiom form, without decoding it or noting the lookup as `find` does;
    /// a decision that needs the constant's kind reads it from its record.
    pub(crate) fn seen_form<const KERNEL: bool>(&self, n: Name) -> Option<(usize, bool)> {
        let i = self.env.index_of(n)?;
        if self.is_kernel_only(i) {
            return KERNEL.then_some((i, false));
        }
        let modules = || self.modules.as_ref().expect("modules");
        if self.exported_lookup {
            return match modules().public_form(i, self.visible_constants.as_ref()) {
                Exported::AsIs => Some((i, false)),
                Exported::Axiom => Some((i, true)),
                Exported::Absent => None,
            };
        }
        let axiom = match &self.visible_constants {
            None => false,
            Some(v) => modules().seen_as(v, i, || self.env.kind_tag(&self.st, i) == Kind::AXIOM)?,
        };
        // A definition in the native public scope: its axiom when its module exports it as one.
        if self.view == super::View::Public && !axiom && self.env.kind_tag(&self.st, i) == Kind::DEFINITION
            && modules().public_form(i, self.visible_constants.as_ref()) == Exported::Axiom
        {
            return Some((i, true));
        }
        Some((i, axiom))
    }
    /// The `i`-th constant, or its axiom form.
    #[inline]
    pub(crate) fn materialized(&self, i: usize, axiom: bool) -> &crate::env::Const {
        let c = self.env.at(&self.st, i);
        if !axiom { return c; }
        self.modules.as_ref().expect("modules").axiom_form(i, c).expect("an axiom export's constant")
    }

    /// The declaring module adds only `Declaration.getNames` to its elaboration environment. After import, its
    /// private module data brings the other kernel constants into the elaboration environment as well.
    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.env.is_kernel_only(i)
            && self.modules.as_ref().is_none_or(|modules| modules.current == Some(modules.of_const(i)))
    }
    /// The modules the current declaration sees (after `enter_module`), each with whether it sees the module's private
    /// part: Lean code run for it sees their entries at that level.
    pub fn module_view(&self) -> Vec<(Name, bool)> {
        self.modules.as_ref().expect("modules").view(self.visible.as_ref().expect("module_view before enter_module"))
    }
    /// [`Meta::module_view`] in the order of the current module's imports (`Modules::import_order`).
    pub fn module_import_order(&self) -> Vec<(Name, bool)> {
        let modules = self.modules.as_ref().expect("modules");
        modules.import_order(modules.current.expect("module_import_order before enter_module"), self.visible.as_ref().expect("module_import_order before enter_module"))
    }
    /// The well-founded-recursion equation information of function `n` (Lean's `WF.eqnInfoExt`), if it has some.
    pub fn wf_eqn_info(&self, n: Name) -> Option<&crate::env::WfEqnInfo> {
        self.env.wf_get(&self.st, n)
    }
    /// The structural-recursion equation information of function `n` (Lean's `Structural.eqnInfoExt`), if it has some.
    pub fn structural_eqn_info(&self, n: Name) -> Option<&crate::env::StructuralEqnInfo> {
        self.env.structural_get(&self.st, n)
    }
    /// Lean's `hasExposedBody`: whether `n` has its value in the current environment's public view.
    pub fn has_exposed_body(&self, n: Name) -> bool {
        if let Some(entry) = self.aux.entry(n) {
            self.find_aux(entry);
            return entry.get(self.is_export_module()).is_some_and(|c| c.has_value());
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) {
            return self.find(n).is_some_and(|c| c.has_value());
        }
        let Some((i, c)) = self.env.get_indexed(&self.st, n) else { return false };
        c.has_value() && self.modules.as_ref().expect("the snapshot's modules").exposed(i, self.visible_constants.as_ref())
    }
    /// Lean's `env.isExporting`, which only a `module` file's environment takes on (`setExporting`): its public scope
    /// sees the public environment.
    pub fn public_scope(&self) -> bool {
        self.exporting && self.is_export_module()
    }

    pub(super) fn is_export_module(&self) -> bool {
        self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| ms.is_module(c)))
    }
    /// Lean's `getDefaultInstances`: the default instances of `class` with their priorities, oldest first; in the
    /// public scope only those the public environment has, so that a privately imported one does not leak into it.
    pub fn default_instances(&self, class: Name) -> Vec<(Name, u32)> {
        let defs = self.info.default_instances_of(class);
        if self.public_scope() {
            defs.into_iter().filter(|&(n, _)| self.contains_public(n)).collect()
        } else {
            defs
        }
    }
    /// Lean's `contains` in the public environment: an axiom export exists even without an exposed body. A
    /// constant the current declaration added (not indexed until it ends) is public unless private, as `addDecl`
    /// exports it.
    pub fn contains_public(&self, n: Name) -> bool {
        if !self.contains(n) {
            return false;
        }
        if let Some(entry) = self.aux.entry(n) {
            return entry.get(self.is_export_module()).is_some();
        }
        if self.modules.as_ref().is_some_and(|ms| ms.current.is_some_and(|c| !ms.is_module(c))) { return true; }
        let Some(i) = self.env.index_of(n) else { return !self.st.names.is_private(n) };
        self.modules.as_ref().expect("the snapshot's modules").contains_public(i, self.visible_constants.as_ref())
    }
    /// Add a constant the elaboration of a command made (Lean's `addDecl`), for the rest of the run: its terms are
    /// persisted, `find` sees it at once, and with the snapshot's modules it is a constant of the current module,
    /// which importers not seeing that module's private part see as `export` says.
    /// Lean's `addDecl` of an inductive block (its types and constructors, `Kind::Induct`'s flags placeholders): the
    /// kernel checks it at once, and its types with the kernel's flags, its constructors and the kernel's recursors
    /// (their binders named as Lean's kernel names them) are added as `add_const` adds constants. Errs without a
    /// kernel, and with the kernel's error.
    /// The module's constants before the block are declared first, as Lean's `addDecl` has checked them at their
    /// commands.
    pub fn declare_inductive(&mut self, block: &[Const], nested: NestedRecursors) -> Result<(), String> {
        let mut names = rustc_hash::FxHashSet::default();
        for c in block {
            if !names.insert(c.name) || self.find(c.name).is_some() {
                return Err(format!("(kernel) constant has already been declared '{}'", self.st.names.display(c.name)));
            }
        }
        self.select_kernel_branch();
        let kernel = self.kernel.as_mut().ok_or("no kernel")?;
        let before: Vec<Const> = self.kernel_pending.iter().filter_map(|&n| self.env.get(&self.st, n).cloned()).collect();
        kernel.check(&self.st, &self.env, &before.iter().collect::<Vec<_>>())?;
        // Raw inductive blocks take addDecl’s synchronous path and retain their kernel form in the export.
        let mut checked = kernel.inductive(&mut self.st, block)?;
        self.name_inductive_recursors(&mut checked)?;
        for c in checked {
            let kernel_only = nested == NestedRecursors::Kernel && matches!(c.kind, Kind::Rec { .. })
                && !block.iter().any(|decl| matches!(decl.kind, Kind::Induct { .. })
                    && self.st.names.find_str(decl.name, "rec") == Some(c.name));
            let i = self.env.len();
            self.add_const(c, if kernel_only { Exported::Absent } else { Exported::AsIs });
            if kernel_only {
                self.env.mark_kernel_only(i);
            }
        }
        self.kernel_pending.clear();
        Ok(())
    }
    pub fn add_const(&mut self, c: Const, export: Exported) {
        self.environment_generation += 1;
        let kind = match c.kind {
            Kind::Def { value, hints, all, partial } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Def { value, hints, all, partial }
            }
            Kind::Thm { value, all } => {
                let value = if let Some(e) = value.get_ready() {
                    LazyExpr::ready(self.st.persist(e).expect("the persistent segment is full"))
                } else {
                    value
                };
                Kind::Thm { value, all }
            }
            Kind::Opaque { value, all } => {
                let value = self.st.persist(value).expect("the persistent segment is full");
                Kind::Opaque { value, all }
            }
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
                let rules = rules.into_iter().map(|r| RecRule { rhs: self.st.persist(r.rhs).expect("the persistent segment is full"), ..r }).collect();
                Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
            }
            k => k,
        };
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        let c = Const { ty, kind, ..c };
        // A recursive function's provisional axiom lives in the declaration overlay. Publishing its
        // definition must replace that lookup too, while earlier checkpoints retain their axiom.
        if self.aux.entry(c.name).is_some() {
            self.aux.push(c.clone(), export);
        }
        if self.kernel.is_some() {
            self.kernel_pending.push(c.name);
        }
        // A name a module outside this one's import closure also defines (Lean allows that): both constants kept. So
        // too a constant of an environment the Lean code the engine works for went back from, which other environments
        // still have (`branch_view`).
        let i = match self.env.index_of(c.name) {
            Some(_) if self.branch_hides(c.name) => self.env.push_repeated(c.clone()),
            Some(j) if !self.sees_const(j) => {
                self.env.push_repeated(c.clone())
            }
            _ => self.env.push(c.clone()),
        };
        if self.environment_limit != usize::MAX { self.environment_limit = self.env.len(); }
        if let Some(modules) = &mut self.modules {
            let m = modules.current.expect("add_const outside a module");
            modules.push_const(m, i, &c, export);
        }
        self.branch_take_up(c.name);
        if let Some(kernel) = &mut self.kernel {
            kernel.published(&self.env, i);
        }
    }
    /// Register an artifact-backed constant lazily during `Zygote::install` (`restore_artifact`) without decoding its
    /// terms or constant record.
    pub(crate) fn add_lazy_const(&mut self, name: Name, source: (u32, u32), lparams: u32, export: Exported) {
        self.environment_generation += 1;
        let i = match self.env.index_of(name) {
            Some(_) if self.branch_hides(name) => self.env.push_repeated_lazy(name, source, lparams),
            Some(j) if !self.sees_const(j) => self.env.push_repeated_lazy(name, source, lparams),
            _ => self.env.push_lazy(name, source, lparams),
        };
        if self.environment_limit != usize::MAX { self.environment_limit = self.env.len(); }
        if let Some(modules) = &mut self.modules {
            let m = modules.current.expect("add_lazy_const outside a module");
            modules.push_lazy_const(m, i, export);
        }
        self.branch_take_up(name);
        if let Some(kernel) = &mut self.kernel {
            kernel.published(&self.env, i);
        }
    }
    /// `c`, the module's checked constant of its name, in place of the installation the module's elaboration had
    /// (a refused declaration's preliminary constant): the modules after it see `c`.
    pub fn install_checked_const(&mut self, c: Const) {
        let old = self.env.index_of(c.name).expect("the module's constant of the name");
        let i = self.env.push_repeated(c.clone());
        self.env.unlist(c.name, |j| j != old);
        if let Some(modules) = &mut self.modules {
            modules.replace_const(old, i, &c);
        }
        self.environment_generation += 1;
    }
    /// Take up `c`, a constant the current module realizes, as the environment's constant of its name when a module
    /// its environment has added an identical one (Lean merges such realizations on import), exported as `export`:
    /// whether it did. Identical as Lean's `subsumesInfo` has it: the same universe parameters and kind, types
    /// alpha-equivalent, and the same value but for a theorem's.
    pub fn adopt_const(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        let k = self.env.at(&self.st, i).clone();
        let st = &mut self.st;
        let mut persist = |e: Expr| st.persist(e).expect("the persistent segment is full");
        let same_value = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => h == g && x == y && p == q && persist(*a) == *b,
            (Kind::Opaque { value: a, all: x }, Kind::Opaque { value: b, all: y }) => x == y && persist(*a) == *b,
            _ => false,
        };
        // `subsumesInfo`: the types `==`, which is alpha equivalence (binder names aside).
        let ty = persist(c.ty);
        if !same_value || c.lparams != k.lparams || c.unsafe_ != k.unsafe_ || !alpha_eq(&self.st, ty, k.ty, &mut rustc_hash::FxHashSet::default()) {
            return false;
        }
        let Some(modules) = &mut self.modules else { return false };
        let m = modules.current.expect("adopt_const outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// A file build's measurement on stand-ins: adopt the constant of `c`'s name that a stock stand-in module realized
    /// when `c` equals it up to binder names (universe parameters, safety and kind the same; the types, and the
    /// values but a theorem's, alpha-equivalent). False when no stand-in made it or they differ.
    pub fn adopt_stand_in_realization(&mut self, c: &Const, export: Exported) -> bool {
        let Some(i) = self.loaded_copy(c.name) else { return false };
        let k = self.env.at(&self.st, i).clone();
        let Some(modules) = &self.modules else { return false };
        if !modules.is_stand_in(modules.of_const(i)) || c.lparams != k.lparams || c.unsafe_ != k.unsafe_ {
            return false;
        }
        let mut seen = rustc_hash::FxHashSet::default();
        let ty = self.st.persist(c.ty).expect("the persistent segment is full");
        if !alpha_eq(&self.st, ty, k.ty, &mut seen) {
            return false;
        }
        let same = match (&c.kind, &k.kind) {
            (Kind::Thm { all: x, .. }, Kind::Thm { all: y, .. }) => x == y,
            (Kind::Axiom, Kind::Axiom) => true,
            (Kind::Def { value: a, hints: h, all: x, partial: p }, Kind::Def { value: b, hints: g, all: y, partial: q }) => {
                let a = self.st.persist(*a).expect("the persistent segment is full");
                h == g && x == y && p == q && alpha_eq(&self.st, a, *b, &mut seen)
            }
            _ => false,
        };
        if !same {
            return false;
        }
        let modules = self.modules.as_mut().expect("modules");
        let m = modules.current.expect("adopt outside a module");
        modules.adopt(m, i, &k, export);
        self.env.point(i);
        self.environment_generation += 1;
        true
    }
    /// Take up a record of `TermElab.lean meta` (an attribute, an instance, reducibility, …) that the current
    /// module adds (Lean's `modifyEnv` on an extension), for the rest of the run: in force at once, with the caches
    /// built on instances dropped.
    pub fn add_entry(&mut self, r: &crate::record::Record) {
        self.log_entry(r);
        self.add_logged_entry(self.record_layer, r);
    }
    /// Log record `r` for the meta layer's states of the current module (`crate::elab::lean_meta::log_record`) in
    /// the current layer, which has taken an entry once a Lean layer: Lean code sees its entries from now on, as
    /// Lean's `modifyEnv` on an extension puts them in the environment it makes.
    pub fn log_entry(&mut self, r: &crate::record::Record) -> crate::record::RecordLayer {
        let (names, modules) = (&self.st.names, self.modules.as_ref());
        crate::elab::lean_meta::log_record(|| {
            let modules = modules.expect("log_entry outside a module");
            names.display(modules.name(modules.current.expect("log_entry outside a module"))).to_string()
        }, r, self.record_layer);
        if self.record_layer != crate::record::MODULE_LAYER {
            self.layer_used = true;
        }
        self.record_layer
    }
    /// `add_entry` of a record `log_entry` logged: in force for the rest of the run.
    pub fn add_logged_entry(&mut self, layer: crate::record::RecordLayer, r: &crate::record::Record) {
        if let Some(added) = self.overlay_entries.last_mut() {
            added.push((layer, r.clone()));
        }
        self.take_entry(layer, r);
    }
    /// `add_entry` of a record whose entry Lean's extension state already holds (Lean code made it): in force
    /// natively, and not logged for the meta layer's states.
    pub fn add_held_entry(&mut self, r: &crate::record::Record) {
        self.take_entry(self.record_layer, r);
    }
    /// `add_held_entry` of a record of a finished module being installed. Its `extraModUses` entry is left out:
    /// only the module itself reads it while it is elaborated, as an import's state starts empty
    /// (`addImportedFn _ := {}`).
    pub fn install_entry(&mut self, r: &crate::record::Record) {
        if !matches!(r, crate::record::Record::ExtraModUse { .. }) {
            self.add_held_entry(r);
        }
    }
    /// Record `r` in force (`add_held_entry`), whatever layer takes it.
    pub(crate) fn apply_entry(&mut self, r: &crate::record::Record) {
        self.environment_generation += 1;
        let module = self.modules.as_ref().and_then(|m| m.current).expect("add_entry outside a module");
        crate::elab::lean_meta::note_record(&self.st.names, r);
        let rebuild = matches!(r, crate::record::Record::Instance { .. }) && self.local.local_count != 0;
        if rebuild {
            self.clear_local_instance_suffix();
        }
        // A dependency new to the module's `extraModUses` is Lean's `modifyEnv` in `MetaM`, which drops the
        // `synthInstance` cache.
        if let crate::record::Record::ExtraModUse { module: dep, exported, meta } = *r
            && !self.info.extra_mod_uses.contains_key(&(module, dep, exported, meta))
        {
            self.synth.change_view(("extraModUses", dep, exported, meta));
        }
        let first = self.info.instances.len();
        if self.info.add_record(&mut self.st.names, r, module) {
            for index in first..self.info.instances.len() {
                self.index_instance_registration(index as u32);
            }
            self.extend_instance_view(first, rebuild);
            self.registered_view(r);
        }
        // Instance answers and candidates kept across declarations were found under the reducibility settings in force.
        if let crate::record::Record::Reducibility { name, status, scope } = r {
            if scope.is_none() && crate::core::Core::module_of(self, *name).is_some() {
                self.info.red.add_extra(None, *name, crate::info::Red::from_record(status));
            }
            self.reducibility_view_changed();
        }
        if matches!(r, crate::record::Record::UnificationHint { .. }) {
            self.unification_hints_changed();
        }
    }

    /// Apply the records of an entry of Lean code's environment (`enter_entries`): those that add to the simp sets as
    /// an earlier entry that added the same to the same sets made them (`Info::entered_simp`), the others one by one.
    pub(crate) fn apply_entered_records(&mut self, records: &[crate::record::Record]) {
        use crate::record::Record;
        let is_simp = |r: &&Record| matches!(r, Record::SimpThm { .. } | Record::SimpUnfold { .. } | Record::SimpUnfoldThms { .. });
        let simp: Vec<crate::record::Record> = records.iter().filter(is_simp).cloned().collect();
        let from = self.info.simp_identity();
        let entered = !simp.is_empty() && self.info.entered_simp(&simp);
        self.info.enter_simp(true);
        for r in records {
            if entered && is_simp(&r) {
                self.environment_generation += 1;
                continue;
            }
            self.apply_entry(r);
        }
        if !entered && !simp.is_empty() {
            self.info.keep_entered_simp(from, simp);
        }
        self.info.enter_simp(false);
    }

    pub(crate) fn reducibility_view_changed(&mut self) {
        self.xcache.clear_answers();
        self.xcands.clear();
        self.synth.clear_scope_caches();
        self.synth.change_view(self.info.red.version());
    }
    /// The constant named `n` the current module's environment has, of a module in its whole import closure or the
    /// module itself (Lean's import loads them all, its realizations found there): the one it resolves `n` to when
    /// that one, else the one latest in its import order.
    pub fn loaded_copy(&self, n: Name) -> Option<usize> {
        let i = self.env.index_of(n)?;
        if self.loads_const(i) {
            return Some(i);
        }
        let ms = self.modules.as_ref();
        let ranked = |j: usize| ms.and_then(|ms| self.import_rank.get(ms.of_const(j) as usize)).map_or(0, |&r| r.wrapping_add(1));
        self.env.copies(n)?.iter().map(|&j| j as usize).filter(|&j| self.loads_const(j)).max_by_key(|&j| ranked(j))
    }
    /// Whether the module loads module `m`'s data.
    pub(crate) fn loads_module_data(&self, m: u32) -> bool {
        self.loaded.as_ref().is_none_or(|l| l.contains(m))
    }
    /// Whether the current module's environment loads the environment's `i`-th constant (its module is in the
    /// module's import closure, or it is the module's own).
    pub(crate) fn loads_const(&self, i: usize) -> bool {
        match (&self.modules, &self.loaded) {
            (Some(ms), Some(l)) => l.contains(ms.of_const(i)),
            _ => true,
        }
    }
    /// Whether a constant named `n` is in the current module's import closure or the module itself.
    pub fn sees_name(&self, n: Name) -> bool {
        self.env.index_of(n).is_some_and(|i| self.sees_const(i))
    }
    /// Whether the current module sees the `i`-th constant's module (every constant without modules).
    fn sees_const(&self, i: usize) -> bool {
        match (&self.modules, &self.visible_constants) {
            (Some(ms), Some(v)) => v.contains(ms.of_const(i)),
            _ => true,
        }
    }

    /// Elaborate the following declarations as declarations of `module`: see only its import closure and itself.
    /// Cross-declaration results that depend on what is visible (instance answers and candidates) are dropped.
    pub fn enter_module(&mut self, module: Name) {
        // No environment layer of an earlier module can be selected again: its journals' entries, taken in that
        // module's view, are settled before the view changes.
        self.settle_record_layers();
        self.root_kernels.close();
        self.entries_changed();
        let modules = self.modules.as_mut().expect("enter_module without the snapshot's modules");
        let m = modules.index(module).unwrap_or_else(|| panic!("module {} not in the environment", self.st.names.display(module)));
        modules.current = Some(m);
        self.kernel_pending.clear();
        let rank = modules.import_rank(m);
        let visible = modules.visible(m);
        // Instance answers and candidates and constant instantiations start empty in each module: a module's count
        // depends on its own source and imports, not on the modules a lane elaborated before it (ideas/heartbeats.md,
        // rule 6).
        self.import_rank = rank.into();
        self.xcache.clear_answers();
        self.xcands.clear();
        self.lasting.begin_module();
        // Each name more than one module defines: the constant this module sees, through its own module or a module
        // that adopted it (`Modules::seen_as`), never another module's. Lean's import adds the modules in import order
        // and a copy replaces an earlier one it subsumes: a copy seen whole replaces its axiom view (`subsumesInfo`),
        // and of equal forms the one latest in the import order stands, whatever order the build loaded them in.
        let ranked = |i: usize| self.import_rank.get(modules.of_const(i) as usize).map_or(0, |&r| r.wrapping_add(1));
        let repeated: Vec<usize> = self.env.repeated()
            .filter_map(|(_, is)| {
                let latest = |whole: bool| is.iter().map(|&i| i as usize)
                    .filter(|&i| modules.seen_as(&visible, i, || false).is_some_and(|axiom| !axiom || !whole))
                    .max_by_key(|&i| ranked(i));
                latest(true).or_else(|| latest(false))
            })
            .collect();
        for i in repeated {
            self.env.point(i);
        }
        self.import_revision = Some((self.env.revision(), self.env.len()));
        self.loaded = Some(modules.loaded(m));
        if self.visible.as_ref() == Some(&visible) {
            return;
        }
        // The view is over the environment's instances: the scope's local ones go first, and the next declaration
        // sets its own.
        self.clear_local_instance_suffix();
        let modules = self.modules.as_ref().expect("modules");
        self.import_all_modules = modules.view(&visible).into_iter()
            .filter_map(|(n, _)| (n != module && visible.private(modules.index(n).expect("visible module"))).then_some(n)).collect();
        self.info.module_view(&self.st.names, modules, &visible);
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
        self.initialize_instance_view();
        self.synth.view = 0;
        self.synth.change_view(m);
    }

    /// The view of the current module's stand-in (`Modules::stand_in`, current), entered after its module: the module's
    /// view with the stand-in's own constants, which its lookups then find.
    pub fn enter_stand_in_view(&mut self) {
        let modules = self.modules.as_ref().expect("the build's modules");
        let visible = modules.visible(modules.current.expect("the stand-in module"));
        self.environment_generation += 1;
        self.visible_constants = Some(visible.clone());
        self.visible = Some(visible);
    }
}

impl Meta {
    /// Lean's refusal of the current module's imports (`importModules`' `throwAlreadyImported`): a name two modules of
    /// its import closure both declare, in the forms it sees them, where neither copy subsumes the other. Lean adds the
    /// closure's modules in import order and keeps a copy that subsumes the one before it; the message names the
    /// module whose copy was refused and the module that first declared the name.
    pub fn import_conflict(&self) -> Option<String> {
        let modules = self.modules.as_ref().expect("import_conflict without the snapshot's modules");
        let m = modules.current.expect("import_conflict before enter_module");
        let visible = self.visible.as_ref().expect("import_conflict before enter_module");
        let rank = modules.import_rank(m);
        let mut conflicts = Vec::new();
        for (name, is) in self.env.repeated() {
            let mut copies: Vec<(u32, u32, &Const)> = is.iter().filter_map(|&i| {
                // A constant no module owns (`ALWAYS`) is no import's declaration.
                let owner = modules.of_const(i as usize);
                let r = *rank.get(owner as usize)?;
                if owner == m || r == u32::MAX { return None; }
                modules.as_seen(visible, i as usize, self.env.at(&self.st, i as usize)).map(|c| (r, owner, c))
            }).collect();
            // One copy per module, its last: a module that declares a name again after the kernel refused it (or
            // independently realizes it twice) exports one constant of the name, as Lean's import sees it.
            copies.sort_by_key(|&(r, _, _)| r);
            copies.dedup_by(|later, earlier| {
                if later.1 == earlier.1 { std::mem::swap(later, earlier); true } else { false }
            });
            let Some(&(_, first, mut kept)) = copies.first() else { continue };
            for &(r, owner, c) in &copies[1..] {
                if self.subsumes(c, kept) {
                    kept = c;
                } else if !self.subsumes(kept, c) {
                    conflicts.push((r, owner, name, first));
                    break;
                }
            }
        }
        // Lean stops at the first module of the import order whose constant it refuses.
        let (_, owner, name, first) = conflicts.into_iter().min_by_key(|&(r, _, n, _)| (r, self.st.names.display(n)))?;
        let names = &self.st.names;
        Some(format!("import {} failed, environment already contains '{}' from {}",
            names.display(modules.name(owner)), names.display(name), names.display(modules.name(first))))
    }

    /// Lean's `subsumesInfo`: whether importing `a` over `b`, of one name, keeps `a` without a conflict.
    fn subsumes(&self, a: &Const, b: &Const) -> bool {
        a.name == b.name && a.lparams == b.lparams && alpha_eq(&self.st, a.ty, b.ty, &mut Default::default()) && match (&a.kind, &b.kind) {
            (Kind::Thm { .. }, Kind::Thm { .. }) => a.all() == b.all(),
            (Kind::Thm { .. }, Kind::Axiom) => a.all() == [b.name] && !b.unsafe_,
            (Kind::Axiom, Kind::Axiom) => a.unsafe_ == b.unsafe_ && self.is_prop_cheap(a.ty),
            _ => false,
        }
    }

    /// Lean's `isPropCheap`: whether `ty` is `∀ ..., p xs...` where `p`'s type is `∀ args..., Prop` with as many `args`
    /// as `xs`.
    fn is_prop_cheap(&self, ty: Expr) -> bool {
        use crate::expr::E;
        let mut ty = ty;
        while let E::Pi(_, _, _, body) = self.st.get(ty) { ty = body; }
        let mut args = 0;
        while let E::App(f, _) = self.st.get(ty) { ty = f; args += 1; }
        let E::Const(n, _) = self.st.get(ty) else { return false };
        let Some(decl) = self.env.get(&self.st, n) else { return false };
        let mut p = decl.ty;
        for _ in 0..args {
            let E::Pi(_, _, _, body) = self.st.get(p) else { return false };
            p = body;
        }
        matches!(self.st.get(p), E::Sort(l) if self.st.lv.is_zero(l))
    }
}

/// Whether `a` and `b` are equal up to binder names and binder infos.
pub(crate) fn alpha_eq(st: &crate::env::Store, a: Expr, b: Expr, seen: &mut rustc_hash::FxHashSet<(Expr, Expr)>) -> bool {
    use crate::expr::E;
    if a == b || !seen.insert((a, b)) {
        return true;
    }
    match (st.get(a), st.get(b)) {
        (E::App(f, x), E::App(g, y)) => alpha_eq(st, f, g, seen) && alpha_eq(st, x, y, seen),
        (E::Lam(_, _, t, x), E::Lam(_, _, u, y)) | (E::Pi(_, _, t, x), E::Pi(_, _, u, y)) => alpha_eq(st, t, u, seen) && alpha_eq(st, x, y, seen),
        (E::Let(_, t, v, x, _), E::Let(_, u, w, y, _)) => alpha_eq(st, t, u, seen) && alpha_eq(st, v, w, seen) && alpha_eq(st, x, y, seen),
        (E::Proj(s, i, x), E::Proj(t, j, y)) => s == t && st.ex.proj_index_eq(i, j) && alpha_eq(st, x, y, seen),
        (E::MData(_, x), _) => alpha_eq(st, x, b, seen),
        (_, E::MData(_, y)) => alpha_eq(st, a, y, seen),
        (x, y) => st.same_leaf(x, y),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::{Env, Hints, Store};

    #[test]
    fn final_constant_supersedes_recursive_axiom_and_rolls_back() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let name = m.st.names.of("recursive");
        let value = m.st.prop();
        let one = m.st.lv.of_nat(1);
        let ty = m.st.sort(one);
        let prototype = Const { name, lparams: vec![], ty, kind: Kind::Axiom, unsafe_: false };
        m.aux.push(prototype.clone(), Exported::AsIs);
        let before = m.environment_checkpoint();
        m.add_const(Const { kind: Kind::Def { value, hints: Hints::Abbrev, all: crate::env::Block::Alone, partial: false }, ..prototype }, Exported::AsIs);
        assert!(matches!(m.find(name).unwrap().kind, Kind::Def { .. }));
        assert!(matches!(m.env.get(&m.st, name).unwrap().kind, Kind::Def { .. }));
        assert!(m.restore_environment(&before));
        assert!(m.env.get(&m.st, name).is_none());
        assert!(matches!(m.find(name).unwrap().kind, Kind::Axiom));
    }

    #[test]
    fn inductive_block_rejects_duplicate_names_before_kernel_transport() {
        let mut m = Meta::new(Store::empty(), Env::new(Vec::new()), Default::default());
        let name = m.st.names.of("Duplicate");
        let ty = m.st.prop();
        let block = [
            Const { name, lparams: vec![], ty,
                kind: Kind::Induct { nparams: 0, nindices: 0, all: vec![name], ctors: vec![name],
                    is_rec: false, reflexive: false, nnested: 0 }, unsafe_: false },
            Const { name, lparams: vec![], ty,
                kind: Kind::Ctor { induct: name, cidx: 0, nparams: 0, nfields: 0 }, unsafe_: false },
        ];
        let err = m.declare_inductive(&block, NestedRecursors::Elaborator).unwrap_err();
        assert!(err.contains("constant has already been declared 'Duplicate'"));
    }
}
