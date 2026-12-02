//! The build's module artifacts (`crate::artifact`): where they are stored, and the artifact hash of every module the
//! build has in its environment, which the artifacts of its importers name in their manifests, and the kernel section
//! of every module the kernel has installed, which the kernel's sections of its importers name.
use super::layout::Layout;
use crate::artifact::{DirectImport, Hash, Header, Import, Manifest, Origin};
use crate::kernel::worker::{NativeModule, WireName, wire_name};
use std::path::PathBuf;

pub(super) struct Artifacts {
    /// The store the build's artifacts are named by hash in.
    pub(super) dir: PathBuf,
    /// The identity of the dependencies' environment.
    base: Hash,
    names: Vec<String>,
    /// The number of dependencies, which come first in the build's order.
    deps: usize,
    /// Each module's direct imports in source order, repeats included.
    direct: Vec<Vec<(usize, DirectImport)>>,
    /// Each module's place in the canonical order of all modules.
    rank: Vec<usize>,
    /// The artifact of each module of the build in the environment, and whether it is a stand-in.
    present: Vec<Option<(Hash, bool)>>,
    /// The hash of each installed module's kernel section.
    kernel: Vec<Option<Hash>>,
    /// Partial definitions that their declaring module exports as axioms.
    partial_axioms: Vec<(u32, WireName)>,
}

impl Artifacts {
    pub(super) fn new(dir: PathBuf, base: Hash, layout: &Layout, partial_axioms: Vec<(u32, WireName)>) -> Self {
        let direct: Vec<Vec<(usize, DirectImport)>> = layout.imports.iter().map(|is| is.iter().map(|(j, flags)| (*j, DirectImport {
            module: layout.names[*j].clone(),
            public: flags.contains('p'), all: flags.contains('a'), meta: flags.contains('m'),
        })).collect()).collect();
        let all: Vec<usize> = (0..layout.names.len()).collect();
        let order = crate::artifact::canonical_order(&all, &|j| direct[j].iter().map(|&(i, _)| i).collect(), &|j| layout.names[j].clone());
        let mut rank = vec![0; layout.names.len()];
        for (i, k) in order.into_iter().enumerate() { rank[k] = i; }
        let n = layout.names.len();
        Artifacts { dir, base, names: layout.names.clone(), deps: layout.deps, direct, rank, present: vec![None; n], kernel: vec![None; n], partial_axioms }
    }

    /// Module `k` is in the environment, from the artifact `hash` of origin `origin`.
    pub(super) fn set(&mut self, k: usize, hash: Hash, origin: Origin) {
        self.present[k] = Some((hash, origin == Origin::StandIn));
    }

    /// Module `k`'s kernel section, of hash `hash`, is installed in the kernel.
    pub(super) fn set_kernel(&mut self, k: usize, hash: Hash) {
        self.kernel[k] = Some(hash);
    }

    pub(super) fn record_partial_axioms<'a>(&mut self, k: usize, st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return };
        self.partial_axioms.extend(consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            axioms.contains(&crate::record::name_json(&st.names, c.name))
                .then(|| (k as u32, wire_name(&st.names, c.name)))
        }));
    }

    pub(super) fn partial_axioms_json<'a>(st: &crate::env::Store,
        consts: impl IntoIterator<Item = &'a crate::env::Const>, visibility: &serde_json::Value,
    ) -> Vec<serde_json::Value> {
        let Some(axioms) = visibility["axioms"].as_array().filter(|axioms| !axioms.is_empty()) else { return Vec::new() };
        consts.into_iter().filter_map(|c| {
            if !matches!(c.kind, crate::env::Kind::Def { partial: true, .. }) {
                return None;
            }
            let j = crate::record::name_json(&st.names, c.name);
            axioms.contains(&j).then_some(j)
        }).collect()
    }

    pub(super) fn record_partial_axioms_json(&mut self, k: usize, names: &mut crate::name::Names, partial_axioms: &[serde_json::Value]) {
        for j in partial_axioms {
            let n = crate::info::name(names, j);
            self.partial_axioms.push((k as u32, wire_name(names, n)));
        }
    }

    /// The partial definitions the build's modules export as axioms, by module.
    pub(super) fn partial_axioms(&self) -> &[(u32, WireName)] {
        &self.partial_axioms
    }

    pub(super) fn name(&self, k: usize) -> &str {
        &self.names[k]
    }

    /// The artifact hash of module `k`, when it is in the environment.
    pub(super) fn artifact(&self, k: usize) -> Option<Hash> {
        self.present[k].map(|(hash, _)| hash)
    }

    /// The artifact hash of module `k`.
    pub(super) fn hash(&self, k: usize) -> Hash {
        self.present[k].unwrap_or_else(|| panic!("{} has no artifact", self.names[k])).0
    }

    /// Module `k`'s import closure, in canonical order.
    pub(super) fn closure(&self, k: usize) -> Vec<usize> {
        let mut closure = Vec::new();
        let mut seen = vec![false; self.names.len()];
        let mut todo: Vec<usize> = self.direct[k].iter().map(|&(j, _)| j).collect();
        while let Some(j) = todo.pop() {
            if std::mem::replace(&mut seen[j], true) { continue; }
            closure.push(j);
            todo.extend(self.direct[j].iter().map(|&(i, _)| i));
        }
        // Restricting a topological order with lexical tie-breaking to an import closure preserves its order.
        closure.sort_unstable_by_key(|&j| self.rank[j]);
        closure
    }

    /// The header of the artifact of module `k` of origin `origin`.
    pub(super) fn header(&self, k: usize, origin: Origin) -> Header {
        Header { module: self.names[k].clone(), origin, base: self.base, direct: self.direct[k].iter().map(|(_, d)| d.clone()).collect() }
    }

    /// The manifest of module `k`'s artifact: its import closure among the build's modules, in canonical order. Every
    /// module of the closure is in the environment.
    pub(super) fn manifest(&self, k: usize) -> Manifest {
        self.manifest_of(k, |j| self.present[j]).unwrap_or_else(|j| panic!("{} imports {}, which is not in the environment", self.names[k], self.names[j]))
    }

    /// The manifest of module `k`'s artifact when each module `j` of its closure has the artifact `artifact(j)` (its
    /// hash, and whether it is a stand-in's): the first module of the closure without one when there is one.
    pub(super) fn manifest_of(&self, k: usize, artifact: impl Fn(usize) -> Option<(Hash, bool)>) -> Result<Manifest, usize> {
        self.closure(k).into_iter().filter(|&j| j >= self.deps).map(|j| {
            let (hash, stand_in) = artifact(j).ok_or(j)?;
            Ok(Import { module: self.names[j].clone(), hash, stand_in })
        }).collect()
    }

    /// Module `k` as the kernel's sections name it: the kernel section of each direct import, in source order, repeats
    /// included. Every direct import is installed in the kernel.
    pub(super) fn native(&self, k: usize, modules: &crate::modules::Modules) -> NativeModule {
        let imports = self.direct[k].iter().map(|&(j, _)| {
            (j as u32, self.kernel[j].unwrap_or_else(|| panic!("{} imports {}, which the kernel does not have", self.names[k], self.names[j])))
        }).collect();
        let partial_axioms = module_partial_axioms(&self.partial_axioms, modules, k as u32);
        NativeModule { index: k as u32, name: self.names[k].clone(), imports, partial_axioms }
    }

    /// Like [`Self::native`], without computing `partial_axioms` (used for dependency `Section::Kernel` replay,
    /// where `partial_axioms` is only consulted by the active checking view of a workspace module or import root).
    pub(super) fn native_without_partial_axioms(&self, k: usize) -> NativeModule {
        let imports = self.direct[k].iter().map(|&(j, _)| {
            (j as u32, self.kernel[j].unwrap_or_else(|| panic!("{} imports {}, which the kernel does not have", self.names[k], self.names[j])))
        }).collect();
        NativeModule { index: k as u32, name: self.names[k].clone(), imports, partial_axioms: Vec::new() }
    }
}

/// The exported partial axioms `all` the build's module `k` sees as axioms.
pub(crate) fn module_partial_axioms(all: &[(u32, WireName)], modules: &crate::modules::Modules, k: u32) -> Vec<(u32, WireName)> {
    if all.is_empty() { return Vec::new(); }
    let current = modules.index(modules.name(k)).expect("known module");
    seen_as_axioms(all, modules, &modules.visible(current))
}

/// The exported partial axioms `all` a module of view `view` sees as axioms: those of the modules it sees, but not
/// those of a module whose private part it sees, as it sees their definitions.
pub(crate) fn seen_as_axioms(all: &[(u32, WireName)], modules: &crate::modules::Modules, view: &crate::modules::ModuleSet) -> Vec<(u32, WireName)> {
    all.iter().filter(|&&(owner, _)| {
        let m = modules.index(modules.name(owner)).expect("known partial axiom owner");
        view.contains(m) && !view.private(m)
    }).cloned().collect()
}
