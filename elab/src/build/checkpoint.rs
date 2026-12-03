//! Immutable module results shared by the workers of a dependency build: each published module's status row, which
//! names a built module's artifact in the store `artifacts/`.
use super::module_data::ModuleData;
use super::driver::Cx;
use super::layout::Layout;
use crate::artifact::{Artifact, Section};
use crate::modules::Exported;
use crate::parse::state::Module;
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::{fs, path::{Path, PathBuf}, time::Duration};

pub(super) struct Stripe {
    dir: PathBuf,
    index: usize,
    count: usize,
    /// Restored modules and the instructions their ingest, kernel check and metadata took.
    restores: std::cell::Cell<[u64; 4]>,
}

impl Stripe {
    /// Where a lane's process leaves what it learned about the runtime's functions for the zygote
    /// (`lean_rt::learned`): a file per module, under the checkpoints.
    pub(super) fn learned_dir(&self) -> PathBuf { self.dir.join("learned") }

    pub(super) fn from_env() -> Option<Self> {
        let text = std::env::var("LEAP_BUILD_STRIPE").ok()?;
        let (index, count) = text.split_once('/').expect("stripe INDEX/COUNT");
        let index = index.parse().expect("stripe index");
        let count = count.parse().expect("stripe count");
        assert!(index < count, "stripe index must be below count");
        let dir = std::env::var_os("LEAP_BUILD_CHECKPOINTS").expect("shared module checkpoint directory").into();
        Some(Self::lane(dir, index, count))
    }

    /// Lane `index` of `count` sharing the checkpoints in `dir`.
    pub(super) fn lane(dir: PathBuf, index: usize, count: usize) -> Self {
        Self { dir, index, count, restores: Default::default() }
    }

    /// The lane's plan: every selected module in build order (the imports it plans views and the meta layer for), and
    /// the scheduler that hands out the modules it builds or restores, besides those it `held` when it started.
    pub(super) fn plan(&self, layout: &Layout, selected: &[bool], held: &[bool]) -> (Vec<usize>, Lane) {
        let order: Vec<usize> = (layout.deps..layout.names.len()).filter(|&k| selected[k]).collect();
        (order, Lane::new(self, layout, selected, held))
    }

    fn published(&self, k: usize) -> bool { published(&self.dir, k) }

    /// Claim module `k` for this lane: false when another lane has.
    fn claim(&self, k: usize) -> bool { self.claim_for(k, self.index) }

    /// Claim module `k` for lane `lane`: false when another lane has.
    fn claim_for(&self, k: usize, lane: usize) -> bool {
        match fs::OpenOptions::new().write(true).create_new(true).open(self.dir.join(format!("claim-{k}"))) {
            Ok(mut f) => { std::io::Write::write_all(&mut f, lane.to_string().as_bytes()).expect("write module claim"); true }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(err) => panic!("claim module {k}: {err}"),
        }
    }

    fn claimed_by(&self, k: usize) -> Option<usize> {
        fs::read_to_string(self.dir.join(format!("claim-{k}"))).ok()?.trim().parse().ok()
    }

    /// Whether lane `i` ended for good, or retired: it builds nothing more, and holds no claim.
    fn gone(&self, i: usize) -> bool { self.dir.join(format!("gone-{i}")).exists() }

    /// Mark this lane gone, which wakes the others.
    fn mark_gone(&self) {
        fs::write(self.dir.join(format!("gone-{}", self.index)), "").expect("mark a lane gone");
    }

    /// This lane ended for good, as its supervisor saw: publish `failed`, the status row of the module it ended in
    /// (`(k, row)`), release its other claims, which the other lanes then take, and mark it gone, so that no lane waits
    /// for it.
    pub(super) fn abandon(&self, failed: Option<(usize, Value)>) {
        if let Some((k, row)) = failed && !self.published(k) {
            self.publish(k, &row);
        }
        for entry in fs::read_dir(&self.dir).expect("lane checkpoints").flatten() {
            let Some(k) = entry.file_name().to_str().and_then(|n| n.strip_prefix("claim-")?.parse::<usize>().ok()) else { continue };
            if self.claimed_by(k) == Some(self.index) && !self.published(k) {
                fs::remove_file(entry.path()).expect("release a claim");
            }
        }
        self.mark_gone();
    }

    /// The store of the build's artifacts.
    pub(super) fn artifacts(&self) -> PathBuf {
        self.dir.join("artifacts")
    }

    pub(super) fn load(&self, k: usize, wait: bool) -> Option<Value> {
        loop {
            match fs::read(self.dir.join(k.to_string()).join("status.json")) {
                Ok(bytes) => return Some(serde_json::from_slice(&bytes).expect("checkpoint status")),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound && wait => {
                    std::thread::sleep(Duration::from_millis(50));
                }
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
                Err(err) => panic!("read module checkpoint: {err}"),
            }
        }
    }

    /// Import module `k`, `module`, from the artifact its status row `row` names.
    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str, row: &Value, verify: bool) -> bool {
        let hash = crate::artifact::of_hex(row["artifact"].as_str().expect("a built module's artifact")).expect("an artifact hash");
        let Some([ingest, kernel, rest]) = restore_artifact(cx, k, module, &hash, verify) else { return false };
        let [n, i, kn, r] = self.restores.get();
        self.restores.set([n + 1, i + ingest, kn + kernel, r + rest]);
        true
    }
}

/// Import module `k`, `module`, from its artifact `hash` in the build's store, which must be the artifact this build
/// would make of it (its header and manifest the build's): the instructions it took (reading, the kernel section, the
/// rest), or none when it is another's. When `verify` is true (artifacts arriving from outside this build's own lanes),
/// every section's BLAKE3 hash is checked before installing.
pub(super) fn restore_artifact(cx: &mut Cx, k: usize, module: &str, hash: &crate::artifact::Hash, verify: bool) -> Option<[u64; 3]> {
    let store = cx.artifacts.dir.clone();
    restore_artifact_from(cx, &store, k, module, hash, verify, true)
}

/// Like [`restore_artifact`], reading the artifact from `store` and optionally skipping section verification or
/// `lean_meta::install_module_entries` when `module` is already mapped as a dependency image in `lean-rt`.
pub(super) fn restore_artifact_from(
    cx: &mut Cx,
    store: &Path,
    k: usize,
    module: &str,
    hash: &crate::artifact::Hash,
    verify: bool,
    load_entries: bool,
) -> Option<[u64; 3]> {
    // An artifact the build did not make comes from another process's store, often another machine's.
    let artifact = Artifact::open(store, hash).unwrap_or_else(|e| panic!("{module}: {e}"));
    if verify {
        artifact.verify().unwrap_or_else(|e| panic!("{module}: {e}"));
    }
    if artifact.header != cx.artifacts.header(k, artifact.header.origin)
        || artifact.manifest().unwrap_or_else(|e| panic!("{module}: {e}")) != cx.artifacts.manifest(k) { return None; }
    let section = |s| artifact.section(s).unwrap_or_else(|e| panic!("{module}: {e}"));
    let output: ModuleData = crate::json::from_slice_deep(section(Section::Module)).expect("module data");
    if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
        return None;
    }
    let t0 = crate::instr::count_with_workers();
    super::driver::enter_module(cx, module);
    if load_entries {
        crate::elab::lean_meta::install_module_entries(&mut cx.e, module, &artifact, output.entries_immutable, output.ir_immutable, output.ir_exts, output.ir_decls).expect("read module entries");
    }
    let meta = &mut cx.e.m;
    let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
    let (const_off, const_len, _) = artifact.place(Section::Constants).unwrap_or_else(|e| panic!("{module}: {e}"));
    let sec = super::const_section::ConstSection::parse(section(Section::Constants))
        .unwrap_or_else(|e| panic!("{module}: parse constants: {e}"));
    let mut name_memo = super::const_section::DecodeMemo::default();
    let mut const_entries = Vec::with_capacity(sec.const_count());
    let mut wf_names = Vec::with_capacity(sec.wf_count());
    let mut structural_names = Vec::with_capacity(sec.structural_count());
    {
        let empty = FxHashMap::default();
        let mut sink = super::const_section::MutStoreSink { st: &mut meta.st, persist: true, renamed: &empty };
        for i in 0..sec.const_count() {
            let (name_id, lparams) = sec.const_name_and_lparams(i);
            let name = sec.decode_name(name_id, &mut sink, &mut name_memo);
            const_entries.push((i as u32, name, lparams));
        }
        for i in 0..sec.wf_count() {
            let name = sec.decode_name(sec.wf_name_id(i), &mut sink, &mut name_memo);
            wf_names.push((i as u32, name));
        }
        for i in 0..sec.structural_count() {
            let name = sec.decode_name(sec.structural_name_id(i), &mut sink, &mut name_memo);
            structural_names.push((i as u32, name));
        }
    }
    let mapped = crate::env::MappedModule::deferred(artifact.path.clone(), const_off, const_len);
    let mapped_mod = meta.env.add_mapped_module(mapped);
    for (wf_idx, name) in wf_names {
        meta.env.push_lazy_wf(name, mapped_mod, wf_idx, index);
    }
    for (struct_idx, name) in structural_names {
        meta.env.push_lazy_structural(name, mapped_mod, struct_idx, index);
    }
    let mut forms = FxHashMap::default();
    for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
        for n in output.visibility[key].as_array().into_iter().flatten() {
            forms.insert(crate::info::name(&mut meta.st.names, n), form);
        }
    }
    cx.artifacts.record_partial_axioms_json(k, &mut meta.st.names, &output.partial_axioms);
    for (const_idx, name, lparams) in const_entries {
        let form = forms.get(&name).copied().unwrap_or(Exported::AsIs);
        if meta.loaded_copy(name).is_some() {
            let c = meta.env.decode_mapped_const(mapped_mod, const_idx, &meta.st);
            if meta.adopt_const(&c, form) {
                continue;
            }
            meta.add_const(c, form);
        } else {
            meta.add_lazy_const(name, (mapped_mod, const_idx), lparams, form);
        }
    }
    let t1 = crate::instr::count_with_workers();
    // The kernel installs the module from its section, as the lane that built it committed it.
    let (offset, len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
    let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash };
    let modules = meta.modules.as_ref().expect("the build's modules");
    let native = cx.artifacts.native(k, modules);
    meta.kernel.as_mut().expect("checkpoint imports use the kernel").import_section(native.clone(), at.clone())
        .unwrap_or_else(|e| panic!("{module}: installing its kernel section: {e}"));
    meta.root_kernels.sources.imported.push((crate::kernel::worker::NativeModule { partial_axioms: Vec::new(), ..native }, at));
    meta.root_kernels.sources.partial_axioms = cx.artifacts.partial_axioms().to_vec();
    cx.artifacts.set_kernel(k, kernel_hash);
    let meta = &mut cx.e.m;
    meta.kernel_pending.clear();
    let t2 = crate::instr::count_with_workers();
    cx.e.restore_recursion(&output.recursion);
    let meta = &mut cx.e.m;
    for record in crate::record_bin::decode(&mut meta.st.names, section(Section::Records)).expect("checkpoint records") {
        meta.add_held_entry(&record);
    }
    crate::elab::lean_meta::drop_records(module);
    meta.entries_changed();
    let entries = output.parser.as_array().expect("parser entries").iter()
        .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
    cx.export.add(module.into(), Module { imports: output.imports, entries });
    cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
        (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
    }).collect());
    cx.artifacts.set(k, *hash, artifact.header.origin);
    Some([t1 - t0, t2 - t1, crate::instr::count_with_workers() - t2])
}

impl Stripe {
    /// Install published module `k` from its checkpoint `row` into `held`, restoring it from its artifact when it is built
    /// or stood in and `held` has every module of the build it imports.
    pub(super) fn install(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held) -> Install {
        self.install_checked(cx, layout, k, row, held, true)
    }

    pub(super) fn install_checked(&self, cx: &mut Cx, layout: &Layout, k: usize, row: &Value, held: &mut Held, verify: bool) -> Install {
        let m = &layout.names[k];
        assert_eq!(row["module"], m.as_str(), "checkpoint at build index {k}");
        let imports = || layout.imports[k].iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps);
        if row.get("artifact").is_none() || !imports().all(|j| held.present[j]) { return Install::Left; }
        if !self.restore(cx, k, m, row, verify) { return Install::Stale; }
        held.present[k] = true;
        held.on_stand_ins[k] = layout.imports[k].iter().any(|&(j, _)| held.on_stand_ins[j]) || row["onStandIns"] == true || row["standIn"] == true
            || row["olean"] == true;
        held.stand_in[k] = row["standIn"] == true || row["olean"] == true;
        if let Some(reference) = &mut cx.reference { reference.drop_module(m, layout.stock[k]); }
        cx.e.reset();
        Install::Installed
    }

    /// Withdraw module `k`'s checkpoint, which is not this build's, and release its claim, so that any lane builds and
    /// publishes it again: the lane that claimed it takes back its claims only when forked again, and other lanes would
    /// wait for it meanwhile.
    fn unpublish(&self, k: usize) {
        fs::remove_dir_all(self.dir.join(k.to_string())).expect("withdraw a stale checkpoint");
        match fs::remove_file(self.dir.join(format!("claim-{k}"))) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("release module {k}'s claim: {e}"),
            _ => {}
        }
    }

    pub(super) fn report_restores(&self) {
        let [n, ingest, kernel, rest] = self.restores.get();
        let [ingest, kernel, rest] = [ingest, kernel, rest].map(|x| x as f64 / 1e9);
        eprintln!("restored {n} modules: ingest {ingest:.3} G, kernel {kernel:.3} G, metadata {rest:.3} G instructions");
    }

    /// Publish module `k`'s status row, which names its artifact when it is built.
    pub(super) fn publish(&self, k: usize, row: &Value) { publish(&self.dir, k, row) }

    pub(super) fn index(&self) -> usize { self.index }
}

/// What [`Stripe::install`] made of a published module.
#[derive(PartialEq)]
pub(super) enum Install {
    Installed,
    /// Not installed: it has no artifact (it failed), or an import of the build is not held; its importers build it again.
    Left,
    /// Its artifact is not the one this build makes of it (its header or manifest is another build's): its checkpoint is
    /// a stale one, left by a build of other inputs.
    Stale,
}

/// The modules of a build a process holds, by build index: whether each is in its environment (ours or its stand-in), and
/// whether its import closure holds a stand-in.
pub(super) struct Held {
    pub(super) present: Vec<bool>,
    pub(super) on_stand_ins: Vec<bool>,
    /// Whether the module is itself a stand-in: of a stock reference's export or converted from stock's `.olean`.
    pub(super) stand_in: Vec<bool>,
}

impl Held {
    pub(super) fn new(n: usize) -> Self { Held { present: vec![false; n], on_stand_ins: vec![false; n], stand_in: vec![false; n] } }
}

/// The lanes' parent, between the processes it forks for the lanes' modules: it installs each published module that a
/// module still unpublished imports, once, so that the processes forked after inherit it, and claims for each process
/// it forks the ready module of highest priority among those whose imports it installed.
/// What the zygote takes modules from the user's cache with: the cache, the key and artifacts of the set the build is
/// over, the plan's Lake settings by module, and whether it takes only leap's own builds (`--no-olean`:
/// [`super::user_cache::leap_built`]).
pub(super) struct CacheInputs<'a> {
    pub(super) cache: &'a super::user_cache::UserCache,
    pub(super) base: crate::artifact::Hash,
    pub(super) set_hashes: &'a [crate::artifact::Hash],
    pub(super) settings: &'a std::collections::HashMap<String, Box<serde_json::value::RawValue>>,
    pub(super) leap_only: bool,
}

pub(super) struct Zygote<'a> {
    cx: &'a mut Cx,
    layout: &'a Layout,
    stripe: Stripe,
    lane: Lane,
    held: &'a mut Held,
    /// The published modules it installed or found it cannot install, which a lane then builds again. A published
    /// module whose imports are all held but whose artifact is another build's is withdrawn instead (unpublished, not
    /// settled), so that one lane builds it again for all; one with an import still unsettled waits for it.
    settled: Vec<bool>,
    /// Its restores, units of the build's trace (`zygote.jsonl` of the lanes' root).
    trace: fs::File,
    /// The kernel workers it forked.
    kernels: usize,
    /// The lanes' root, where its kernel images are written ([`Zygote::restage_kernel`]), and how many it wrote.
    root: std::path::PathBuf,
    restages: usize,
    /// Restaged flat simp files written by [`Zygote::restage_simp`] and the last file written (unlinked on next restage).
    simp_restages: usize,
    last_simp_file: Option<std::path::PathBuf>,
    /// Restaged flat instance-trie files written by [`Zygote::restage_inst`] and the last file written.
    inst_restages: usize,
    last_inst_file: Option<std::path::PathBuf>,
    installed_count: usize,
    /// The modules whose processes' learned functions it took.
    learned: rustc_hash::FxHashSet<String>,
    /// The modules whose processes' parser reports it read.
    parser_reports: rustc_hash::FxHashSet<String>,
    /// The modules whose processes' deferred kernel replay reports it read.
    kernel_reports: rustc_hash::FxHashSet<String>,
    /// Dependency module indices materialized by lanes during this build (persisted to `kernel-warm.mods`).
    warmed_deps: rustc_hash::FxHashSet<u32>,
    /// Whether the zygote's kernel has been warmed (either from a cached warm image or after the first lane's replays).
    kernel_warmed: bool,
    /// The user's cache, which a plan's build takes modules from ([`Zygote::publish_cached`]), the modules it looked up
    /// there and the cache lacks, and the published modules' artifacts it read from their checkpoints.
    cache: Option<CacheInputs<'a>>,
    uncached: Vec<bool>,
    published: Vec<Option<Option<crate::artifact::Hash>>>,
    /// Live progress stream (`progress.jsonl` in the build's output directory), written as modules publish.
    progress: fs::File,
    reported: Vec<bool>,
    /// Modules whose checkpoint came from outside this run's lanes (pre-existing checkpoint or user cache) and must be verified.
    needs_verify: Vec<bool>,
}

impl<'a> Zygote<'a> {
    pub(super) fn new(cx: &'a mut Cx, layout: &'a Layout, selected: &[bool], lanes: &super::recovery::Lanes,
                      held: &'a mut Held, cache: Option<CacheInputs<'a>>) -> Self {
        let stripe = Stripe::lane(lanes.checkpoints.clone(), 0, lanes.count);
        withdraw_stale(&stripe, cx, layout, selected);
        let (_, lane) = stripe.plan(layout, selected, &held.present);
        let trace = fs::File::create(lanes.root.join("zygote.jsonl")).expect("the zygote's trace");
        let progress = fs::File::options().create(true).write(true).append(true)
            .open(cx.out.join("progress.jsonl")).expect("the build's progress stream");
        let n = layout.names.len();
        let needs_verify = (0..n).map(|k| lane.is_published(k)).collect();
        let kernel_warmed = cx.kernel_warmed;
        let mut zygote = Zygote { cx, layout, stripe, lane, held, settled: vec![false; n], trace, kernels: 0, root: lanes.root.clone(), restages: 0,
            simp_restages: 0, last_simp_file: None, inst_restages: 0, last_inst_file: None, installed_count: 0,
            learned: Default::default(), cache,
            uncached: vec![false; n], published: vec![None; n], parser_reports: Default::default(),
            kernel_reports: Default::default(), warmed_deps: Default::default(), kernel_warmed,
            progress, reported: vec![false; n], needs_verify };
        zygote.restage_inst();
        zygote
    }

    /// Close this zygote's file descriptors in a forked lane and leak its inherited heap collections so dropping
    /// them does not touch or CoW-dirty inherited zygote pages.
    pub(super) fn forget_in_lane(self) {
        let Zygote {
            cx: _, layout: _, stripe, lane, held: _, settled, trace, kernels: _, root, restages: _,
            simp_restages: _, last_simp_file, inst_restages: _, last_inst_file, installed_count: _, learned, parser_reports,
            kernel_reports, warmed_deps, kernel_warmed: _, cache: _,
            uncached, published, progress, reported, needs_verify,
        } = self;
        drop(trace);
        drop(progress);
        let Lane { selected, priority, owned, local, queue, deps: _, imports, published: lp, claimed, watch, gone, released: _, held: _, starved: _ } = lane;
        drop(watch);
        std::mem::forget((
            stripe, selected, priority, owned, local, queue, imports, lp, claimed, gone,
            settled, root, last_simp_file, last_inst_file, learned, parser_reports, kernel_reports, warmed_deps,
            uncached, published, reported, needs_verify,
        ));
    }

    /// How many selected modules remain unpublished (still needing elaboration or conversion).
    pub(super) fn remaining_unpublished(&self) -> usize {
        (self.layout.deps..self.layout.names.len())
            .filter(|&k| self.lane.selected[k] && !self.lane.is_published(k))
            .count()
    }

    /// Build shared image entry tables before forking multiple lanes.
    pub(super) fn build_image_caches(&mut self) {
        crate::elab::lean_meta::build_image_caches(&mut self.cx.e);
        crate::elab::lean_meta::assert_initializers_pending(&mut self.cx.e);
    }

    /// Append any newly published module status rows to `out/progress.jsonl` so `leap build` streams progress live.
    pub(super) fn emit_progress(&mut self) {
        let mut wrote = false;
        for k in self.layout.deps..self.layout.names.len() {
            if !self.lane.selected[k] || self.reported[k] || !self.lane.is_published(k) { continue; }
            let Some(row) = self.stripe.load(k, false) else { continue };
            self.reported[k] = true;
            std::io::Write::write_all(&mut self.progress, format!("{row}\n").as_bytes()).expect("write progress");
            wrote = true;
        }
        if wrote {
            let _ = std::io::Write::flush(&mut self.progress);
        }
    }

    /// The artifact of published module `j`, from its checkpoint: none for one without (a module that failed).
    fn published_artifact(&mut self, j: usize) -> Option<crate::artifact::Hash> {
        if let Some(hash) = self.published[j] { return hash; }
        let row = self.stripe.load(j, false).expect("a published module's checkpoint");
        let hash = row["artifact"].as_str().map(|hex| crate::artifact::of_hex(hex).expect("an artifact hash"));
        self.published[j] = Some(hash);
        hash
    }

    /// Publish the modules the user's cache has among those ready (unpublished, unclaimed, their imports published), as
    /// a lane that took one from the cache would: its artifact in the store, its messages and its row, keyed by its
    /// imports' published artifacts, none of them installed. Only the modules to build then fork a lane; those the
    /// cache lacks it marks, so that [`Zygote::install`] installs their imports. Whether it published or marked any.
    pub(super) fn publish_cached(&mut self) -> bool {
        if self.cache.is_none() { return false; }
        let mut changed = false;
        // In waves: the modules ready now, their cache entries looked up at once (each a source and the files its
        // elaboration read, hashed), then published, which readies their importers.
        loop {
            let mut ready = Vec::new();
            for k in self.layout.deps..self.layout.names.len() {
                if !self.lane.selected[k] || self.uncached[k] || self.lane.is_published(k) || self.lane.is_claimed(k) {
                    continue;
                }
                let imports = self.lane.imports[k].clone();
                if imports.iter().all(|&j| self.lane.is_published(j)) { ready.push(k); }
            }
            if ready.is_empty() { return changed; }
            changed = true;
            let imports: Vec<Vec<(usize, Option<crate::artifact::Hash>)>> = ready.iter()
                .map(|&k| self.lane.imports[k].clone().into_iter().map(|j| (j, self.published_artifact(j))).collect()).collect();
            let (c, layout) = (self.cache.as_ref().expect("the user's cache"), self.layout);
            let entries = super::par::map(&ready.iter().zip(&imports).collect::<Vec<_>>(), |&(&k, imports)| {
                let settings = c.settings.get(&layout.names[k]).map_or("", |raw| raw.get());
                let artifact = |j| imports.iter().find(|&&(i, _)| i == j).and_then(|&(_, hash)| hash);
                super::driver::cache_key(layout, &c.base, c.set_hashes, k, settings, artifact).and_then(|key| c.cache.lookup(&key, &layout.files[k]))
                    .filter(|entry| !c.leap_only || super::user_cache::leap_built(c.cache, entry))
            });
            for (k, entry) in ready.into_iter().zip(entries) {
                let Some(entry) = entry else {
                    self.uncached[k] = true;
                    continue;
                };
                let m = &self.layout.names[k];
                let c = self.cache.as_ref().expect("the user's cache");
                c.cache.fetch(&entry.artifact, &self.stripe.artifacts());
                if !entry.messages.is_empty() {
                    let file = self.cx.out.join(format!("{m}.messages"));
                    fs::write(&file, &entry.messages).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                }
                // A plan's build stands nothing in but the conversions of stock's `.olean` files the cache kept.
                self.needs_verify[k] = true;
                let mut row = serde_json::json!({"module": m, "status": "built", "artifact": crate::artifact::hex(&entry.artifact),
                    "cached": true, "onStandIns": false});
                if super::user_cache::stand_in(c.cache, &entry) { row["olean"] = serde_json::json!(true); }
                self.lane.publish(&self.stripe, k, &row);
            }
        }
    }

    /// Whether the zygote's kernel has warmed its shared dependency working set.
    pub(super) fn kernel_warmed(&self) -> bool {
        self.kernel_warmed
    }

    pub(super) fn cx_mut(&mut self) -> &mut Cx {
        self.cx
    }

    pub(super) fn sync_kernel_warmed(&mut self) {
        self.kernel_warmed = self.cx.kernel_warmed;
    }

    /// Before forking multiple lanes, warm any dependency modules recorded by previous builds of this dependency set
    /// that are not yet materialized in the mapped warm image, then persist and map the updated warm image.
    pub(super) fn warm_cached_kernel_mods(&mut self) {
        let Some(mods_path) = self.cx.kernel_warm_mods.clone() else { return };
        let Ok(bytes) = fs::read(&mods_path) else { return };
        if bytes.is_empty() || bytes.len() % 4 != 0 {
            return;
        }
        let mut mods = Vec::with_capacity(bytes.len() / 4);
        for chunk in bytes.chunks_exact(4) {
            let idx = u32::from_le_bytes(chunk.try_into().unwrap());
            self.warmed_deps.insert(idx);
            mods.push(idx);
        }
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return };
        let replayed = match kernel.warm_deferred(&mods) {
            Ok(b) => b,
            Err(e) => {
                eprintln!("[kernel-warm] skipped cached warm modules: {e}");
                return;
            }
        };
        if replayed > 0 {
            self.restage_kernel_force(true, false);
            self.kernel_warmed = true;
        }
    }

    /// Persist the union of dependency module indices materialized during this build so subsequent multi-module
    /// builds start warmed without wave-1 replays.
    pub(super) fn save_warm_kernel_mods(&mut self) {
        self.absorb_kernel_replays();
        if self.warmed_deps.is_empty() {
            return;
        }
        let Some(mods_path) = self.cx.kernel_warm_mods.as_ref() else { return };
        if let Ok(existing) = fs::read(mods_path) && existing.len() % 4 == 0 {
            for chunk in existing.chunks_exact(4) {
                self.warmed_deps.insert(u32::from_le_bytes(chunk.try_into().unwrap()));
            }
        }
        let mut sorted: Vec<u32> = self.warmed_deps.iter().copied().collect();
        sorted.sort_unstable();
        let mut buf = Vec::with_capacity(sorted.len() * 4);
        for m in sorted {
            buf.extend_from_slice(&m.to_le_bytes());
        }
        if let Some(parent) = mods_path.parent() {
            let _ = fs::create_dir_all(parent);
        }
        let tmp = mods_path.with_extension(format!("mods.{}.tmp", std::process::id()));
        if fs::write(&tmp, &buf).is_ok() {
            let _ = fs::rename(&tmp, mods_path);
        } else {
            let _ = fs::remove_file(&tmp);
        }
    }

    /// Install the modules published since, in build order, that a module still unpublished imports, directly or not.
    pub(super) fn install(&mut self) {
        let remaining = self.remaining_unpublished();
        if remaining == 0 {
            return;
        }
        // Absorb deferred dependency replays from finished lanes before installing workspace modules so the
        // wave-1 warm image captures dependency modules alone and moves them to read-only file-backed pages
        // before the parallel lanes fork.
        let mut absorbed_kernel = false;
        if remaining > 1 || !self.kernel_warmed {
            absorbed_kernel = self.absorb_kernel_replays();
            if absorbed_kernel && !self.kernel_warmed {
                self.restage_kernel_force(true, true);
                self.kernel_warmed = true;
            }
        }
        let n = self.layout.names.len();
        let mut needed = vec![false; n];
        // A module to build needs its imports, and so does each import it needs: with the user's cache, a module is one
        // to build once the cache lacks it (`publish_cached`), and one not keyed yet waits.
        for d in (self.layout.deps..n).rev() {
            let to_build = !self.lane.is_published(d) && (self.cache.is_none() || self.uncached[d]);
            if self.lane.selected[d] && (needed[d] || to_build) {
                for &j in &self.lane.imports[d] { needed[j] = true; }
            }
        }
        let installed_before = self.installed_count;
        let mut installed = false;
        for k in self.layout.deps..n {
            if !needed[k] || self.settled[k] || !self.lane.is_published(k) { continue; }
            // An import still to be built decides whether this module's checkpoint is this build's once it is.
            if self.lane.imports[k].iter().any(|&j| !self.settled[j]) { continue; }
            let row = self.stripe.load(k, false).expect("a published module's checkpoint");
            let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
            let install = self.stripe.install_checked(self.cx, self.layout, k, &row, self.held, self.needs_verify[k]);
            if install == Install::Stale {
                self.stripe.unpublish(k);
                self.lane.withdraw(k);
                continue;
            }
            if install == Install::Installed {
                let m = &self.layout.names[k];
                let unit = serde_json::json!({"unit": format!("{m}/restore"), "module": m, "stage": "restore",
                    "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                    "after": [format!("{m}/write")], "resource": "zygote"});
                std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                installed = true;
                self.installed_count += 1;
            }
            self.settled[k] = true;
        }
        // The restored terms stay in the file the lanes map; their pages are the page cache's.
        let mut restaged_heap = false;
        if installed {
            self.cx.e.m.st.ex.release_file_pages();
            if remaining > 1 {
                crate::elab::lean_meta::note_file_mappings();
                self.restage_kernel();
                restaged_heap |= self.restage_simp();
                restaged_heap |= self.restage_inst();
            }
        }
        if remaining > 1 {
            self.absorb_learned();
            self.absorb_parser_reports();
            absorbed_kernel |= self.absorb_kernel_replays();
        }
        if absorbed_kernel && remaining > 1 {
            self.restage_kernel();
        }
        self.cx.e.m.info.prepare_for_fork(&self.cx.e.m.st.names);
        if installed && !restaged_heap && self.installed_count / 200 > installed_before / 200 {
            unsafe extern "C" { fn mi_collect(force: bool); }
            unsafe { mi_collect(true); }
        }
        if installed && std::env::var_os("LEAP_ZYGOTE_MEM_STATS").is_some()
            && self.installed_count / 100 > installed_before / 100
        {
            let anon_kib = fs::read_to_string("/proc/self/status").ok()
                .and_then(|s| s.lines().find_map(|l| l.strip_prefix("RssAnon:")?.split_whitespace().next()?.parse::<u64>().ok()))
                .unwrap_or(0);
            let closures = self.cx.e.m.modules.as_ref().map_or(0, |m| m.closures_len());
            let renamed: usize = self.cx.renamed.values().map(Vec::len).sum();
            let export_entries: usize = self.cx.export.modules.values().map(|m| m.entries.len()).sum();
            eprintln!(
                "[zygote-mem] installed={} RssAnon={} MiB | {} | env_consts={} mapped_mods={} names={} closures={} renamed={} export_mods={}({}) learned={} parsers={}",
                self.installed_count, anon_kib / 1024, self.cx.e.m.info.mem_stats(),
                self.cx.e.m.env.len(), self.cx.e.m.env.mapped_count(), self.cx.e.m.st.names.len(),
                closures, renamed, self.cx.export.modules.len(), export_entries,
                self.learned.len(), self.parser_reports.len(),
            );
        }
    }

    /// Once the in-memory `simp_data` accumulated in the zygote passes [`simp_restage_threshold`], flush it merged
    /// with the mapped `simp_sets` into a flat file in `root`, mmap it, and drop the in-memory tries/maps so the
    /// zygote's anon heap stays compact and lanes share the simp tables via file-backed page cache.
    fn restage_simp(&mut self) -> bool {
        let added = self.cx.e.m.info.added_simp_thms();
        if added < simp_restage_threshold() { return false; }
        self.simp_restages += 1;
        let path = self.root.join(format!("simp-{}.bin", self.simp_restages));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.restage_simp(&path) {
            Ok(flushed) => {
                unsafe extern "C" { fn mi_collect(force: bool); }
                unsafe { mi_collect(true); }
                if let Some(old) = self.last_simp_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                let unit = serde_json::json!({"unit": format!("simp-restage-{}", self.simp_restages), "module": null, "stage": "restore",
                    "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                    "after": [], "resource": "zygote"});
                std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                eprintln!("simp restage {}: flushed {} added simp theorems to flat file", self.simp_restages, flushed);
                true
            }
            Err(e) => { eprintln!("simp restage {} skipped: {e}", self.simp_restages); false }
        }
    }

    /// Once the in-memory `inst_trie` overlay in the zygote passes [`inst_restage_threshold`], flush it merged with
    /// its mapped base into a flat file in `root`, mmap it, and drop the in-memory nodes so the zygote's anon heap
    /// stays compact and lanes share the instance trie via read-only file-backed page cache.
    fn restage_inst(&mut self) -> bool {
        let added = self.cx.e.m.info.added_inst_trie_nodes();
        if added < inst_restage_threshold() { return false; }
        self.inst_restages += 1;
        let path = self.root.join(format!("inst-{}.bin", self.inst_restages));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match self.cx.e.m.info.restage_inst(&path) {
            Ok(flushed) => {
                // Drop any clones of the pre-restage overlay held by `Meta` / `LocalInsts` before reclaiming.
                self.cx.e.m.initialize_instance_view();
                self.cx.e.reset();
                unsafe extern "C" { fn mi_collect(force: bool); }
                unsafe { mi_collect(true); }
                if let Some(old) = self.last_inst_file.replace(path) {
                    let _ = fs::remove_file(old);
                }
                let unit = serde_json::json!({"unit": format!("inst-restage-{}", self.inst_restages), "module": null, "stage": "restore",
                    "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                    "after": [], "resource": "zygote"});
                std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                eprintln!("inst restage {}: flushed {} overlay instance-trie nodes to flat file", self.inst_restages, flushed);
                true
            }
            Err(e) => { eprintln!("inst restage {} skipped: {e}", self.inst_restages); false }
        }
    }

    /// Once the kernel sections its kernel worker replayed since its image pass [`restage_threshold`], replace the
    /// worker by one that maps an image of all it installed ([`crate::kernel::worker::BuildKernel::restage`]): the
    /// lanes forked after take their kernel workers from it. A restage that fails leaves the worker as it was.
    fn restage_kernel(&mut self) {
        let Some(kernel) = self.cx.e.m.kernel.as_ref() else { return };
        if kernel.replayed_since_image() < restage_threshold() { return; }
        self.restage_kernel_force(false, true);
    }

    fn restage_kernel_force(&mut self, persist_warm: bool, record_trace: bool) {
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return };
        let replayed = kernel.replayed_since_image();
        if replayed == 0 { return; }
        let persist_path = (persist_warm && kernel.installed_len() == self.layout.deps)
            .then(|| self.cx.kernel_warm_image.clone())
            .flatten();
        self.restages += 1;
        let image = self.root.join(format!("kernel-{}.image", self.restages));
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match kernel.restage_and_save(&image, persist_path.as_deref()) {
            Ok(()) => {
                if record_trace {
                    let unit = serde_json::json!({"unit": format!("kernel-restage-{}", self.restages), "module": null, "stage": "restore",
                        "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                        "after": [], "resource": "zygote"});
                    std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                }
                eprintln!("kernel restage {}: {} MiB of sections replayed since the last image", self.restages, replayed >> 20);
            }
            Err(e) => eprintln!("kernel restage {} skipped: {e}", self.restages),
        }
    }

    /// Materialize deferred dependency modules reported by finished lanes ([`save_kernel_replays`]) once in the
    /// zygote so subsequent forked lanes share them without duplicating replays or private heap.
    fn absorb_kernel_replays(&mut self) -> bool {
        let dir = self.stripe.learned_dir();
        let Ok(files) = fs::read_dir(&dir) else { return false };
        let mut modules = Vec::new();
        let mut to_warm = Vec::new();
        for file in files {
            let path = file.expect("a kernel replay report").path();
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "kreplay")) else { continue };
            if !self.kernel_reports.insert(m.to_string()) { continue; }
            let Ok(bytes) = fs::read(&path) else { continue };
            if bytes.len() % 4 != 0 { continue; }
            modules.push(m.to_string());
            for chunk in bytes.chunks_exact(4) {
                let idx = u32::from_le_bytes(chunk.try_into().unwrap());
                if self.warmed_deps.insert(idx) {
                    to_warm.push(idx);
                }
            }
        }
        if to_warm.is_empty() {
            return false;
        }
        let Some(kernel) = self.cx.e.m.kernel.as_mut() else { return false };
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        match kernel.warm_deferred(&to_warm) {
            Ok(replayed) if replayed > 0 => {
                let unit = serde_json::json!({"unit": format!("kernel-absorb-{}", self.kernel_reports.len()), "module": null, "stage": "restore",
                    "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
                    "after": modules.iter().map(|m| format!("{m}/write")).collect::<Vec<_>>(), "resource": "zygote"});
                std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
                eprintln!("[learned] kernel absorbed {} deferred deps ({:.1} MiB) from {} modules",
                    to_warm.len(), replayed as f64 / (1024.0 * 1024.0), modules.len());
                true
            }
            Ok(_) => false,
            Err(e) => {
                eprintln!("[learned] kernel absorb skipped: {e}");
                false
            }
        }
    }

    /// Read the parser declarations the processes that finished since read ([`save_parser_report`]), so that the
    /// processes forked next inherit them instead of each reading them again.
    fn absorb_parser_reports(&mut self) {
        let dir = self.stripe.learned_dir();
        let Ok(files) = fs::read_dir(&dir) else { return };
        let mut read = 0;
        for file in files {
            let path = file.expect("a parser report").path();
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "parsers")) else { continue };
            if !self.parser_reports.insert(m.to_string()) { continue; }
            let report = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let boot = self.cx.parser_boot.as_ref().map(|(ex, env)| (ex, env));
            let mut src = crate::parse::parsers::Src::new(&mut self.cx.e, boot);
            read += self.cx.ps.read_reported(&mut src, &self.cx.export, m, &report);
        }
        if read > 0 { eprintln!("[learned] {read} parser declarations read"); }
    }

    /// Take what the processes that finished since learned about the runtime's functions, so that the processes forked
    /// next inherit their declarations and prepared code instead of each resolving and preparing them again.
    fn absorb_learned(&mut self) {
        let dir = self.stripe.learned_dir();
        let Ok(files) = fs::read_dir(&dir) else { return };
        let mut modules = Vec::new();
        let mut learned = Vec::new();
        for file in files {
            let path = file.expect("a learned file").path();
            let Some(m) = path.file_stem().and_then(|s| s.to_str()).filter(|_| path.extension().is_some_and(|x| x == "bin")) else { continue };
            if self.learned.contains(m) { continue; }
            let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let rows: Vec<lean_rt::learned::Learned> = bincode::deserialize(&bytes).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            learned.extend(rows);
            self.learned.insert(m.to_string());
            modules.push(m.to_string());
        }
        if modules.is_empty() { return; }
        let start = (crate::instr::count_with_workers(), crate::instr::cycles_with_workers());
        let (added, prepared) = crate::elab::lean_meta::absorb_learned(&mut self.cx.e, &learned);
        let unit = serde_json::json!({"unit": format!("learned-{}", self.learned.len()), "module": null, "stage": "restore",
            "instructions": crate::instr::count_with_workers() - start.0, "cycles": crate::instr::cycles_with_workers() - start.1,
            "after": modules.iter().map(|m| format!("{m}/write")).collect::<Vec<_>>(), "resource": "zygote"});
        std::io::Write::write_all(&mut self.trace, format!("{unit}\n").as_bytes()).expect("write the zygote's trace");
        eprintln!("[learned] {} modules' processes: {added} declarations, {prepared} functions prepared", modules.len());
    }

    /// Claim for lane `lane` the ready module of highest priority whose imports are settled: false when there is none.
    pub(super) fn claim(&mut self, lane: usize) -> bool {
        loop {
            let settled = &self.settled;
            let Some(k) = self.lane.best(&self.stripe, |j| settled[j]).0 else { return false };
            // Claimed either way: by `lane`, or by another lane first.
            self.lane.claimed[k] = true;
            if self.stripe.claim_for(k, lane) { return true; }
        }
    }

    /// Fork the zygote's kernel worker, which holds the dependencies and the modules it installed, for lane `lane`'s
    /// next process: the abstract socket the forked worker listens on and its pid; none when the build has no kernel.
    pub(super) fn fork_kernel(&mut self, lane: usize) -> Option<(String, u32)> {
        let kernel = self.cx.e.m.kernel.as_mut()?;
        self.kernels += 1;
        let name = format!("leap-kernel-{}-{lane}-{}", std::process::id(), self.kernels);
        let pid = kernel.fork(&name).unwrap_or_else(|e| panic!("fork a kernel worker for lane {lane}: {e}"));
        Some((name, pid))
    }

    /// Whether every module of the build is published.
    pub(super) fn done(&mut self) -> bool {
        (self.layout.deps..self.layout.names.len()).all(|k| !self.lane.selected[k] || self.lane.is_published(k))
    }

    /// The checkpoint directory's watch, readable when a lane claims or publishes a module; [`Zygote::drain`] discards its events.
    pub(super) fn watch(&self) -> std::os::fd::RawFd { std::os::fd::AsRawFd::as_raw_fd(&self.lane.watch.0) }

    pub(super) fn drain(&mut self) { self.lane.drain(&self.stripe) }
}

/// Withdraw the checkpoints of the store that are not this build's, before any lane starts, so that the lanes build those
/// modules again, each once, and the build reports no result of other inputs: a checkpoint whose artifact is missing, or
/// whose header or manifest is not the one this build makes of the module given the artifacts of its imports' checkpoints,
/// or that imports a module withdrawn. A checkpoint without an artifact (a module that failed) stays; so does one whose
/// closure holds one, which nothing here can judge.
fn withdraw_stale(stripe: &Stripe, cx: &Cx, layout: &Layout, selected: &[bool]) {
    let n = layout.names.len();
    let mut valid: Vec<Option<(crate::artifact::Hash, bool)>> = vec![None; n];
    let mut withdrawn = vec![false; n];
    // Why each withdrawn checkpoint is not this build's, by reason, and the first module of each reason.
    let mut reasons: std::collections::BTreeMap<&'static str, (usize, String)> = Default::default();
    for k in layout.deps..n {
        if !selected[k] || !stripe.published(k) { continue; }
        let row = stripe.load(k, false).expect("a published module's checkpoint");
        let Some(hex) = row["artifact"].as_str() else { continue };
        let hash = crate::artifact::of_hex(hex).expect("an artifact hash");
        let manifest = cx.artifacts.manifest_of(k, |j| valid[j]);
        let stale: Result<bool, &'static str> = match (&manifest, Artifact::open(&cx.artifacts.dir, &hash)) {
            (Err(j), _) if withdrawn[*j] => Err("imports a module withdrawn"),
            (_, Err(_)) => Err("no artifact in the store"),
            (manifest, Ok(artifact)) => {
                let expected = cx.artifacts.header(k, artifact.header.origin);
                if artifact.verify().is_err() { Err("artifact does not verify") }
                else if artifact.header.module != expected.module { Err("header: another module") }
                else if artifact.header.base != expected.base { Err("header: another dependency set (base)") }
                else if artifact.header.direct != expected.direct { Err("header: other direct imports") }
                else if manifest.as_ref().is_ok_and(|m| artifact.manifest().map_or(true, |a| a != *m)) { Err("manifest: other import artifacts") }
                else { Ok(artifact.header.origin == crate::artifact::Origin::StandIn) }
            }
        };
        match stale {
            Ok(stand_in) => valid[k] = Some((hash, stand_in)),
            Err(reason) => {
                stripe.unpublish(k);
                withdrawn[k] = true;
                let entry = reasons.entry(reason).or_insert_with(|| (0, layout.names[k].clone()));
                entry.0 += 1;
            }
        }
    }
    let count: usize = reasons.values().map(|(c, _)| c).sum();
    if count > 0 {
        let why: Vec<String> = reasons.iter().map(|(r, (c, first))| format!("{c} {r} (first {first})")).collect();
        eprintln!("withdrew {count} checkpoints of another build's modules: {}", why.join(", "));
    }
}

/// Whether the build starts another module with `running` modules in flight: with [`ADMISSION_MARGIN`] of memory
/// available, or when none is in flight, so that a build short of memory goes on one module at a time.
pub(super) fn admits_another(running: usize) -> bool {
    running == 0 || available_memory() >= ADMISSION_MARGIN
}

fn published(dir: &Path, k: usize) -> bool { dir.join(k.to_string()).join("status.json").is_file() }

/// Publish module `k`'s status row in the checkpoints `dir`: staged under a name of this publisher's own, then renamed
/// into place. A module another publisher made first keeps that checkpoint, and this one's is dropped.
fn publish(dir: &Path, k: usize, row: &Value) {
    static STAGED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let n = STAGED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = dir.join(format!(".{k}.{}.{n}", std::process::id()));
    if staging.exists() { fs::remove_dir_all(&staging).expect("discard an incomplete checkpoint"); }
    fs::create_dir(&staging).expect("stage module checkpoint");
    fs::write(staging.join("status.json"), format!("{row}\n")).expect("write checkpoint status");
    match fs::rename(&staging, dir.join(k.to_string())) {
        Ok(()) => {}
        Err(e) if matches!(e.kind(), std::io::ErrorKind::DirectoryNotEmpty | std::io::ErrorKind::AlreadyExists) => {
            fs::remove_dir_all(&staging).expect("drop a checkpoint published already");
        }
        Err(e) => panic!("publish module checkpoint: {e}"),
    }
}

/// Once every lane of a build ended: publish `row(name)` for each selected module (by build index) that no lane
/// published, so that the build has a status row for every module.
pub(super) fn publish_unbuilt(dir: &Path, names: &[String], selected: &[bool], row: impl Fn(&str) -> Value) {
    for (k, name) in names.iter().enumerate() {
        if selected[k] && !published(dir, k) { publish(dir, k, &row(name)); }
    }
}

/// The memory a lane needs to start a module (see [`admits`]): a build near its memory limit holds lanes back rather than
/// have the kernel kill one.
const ADMISSION_MARGIN: u64 = 1 << 30;
/// How often a lane held back for memory looks again.
const ADMISSION_POLL: Duration = Duration::from_millis(250);
/// How long a lane other than lane 0 stays held back, with at most one other lane building, before it retires and gives
/// its memory back: memory that stays short without the modules of several lanes in flight is the lanes' retained
/// memory, and the build goes on in fewer lanes.
const RETIRE_AFTER: Duration = Duration::from_secs(30);

/// What a lane does about the next module it could start, by the build's memory.
enum Admission { Start, Wait, Retire }

/// The memory the build can still take: the system's available memory, within the limit of each cgroup it runs in (its
/// headroom there counts the inactive file pages, which the kernel reclaims first).
fn available_memory() -> u64 {
    let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
    let mut available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
        .expect("MemAvailable") * 1024;
    let cgroup = fs::read_to_string("/proc/self/cgroup").expect("read /proc/self/cgroup");
    let mut dir = Path::new("/sys/fs/cgroup").join(cgroup.trim().split_once("::").expect("a cgroup v2 path").1.trim_start_matches('/'));
    loop {
        let read = |f: &str| fs::read_to_string(dir.join(f)).ok();
        if let (Some(max), Some(current), Some(stat)) = (read("memory.max"), read("memory.current"), read("memory.stat"))
            && let (Ok(max), Ok(current)) = (max.trim().parse::<u64>(), current.trim().parse::<u64>())
        {
            let inactive_file = stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()).unwrap_or(0);
            available = available.min((max + inactive_file).saturating_sub(current));
        }
        if !dir.pop() || dir == Path::new("/sys/fs") { return available; }
    }
}

/// Whether lane `index` starts a module, with `available` memory, the lanes `gone` and the other lanes `building` one:
/// with [`ADMISSION_MARGIN`] available; with less, only the first lane not gone and only while no other lane builds,
/// so that the build goes on one module at a time whatever its memory. A lane holds no unpublished claim while it
/// waits, and the first lane not gone always runs (its supervisor forks it again after a crash, and marks it gone when
/// it ends for good, which makes the next lane the first).
fn admits(index: usize, available: u64, gone: &[bool], building: &std::collections::BTreeSet<usize>) -> bool {
    available >= ADMISSION_MARGIN || building.is_empty() && (0..gone.len()).find(|&i| !gone[i]) == Some(index)
}

/// One lane's share of a build with others: it claims the ready module with the longest remaining import path, then
/// restores the imports it lacks from their checkpoints and builds it. Lanes share nothing but the checkpoint directory.
pub(super) struct Lane {
    selected: Vec<bool>,
    /// Each module's source size plus its heaviest chain of importers'.
    priority: Vec<u64>,
    /// The modules this lane builds.
    pub(super) owned: Vec<bool>,
    /// The modules this lane holds or has queued, built or restored.
    local: Vec<bool>,
    queue: std::collections::VecDeque<usize>,
    deps: usize,
    imports: Vec<Vec<usize>>,
    /// Modules known published or claimed: both only ever become true.
    published: Vec<bool>,
    claimed: Vec<bool>,
    /// Wakes the lane when another lane claims or publishes a module.
    watch: Watch,
    /// The lanes known gone: those only ever become gone.
    gone: Vec<bool>,
    /// Whether a lane went since the claims were last read again.
    released: bool,
    /// Whether the lane is held back for memory, which it reported.
    held: bool,
    /// Since when it is held back with at most one other lane building.
    starved: Option<std::time::Instant>,
}

/// An inotify watch on the checkpoint directory for created claims and published modules.
struct Watch(std::os::fd::OwnedFd);

impl Watch {
    fn new(dir: &Path) -> Self {
        use std::os::{fd::FromRawFd, unix::ffi::OsStrExt};
        let fd = unsafe { libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC) };
        assert!(fd >= 0, "inotify_init1: {}", std::io::Error::last_os_error());
        let fd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd) };
        let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).expect("checkpoint directory path");
        let wd = unsafe { libc::inotify_add_watch(std::os::fd::AsRawFd::as_raw_fd(&fd), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO) };
        assert!(wd >= 0, "watch {}: {}", dir.display(), std::io::Error::last_os_error());
        Watch(fd)
    }

    /// Take the events so far, passing `seen` the name of each entry created or moved into the directory; false when
    /// the kernel dropped some (its queue overflowed), so that only a scan of the directory sees them all.
    fn drain(&self, mut seen: impl FnMut(&[u8])) -> bool {
        let mut buf = [0u8; 4096];
        let mut complete = true;
        loop {
            let n = unsafe { libc::read(std::os::fd::AsRawFd::as_raw_fd(&self.0), buf.as_mut_ptr().cast(), buf.len()) };
            if n <= 0 { return complete; }
            let mut at = 0;
            while at < n as usize {
                // `struct inotify_event`: wd, mask, cookie, len, then `len` bytes of NUL-padded name.
                let mask = u32::from_ne_bytes(buf[at + 4..at + 8].try_into().unwrap());
                let len = u32::from_ne_bytes(buf[at + 12..at + 16].try_into().unwrap()) as usize;
                let name = &buf[at + 16..at + 16 + len];
                if mask & libc::IN_Q_OVERFLOW != 0 { complete = false; }
                seen(&name[..name.iter().position(|&b| b == 0).unwrap_or(len)]);
                at += 16 + len;
            }
        }
    }

    /// Block until an event arrives after the last drain, or `timeout` passes.
    fn wait(&self, timeout: Option<Duration>) {
        let mut pfd = libc::pollfd { fd: std::os::fd::AsRawFd::as_raw_fd(&self.0), events: libc::POLLIN, revents: 0 };
        let timeout = timeout.map_or(-1, |t| t.as_millis() as libc::c_int);
        while unsafe { libc::poll(&mut pfd, 1, timeout) } < 0 {
            let err = std::io::Error::last_os_error();
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "poll checkpoint watch: {err}");
        }
    }
}

impl Lane {
    fn new(stripe: &Stripe, layout: &Layout, selected: &[bool], held: &[bool]) -> Self {
        let n = layout.names.len();
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let mut importers = vec![Vec::new(); n];
        for k in layout.deps..n {
            if selected[k] { for &j in &imports[k] { importers[j].push(k); } }
        }
        let mut priority = vec![0u64; n];
        for k in (layout.deps..n).rev() {
            if !selected[k] { continue; }
            let weight = fs::metadata(&layout.files[k]).map_or(1, |m| m.len().max(1));
            priority[k] = weight + importers[k].iter().map(|&d| priority[d]).max().unwrap_or(0);
        }
        let mut lane = Lane { selected: selected.to_vec(), priority, owned: vec![false; n], local: held.to_vec(),
            queue: Default::default(), deps: layout.deps, imports, published: vec![false; n], claimed: vec![false; n],
            watch: Watch::new(&stripe.dir), gone: vec![false; stripe.count], released: false, held: false, starved: None };
        lane.scan(stripe);
        // A restarted lane takes back the modules it claimed and has not published.
        for k in layout.deps..n {
            if selected[k] && !lane.published[k] && lane.claimed[k] && stripe.claimed_by(k) == Some(stripe.index) { lane.enqueue(k); }
        }
        lane
    }

    /// Queue `k` to build after the imports this lane does not hold yet, in build order.
    fn enqueue(&mut self, k: usize) {
        let mut need = Vec::new();
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if self.local[j] { continue; }
            self.local[j] = true;
            need.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        need.sort_unstable();
        self.queue.extend(need);
        self.owned[k] = true;
        self.local[k] = true;
        self.queue.push_back(k);
    }

    /// The next module to restore or build, waiting for other lanes' checkpoints; none once every module is published, or
    /// when the lane retires for want of memory. A lane forked by the build's [`Zygote`] builds only the module the
    /// zygote claimed for it.
    pub(super) fn next(&mut self, stripe: &Stripe) -> Option<usize> {
        loop {
            if let Some(k) = self.queue.pop_front() { return Some(k); }
            if super::recovery::in_lane() { return None; }
            self.drain(stripe);
            match self.best(stripe, |_| true) {
                (Some(k), _) => match self.admission(stripe) {
                    Admission::Start => if stripe.claim(k) { self.enqueue(k) } else { self.claimed[k] = true },
                    Admission::Wait => self.watch.wait(Some(ADMISSION_POLL)),
                    // A lane holds no unpublished claim here: what it built, the others restore.
                    Admission::Retire => {
                        eprintln!("lane {} retires: the build's memory stayed short for {} s with at most one other lane building",
                            stripe.index, RETIRE_AFTER.as_secs());
                        stripe.mark_gone();
                        return None;
                    }
                },
                (None, true) => self.watch.wait(None),
                (None, false) => return None,
            }
        }
    }

    /// The ready module of highest priority: selected, neither held, published nor claimed, with its imports published and
    /// `settled`; and whether any selected module this lane does not hold is unpublished.
    fn best(&mut self, stripe: &Stripe, settled: impl Fn(usize) -> bool) -> (Option<usize>, bool) {
        // A lane gone releases its claims, then marks itself gone: what this lane knew claimed may be free again.
        if self.released {
            self.released = false;
            self.claimed.fill(false);
            self.scan(stripe);
        }
        let mut best: Option<usize> = None;
        let mut unfinished = false;
        for k in self.deps..self.selected.len() {
            if !self.selected[k] || self.local[k] || self.is_published(k) { continue; }
            unfinished = true;
            if self.is_claimed(k) || !(0..self.imports[k].len()).all(|i| {
                let j = self.imports[k][i];
                self.is_published(j) && settled(j)
            }) { continue; }
            if best.is_none_or(|b| self.priority[k] > self.priority[b]) { best = Some(k); }
        }
        (best, unfinished)
    }

    /// Whether the lane starts a module ([`admits`]), waits, or retires after [`RETIRE_AFTER`] held back with at most
    /// one other lane building, unless it is the first lane not gone, which never retires.
    fn admission(&mut self, stripe: &Stripe) -> Admission {
        let available = available_memory();
        let mut building: std::collections::BTreeSet<usize> = (self.deps..self.selected.len())
            .filter(|&j| self.selected[j] && !self.is_published(j) && self.is_claimed(j))
            .filter_map(|j| stripe.claimed_by(j)).collect();
        building.retain(|&i| i != stripe.index && !self.gone[i]);
        if admits(stripe.index, available, &self.gone, &building) {
            self.held = false;
            self.starved = None;
            return Admission::Start;
        }
        if !self.held {
            eprintln!("lane {} holds back: {:.2} GiB of memory available", stripe.index, available as f64 / f64::from(1 << 30));
            self.held = true;
        }
        if building.len() > 1 {
            self.starved = None;
            return Admission::Wait;
        }
        let since = *self.starved.get_or_insert_with(std::time::Instant::now);
        let first = (0..stripe.count).find(|&i| !self.gone[i]);
        if first != Some(stripe.index) && since.elapsed() >= RETIRE_AFTER { Admission::Retire } else { Admission::Wait }
    }

    /// Module `k`'s checkpoint was withdrawn: it is unpublished and unclaimed again.
    fn withdraw(&mut self, k: usize) {
        self.published[k] = false;
        self.claimed[k] = false;
    }

    /// Learn the checkpoints, claims and gone lanes made since the last drain, from the watch's events: a scan of every
    /// module's checkpoint would stat each unpublished module, as many times as modules are published.
    fn drain(&mut self, stripe: &Stripe) {
        let mut names = Vec::new();
        if !self.watch.drain(|name| names.push(name.to_vec())) { return self.scan(stripe); }
        for name in names { self.note(&name); }
    }

    /// Learn every checkpoint, claim and gone lane in the checkpoint directory.
    fn scan(&mut self, stripe: &Stripe) {
        use std::os::unix::ffi::OsStrExt;
        for e in fs::read_dir(&stripe.dir).expect("the checkpoint directory").flatten() {
            self.note(e.file_name().as_bytes());
        }
    }

    /// Learn from the checkpoint directory's entry `name`: a module's checkpoint (`K`), its claim (`claim-K`) or a lane
    /// gone (`gone-I`). Each only ever appears; a withdrawn checkpoint is the zygote's own (`withdraw`).
    fn note(&mut self, name: &[u8]) {
        let number = |s: &[u8]| std::str::from_utf8(s).ok()?.parse::<usize>().ok();
        if let Some(k) = number(name) && k < self.published.len() {
            self.published[k] = true;
        } else if let Some(k) = name.strip_prefix(b"claim-").and_then(number) && k < self.claimed.len() {
            self.claimed[k] = true;
        } else if let Some(i) = name.strip_prefix(b"gone-").and_then(number) && i < self.gone.len() && !self.gone[i] {
            self.gone[i] = true;
            self.released = true;
        }
    }

    /// Publish module `k`'s checkpoint `row`: published for this lane from now on, before its watch reports it.
    fn publish(&mut self, stripe: &Stripe, k: usize, row: &Value) {
        stripe.publish(k, row);
        self.published[k] = true;
    }

    fn is_published(&self, k: usize) -> bool { self.published[k] }

    fn is_claimed(&self, k: usize) -> bool { self.claimed[k] }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Two publishers of one module at once: both return, and one checkpoint stays, with no staging left.
    #[test]
    fn concurrent_publishers_of_a_module_leave_one_checkpoint() {
        let dir = std::env::temp_dir().join(format!("leap-publish-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        for k in 0..64 {
            let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
            let threads: Vec<_> = (0..2).map(|i| {
                let (dir, barrier) = (dir.clone(), barrier.clone());
                std::thread::spawn(move || {
                    barrier.wait();
                    publish(&dir, k, &serde_json::json!({"module": format!("M{k}"), "publisher": i}));
                })
            }).collect();
            for t in threads { t.join().unwrap(); }
            assert!(published(&dir, k));
        }
        let left: Vec<_> = fs::read_dir(&dir).unwrap().flatten().filter(|e| e.file_name().to_string_lossy().starts_with('.')).collect();
        assert!(left.is_empty(), "staging left: {left:?}");
        fs::remove_dir_all(&dir).unwrap();
    }

    /// A lane's own checkpoint is published for it at once, before its watch's events are drained: a wave of cached
    /// modules published by the zygote is not found ready again.
    #[test]
    fn a_lane_sees_its_own_checkpoints_before_draining() {
        let dir = std::env::temp_dir().join(format!("leap-lane-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let stripe = Stripe::lane(dir.clone(), 0, 1);
        let n = 3;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(); n], stock: vec![usize::MAX; n],
            files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0, unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n] };
        let mut lane = Lane::new(&stripe, &layout, &[true; 3], &[false; 3]);
        lane.publish(&stripe, 1, &serde_json::json!({"module": "M1"}));
        assert!(lane.is_published(1));
        assert!(!lane.is_published(2));
        // Another publisher of the same module meanwhile: dropped, the lane's checkpoint stays.
        publish(&dir, 1, &serde_json::json!({"module": "M1", "again": true}));
        lane.drain(&stripe);
        assert!(lane.is_published(1));
        assert_eq!(stripe.load(1, false).unwrap()["module"], "M1");
        assert!(stripe.load(1, false).unwrap().get("again").is_none());
        fs::remove_dir_all(&dir).unwrap();
    }

    /// Short of memory, the first lane not gone builds alone: when lane 0 ended for good, lane 1 takes over.
    #[test]
    fn the_first_lane_not_gone_builds_alone_short_of_memory() {
        let none = std::collections::BTreeSet::new();
        let low = ADMISSION_MARGIN - 1;
        assert!(admits(0, low, &[false, false, false], &none));
        assert!(!admits(1, low, &[false, false, false], &none));
        assert!(admits(1, low, &[true, false, false], &none));
        assert!(!admits(2, low, &[true, false, false], &none));
        assert!(!admits(1, low, &[true, false, false], &[2].into()));
        assert!(admits(2, ADMISSION_MARGIN, &[false, false, false], &[0, 1].into()));
    }

    /// A checkpoint withdrawn after its lane published it is free for any lane: the lane that built it does not take it
    /// back when forked again, and another lane claims it.
    #[test]
    fn a_withdrawn_checkpoint_is_free_for_any_lane() {
        let dir = std::env::temp_dir().join(format!("leap-withdraw-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let n = 2;
        let layout = Layout { names: (0..n).map(|k| format!("M{k}")).collect(), imports: vec![Vec::new(), vec![(0, String::new())]],
            stock: vec![usize::MAX; n], files: vec![PathBuf::new(); n], module: vec![false; n], deps: 0,
            unbuildable: Default::default(), sourceless: vec![false; n], oleans: vec![None; n] };
        let builder = Stripe::lane(dir.clone(), 0, 2);
        assert!(builder.claim(0));
        builder.publish(0, &serde_json::json!({"module": "M0"}));
        builder.unpublish(0);
        let again = Lane::new(&builder, &layout, &[true; 2], &[false; 2]);
        assert!(again.queue.is_empty(), "the builder takes back no withdrawn module");
        let other = Stripe::lane(dir.clone(), 1, 2);
        let mut lane = Lane::new(&other, &layout, &[true; 2], &[false; 2]);
        assert_eq!(lane.best(&other, |_| true).0, Some(0));
        assert!(other.claim(0));
        fs::remove_dir_all(&dir).unwrap();
    }
}

/// Leave the parser report of the process that built `module` (`Parsers::report`) in `dir` for its zygote.
pub(super) fn save_parser_report(dir: &Path, module: &str, report: &str) {
    fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let (path, tmp) = (dir.join(format!("{module}.parsers")), dir.join(format!("{module}.parsers.tmp")));
    fs::write(&tmp, report).and_then(|_| fs::rename(&tmp, &path)).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

/// Leave the deferred dependency module indices materialized while building `module` in `dir` for the zygote.
pub(super) fn save_kernel_replays(dir: &Path, module: &str, modules: &[u32]) {
    fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let mut buf = Vec::with_capacity(modules.len() * 4);
    for &m in modules {
        buf.extend_from_slice(&m.to_le_bytes());
    }
    let (path, tmp) = (dir.join(format!("{module}.kreplay")), dir.join(format!("{module}.kreplay.tmp")));
    fs::write(&tmp, &buf).and_then(|_| fs::rename(&tmp, &path)).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
}

/// The bytes of kernel sections a zygote's kernel worker replays before it restages ([`Zygote::restage_kernel`]):
/// `LEAP_KERNEL_RESTAGE_BYTES`, which `bench/restage-check.sh` and the fixture build tests set small to restage every few
/// modules, or by default 64 MiB.
fn restage_threshold() -> u64 {
    std::env::var("LEAP_KERNEL_RESTAGE_BYTES").map_or(64 << 20, |v| v.parse().expect("LEAP_KERNEL_RESTAGE_BYTES is a number of bytes"))
}

/// The number of in-memory simp theorems the zygote accumulates before restaging them to a flat mapped file
/// ([`Zygote::restage_simp`]): `LEAP_SIMP_RESTAGE_THMS`, or by default 4,000.
fn simp_restage_threshold() -> usize {
    std::env::var("LEAP_SIMP_RESTAGE_THMS").map_or(4_000, |v| v.parse().expect("LEAP_SIMP_RESTAGE_THMS is a number"))
}

/// The number of in-memory instance-trie overlay nodes the zygote accumulates before restaging them to a flat mapped
/// file ([`Zygote::restage_inst`]): `LEAP_INST_RESTAGE_NODES`, or by default 15,000.
fn inst_restage_threshold() -> usize {
    std::env::var("LEAP_INST_RESTAGE_NODES").map_or(15_000, |v| v.parse().expect("LEAP_INST_RESTAGE_NODES is a number"))
}
