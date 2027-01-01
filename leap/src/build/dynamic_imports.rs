//! Closure-scoped resolution of modules on `Lean.searchPathRef` / `LEAN_PATH` into verified
//! [`DependencySet`]s for running Lean programs (launcher executables and `lean --run`).
//!
//! Only the requested root modules and their transitive imports are visited; unrelated `.olean`
//! files on the search path are never read or converted. Foreign artifacts from `.lake/leap/set`
//! are copied into a private staging directory and cryptographically verified via [`Artifact::verify`]
//! before entering any dependency set and never enter `~/.cache/leap/artifacts/`. Stock `.olean`
//! files are converted with `untraced_olean: true` (matching stock `Lean.importModules`, which does
//! not require Lake `.trace` files; when a `.trace` is present, `StockFiles::of_or_untraced` still
//! validates it via `StockFiles::of`).
#![forbid(unsafe_code)]

use crate::artifact::{Artifact, Hash, hex, of_hex};
use crate::build::{deps::DependencySet, deps::Layers, deps::acquire_reader_lease, lean_path, output, par, plan::Plan, plan_cache};
use rustc_hash::{FxHashMap, FxHashSet};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const LEAN_PATH_SET_CACHE_VERSION: &[u8] = b"leap-lean-path-set-v2";

#[derive(serde::Serialize, serde::Deserialize)]
struct StampCacheEntry {
    /// Watched file and directory stamps `(path, stamp)` whose change invalidates `set_dir`.
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    /// Content-addressed set directory in `~/.cache/leap/sets/<key>` (already verified when written).
    set_dir: PathBuf,
}

/// Take the non-toolchain prefix of `search_path`, stopping at the first directory in `toolchain_libs`.
pub(crate) fn search_path_prefix_with_libs(search_path: &[String], toolchain_libs: &[PathBuf]) -> Vec<String> {
    let mut prefix = Vec::new();
    for entry in search_path {
        if entry.is_empty() {
            continue;
        }
        let real = lean_path::real_path(Path::new(entry));
        if toolchain_libs.iter().any(|l| *l == real) {
            break;
        }
        prefix.push(entry.to_owned());
    }
    prefix
}

/// Extract the non-toolchain prefix of `search_path`.
pub(crate) fn search_path_prefix(search_path: &[String]) -> Vec<String> {
    search_path_prefix_with_libs(search_path, &crate::cli::toolchain_libs())
}

/// Locate `<entry>/<M/Path>.olean` along `prefix` in order, returning the first match together with
/// every directory checked up to (and including) the match so a newly added shadowing `.olean` in an
/// earlier directory invalidates the stamp cache.
fn locate_olean_on_prefix(prefix: &[PathBuf], module: &str) -> (Option<PathBuf>, Vec<PathBuf>) {
    let mut rel = PathBuf::new();
    for part in module.split('.') {
        rel.push(part);
    }
    rel.set_extension("olean");
    let mut watched_dirs = Vec::with_capacity(prefix.len());
    for root in prefix {
        let cand = root.join(&rel);
        if let Some(parent) = cand.parent() {
            watched_dirs.push(parent.to_path_buf());
        }
        if cand.is_file() {
            return (Some(cand), watched_dirs);
        }
    }
    (None, watched_dirs)
}

fn stamp_cache_path(toolchain_key: &Hash, entries: &[String], sorted_roots: &[String]) -> PathBuf {
    let mut h = blake3::Hasher::new();
    h.update(LEAN_PATH_SET_CACHE_VERSION);
    h.update(toolchain_key);
    h.update(&(entries.len() as u64).to_le_bytes());
    for entry in entries {
        h.update(&(entry.len() as u64).to_le_bytes());
        h.update(entry.as_bytes());
    }
    h.update(&(sorted_roots.len() as u64).to_le_bytes());
    for root in sorted_roots {
        h.update(&(root.len() as u64).to_le_bytes());
        h.update(root.as_bytes());
    }
    crate::elab::lean_meta::cache_dir()
        .join("lean-path-sets")
        .join(format!("{}.bin", hex(h.finalize().as_bytes())))
}

/// Collect stamps for touched `.lake/leap/set` metadata, checked parent directories, visited `.olean`/`.ir`
/// files, and verified foreign artifacts.
pub(crate) fn collect_watched_stamps(
    project_dirs: &[PathBuf],
    watched_dirs: &[PathBuf],
    olean_paths: &[PathBuf],
    extra_files: &[PathBuf],
) -> Vec<(PathBuf, Option<(u64, i64, u64, u64)>)> {
    let mut paths: Vec<PathBuf> = Vec::new();
    let mut seen: FxHashSet<PathBuf> = FxHashSet::default();
    let mut push = |p: PathBuf| {
        if seen.insert(p.clone()) {
            paths.push(p);
        }
    };
    for dir in project_dirs {
        let set_dir = dir.join(".lake/leap/set");
        push(set_dir.clone());
        for name in ["modules.txt", "places.bin", "base-places.bin"] {
            push(set_dir.join(name));
        }
    }
    for dir in watched_dirs {
        push(dir.clone());
    }
    for file in extra_files {
        push(file.clone());
    }
    for olean in olean_paths {
        let Some(stem) = olean.to_str().and_then(|s| s.strip_suffix("olean")) else {
            push(olean.clone());
            continue;
        };
        for ext in ["olean", "olean.server", "olean.private", "ir.sig", "ir"] {
            push(PathBuf::from(format!("{stem}{ext}")));
        }
    }
    let stamps = par::map(&paths, |p| plan_cache::stamp(p).map(|s| s.parts()));
    paths.into_iter().zip(stamps).collect()
}

fn try_load_cached_set(toolchain: &DependencySet, entries: &[String], sorted_roots: &[String]) -> Option<PathBuf> {
    let path = stamp_cache_path(&toolchain.key(), entries, sorted_roots);
    let bytes = std::fs::read(&path).ok()?;
    let entry: StampCacheEntry = bincode::deserialize(&bytes).ok()?;
    if !DependencySet::has_all_artifacts(&entry.set_dir) {
        return None;
    }
    let ok = par::map(&entry.watched, |(p, expected)| {
        plan_cache::stamp(p).map(|s| s.parts()) == *expected
    });
    if ok.into_iter().all(|v| v) {
        Some(entry.set_dir)
    } else {
        None
    }
}

fn save_cached_set(
    toolchain: &DependencySet,
    entries: &[String],
    sorted_roots: &[String],
    watched: Vec<(PathBuf, Option<(u64, i64, u64, u64)>)>,
    set_dir: &Path,
) {
    if output::skip_cache_writes() {
        return;
    }
    let path = stamp_cache_path(&toolchain.key(), entries, sorted_roots);
    if let Some(parent) = path.parent() {
        let _ = std::fs::create_dir_all(parent);
    }
    let entry = StampCacheEntry { watched, set_dir: set_dir.to_path_buf() };
    if let Ok(bytes) = bincode::serialize(&entry) {
        let _ = crate::cli::write_atomic(&path, &bytes);
    }
}

/// True when `path` is the exact same file (device + inode) as `other`.
fn same_file(path: &Path, other: &Path) -> bool {
    let (Ok(a), Ok(b)) = (std::fs::metadata(path), std::fs::metadata(other)) else {
        return false;
    };
    a.dev() == b.dev() && a.ino() == b.ino()
}

/// Copy `src` into a private staging store under `staging_store` and cryptographically verify its
/// header, directory, and every section against `hash` (`Artifact::verify`). Foreign artifacts are
/// never placed in `~/.cache/leap/artifacts/`.
fn verify_and_stage_one(
    mod_name: &str,
    src: &Path,
    hash: &Hash,
    user_store: &Path,
    readonly_store: Option<&Path>,
    staging_store: &Path,
) -> Result<(), String> {
    let in_user = crate::artifact::path(user_store, hash);
    if same_file(src, &in_user) {
        return Ok(());
    }
    if let Some(ro) = readonly_store
        && same_file(src, &crate::artifact::path(ro, hash))
    {
        return Ok(());
    }
    let staged = crate::artifact::path(staging_store, hash);
    if !staged.is_file() {
        if let Some(parent) = staged.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::copy(src, &staged).map_err(|e| format!("{mod_name}: copy {} for verification: {e}", src.display()))?;
    }
    let art = Artifact::map(&staged, hash).map_err(|e| format!("{mod_name}: {e}"))?;
    art.verify().map_err(|e| format!("{mod_name}: {e}"))
}

/// Persist a verified, content-addressed [`DependencySet`] in `~/.cache/leap/sets/<key>` from
/// `ws_modules` (non-toolchain modules over `toolchain`), cryptographically verifying every artifact
/// that is not already the same file as an entry in the user's artifact store (without writing
/// foreign artifacts into `~/.cache/leap/artifacts/`).
pub(crate) fn persist_verified_set(
    toolchain: &DependencySet,
    ws_modules: &[(String, Hash, PathBuf)],
    layers_base: Option<usize>,
) -> Result<PathBuf, String> {
    let cache = crate::elab::lean_meta::cache_dir();
    let user_store = cache.join("artifacts");
    let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
    let tc_len = toolchain.modules.len();
    let layers = Layers {
        toolchain: tc_len,
        base: layers_base.unwrap_or(tc_len + ws_modules.len()),
    };
    let mut key_h = blake3::Hasher::new();
    key_h.update(&DependencySet::key_of(
        toolchain.modules.iter().map(|m| &m.hash).chain(ws_modules.iter().map(|(_, h, _)| h)),
    ));
    key_h.update(layers.text().as_bytes());
    let key = *key_h.finalize().as_bytes();
    let set_dir = cache.join("sets").join(hex(&key));

    // Always verify foreign artifacts (outside `~/.cache/leap/artifacts/`) before trusting or reusing `set_dir`,
    // so a tampered file in a foreign `.lake/leap/set` is rejected even if a prior clean set exists under `key`.
    let staging = crate::cli::TempDir::try_new("leap-verify-artifacts")
        .map_err(|e| format!("create staging directory for artifact verification: {e}"))?;
    let staging_store = staging.path().join("artifacts");
    let checks: Vec<Result<(), String>> = par::map(ws_modules, |(name, hash, path)| {
        verify_and_stage_one(name, path, hash, &user_store, readonly_store.as_deref(), &staging_store)
    });
    for r in checks {
        r?;
    }

    if !DependencySet::has_all_artifacts(&set_dir) {
        if let Some(parent) = set_dir.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        let pairs: Vec<(String, Hash)> = ws_modules.iter().map(|(n, h, _)| (n.clone(), *h)).collect();
        let mut stores: Vec<&Path> = vec![staging_store.as_path(), user_store.as_path()];
        if let Some(ro) = readonly_store.as_deref() {
            stores.push(ro);
        }
        DependencySet::publish_or_repair_from_stores(
            &set_dir,
            toolchain,
            &stores,
            &pairs,
            &toolchain.dir.join("head.jsonl"),
            Some(layers),
        )?;
    }
    let roots = cache.join("roots");
    let root = roots.join(hex(&key));
    let _ = std::fs::create_dir_all(&roots);
    if root.symlink_metadata().is_err() {
        let _ = std::os::unix::fs::symlink(&set_dir, &root);
    }
    Ok(set_dir)
}

/// Outermost ancestor `dir` of `entry` such that `entry` is under `dir/.lake` and `dir` is a Lake
/// workspace (has a lakefile or a complete `.lake/leap/set`).
fn find_project_root(entry: &Path) -> Option<PathBuf> {
    let real = lean_path::real_path(entry);
    let mut best = None;
    for anc in real.ancestors() {
        if real.starts_with(anc.join(".lake"))
            && (crate::cli::has_lakefile(anc) || DependencySet::is_complete(&anc.join(".lake/leap/set")))
        {
            best = Some(anc.to_path_buf());
        }
    }
    best
}

/// Read `(module, hash, artifact_path)` entries after `toolchain` from a complete `.lake/leap/set`,
/// returning `Ok(None)` when the set is for another format or toolchain.
fn read_leap_set_entries(
    toolchain: &DependencySet,
    set_dir: &Path,
) -> Result<Option<(Vec<(String, Hash, PathBuf)>, Option<std::time::SystemTime>)>, String> {
    let format = match std::fs::read_to_string(set_dir.join("format")) {
        Ok(f) => f,
        Err(_) => return Ok(None),
    };
    if format.trim() != hex(&crate::artifact::toolchain()) {
        return Ok(None);
    }
    let text = std::fs::read_to_string(set_dir.join("modules.txt"))
        .map_err(|e| format!("{}: {e}", set_dir.join("modules.txt").display()))?;
    let mtime = std::fs::metadata(set_dir.join("modules.txt")).ok().and_then(|m| m.modified().ok());
    let mut listed = Vec::new();
    for line in text.lines() {
        let Some((name, hash_hex)) = line.rsplit_once(' ') else {
            return Err(format!("{}: malformed modules.txt line", set_dir.display()));
        };
        let hash = of_hex(hash_hex).map_err(|e| format!("{}: {name}: {e}", set_dir.display()))?;
        listed.push((name.to_owned(), hash));
    }
    let tc_len = toolchain.modules.len();
    if listed.len() < tc_len
        || listed[..tc_len]
            .iter()
            .zip(&toolchain.modules)
            .any(|((n, h), m)| n != &m.header.module || h != &m.hash)
    {
        return Ok(None);
    }
    let store = set_dir.join("artifacts");
    let entries = listed
        .into_iter()
        .skip(tc_len)
        .map(|(n, h)| {
            let p = crate::artifact::path(&store, &h);
            (n, h, p)
        })
        .collect();
    Ok(Some((entries, mtime)))
}

/// Convert stock `.olean` files `oleans` (with pre-parsed headers) over `base_dir` via Leap's
/// standard `build --plan` (`olean_only: true`, `untraced_olean: true`), returning converted
/// `(module, hash, artifact_path)` entries in topological order.
fn convert_stock_oleans(
    base_dir: &Path,
    base_names: &FxHashSet<String>,
    by_name: &FxHashMap<String, (PathBuf, bool, Vec<crate::build::plan::Import>)>,
    roots_order: &[String],
) -> Result<Vec<(String, Hash, PathBuf)>, String> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Mark {
        Visiting,
        Ok,
        Bad,
    }
    let mut marks: FxHashMap<String, Mark> = FxHashMap::default();
    let mut ordered: Vec<crate::build::plan::Module> = Vec::new();
    fn dfs(
        name: &str,
        base_names: &FxHashSet<String>,
        by_name: &FxHashMap<String, (PathBuf, bool, Vec<crate::build::plan::Import>)>,
        marks: &mut FxHashMap<String, Mark>,
        ordered: &mut Vec<crate::build::plan::Module>,
    ) -> bool {
        if base_names.contains(name) {
            return true;
        }
        if let Some(&m) = marks.get(name) {
            return m == Mark::Ok;
        }
        let Some((path, is_mod, imps)) = by_name.get(name) else {
            return false;
        };
        marks.insert(name.to_owned(), Mark::Visiting);
        for imp in imps {
            if !dfs(&imp.module, base_names, by_name, marks, ordered) {
                marks.insert(name.to_owned(), Mark::Bad);
                return false;
            }
        }
        marks.insert(name.to_owned(), Mark::Ok);
        let mut m = crate::cli::file_module(name, path, *is_mod, imps.clone());
        m.olean = Some(path.clone());
        m.olean_as_is = Some(path.clone());
        m.untraced_olean = true;
        ordered.push(m);
        true
    }
    for name in roots_order {
        dfs(name, base_names, by_name, &mut marks, &mut ordered);
    }
    if ordered.is_empty() {
        return Ok(Vec::new());
    }
    let targets: Vec<String> = ordered.iter().map(|m| m.name.clone()).collect();
    let plan = Plan {
        package_of: Default::default(),
        root: None,
        targets: Vec::new(),
        elab_only_targets: Vec::new(),
        needs: Vec::new(),
        modules: ordered,
        env: Vec::new(),
        natives: Vec::new(),
        custom_targets: Vec::new(),
        leap_only: false,
        olean_only: true,
        native_files: Some(Vec::new()),
        root_lean_options: None,
        root_lean_args: Vec::new(),
        more_global_server_args: Vec::new(),
        root_server_options: None,
        git_checkouts: Vec::new(),
        lean_version: lean_rt::patches::active().version.to_owned(),
        workspace: Default::default(),
        source_hash: None,
    };
    let work = crate::cli::TempDir::try_new("leap-lean-path-convert")
        .map_err(|e| format!("create temporary conversion directory: {e}"))?;
    let plan_path = work.path().join("plan.bin");
    let out_dir = work.path().join("out");
    std::fs::create_dir_all(&out_dir).map_err(|e| format!("{}: {e}", out_dir.display()))?;
    std::fs::write(&plan_path, plan.to_bin()).map_err(|e| format!("{}: {e}", plan_path.display()))?;

    let stderr_path = work.path().join("convert.stderr");
    let stderr_file = std::fs::File::create(&stderr_path)
        .map_err(|e| format!("{}: {e}", stderr_path.display()))?;
    let mut cmd = Command::new(leap_sys::process::current_exe().map_err(|e| e.to_string())?);
    crate::cli::own_build(&mut cmd);
    // Running programs inherit `LEAP_BUILD_LANES=1` from their launcher build; clear it so
    // stock `.olean` conversion uses parallel lanes like a normal build.
    cmd.arg("build")
        .arg("--plan")
        .arg(&plan_path)
        .arg(base_dir)
        .arg(&out_dir)
        .env_remove("LEAP_BUILD_LANES")
        .env("LEAP_EXACT_SET", "1")
        .env_remove("LEAP_EXACT_TARGETS")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::from(stderr_file));
    if targets.len() > 16 {
        let targets_file = work.path().join("targets.txt");
        std::fs::write(&targets_file, format!("{}\n", targets.join("\n")))
            .map_err(|e| format!("{}: {e}", targets_file.display()))?;
        cmd.arg("--targets-file").arg(&targets_file);
    } else {
        cmd.args(&targets);
    }
    let mut child = cmd.spawn().map_err(|e| format!("run stock .olean conversion: {e}"))?;
    let started = std::time::Instant::now();
    let mut announced = false;
    let mut last_report = started;
    let total = targets.len();
    let progress_path = out_dir.join("progress.jsonl");
    let status_path = out_dir.join("status.jsonl");
    let count_done = || -> usize {
        // Multi-lane builds stream completed modules to `progress.jsonl`; single-module builds write `status.jsonl`.
        let Ok(bytes) = std::fs::read(&progress_path).or_else(|_| std::fs::read(&status_path)) else {
            return 0;
        };
        bytes
            .split(|&c| c == b'\n')
            .filter(|line| memchr::memmem::find(line, b"\"module\":").is_some())
            .count()
    };
    loop {
        match child.try_wait().map_err(|e| format!("wait for stock .olean conversion: {e}"))? {
            Some(_) => break,
            None => {
                let now = std::time::Instant::now();
                if (!announced && now.duration_since(started) >= std::time::Duration::from_secs(2))
                    || (announced && now.duration_since(last_report) >= std::time::Duration::from_secs(10))
                {
                    let done = count_done().min(total);
                    eprintln!(
                        "leap: converting stock .olean modules ({done}/{total}, {} s)...",
                        now.duration_since(started).as_secs()
                    );
                    announced = true;
                    last_report = now;
                }
                std::thread::sleep(std::time::Duration::from_millis(250));
            }
        }
    }
    if announced {
        let done = count_done().min(total);
        eprintln!(
            "leap: converted {done}/{total} stock .olean modules in {} s.",
            started.elapsed().as_secs()
        );
    }
    if !status_path.is_file() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(format!("converting stock .olean files failed: {}", stderr.trim()));
    }
    let (built_raw, _) = crate::cli::built_modules(&out_dir);
    if built_raw.is_empty() {
        let stderr = std::fs::read_to_string(&stderr_path).unwrap_or_default();
        return Err(format!("converting stock .olean files produced no modules: {}", stderr.trim()));
    }
    let built_map: FxHashMap<String, Hash> = built_raw.into_iter().collect();
    let user_store = crate::elab::lean_meta::cache_dir().join("artifacts");
    let out_store = out_dir.join("artifacts");
    let mut good: FxHashSet<String> = base_names.clone();
    let mut result = Vec::with_capacity(built_map.len());
    for name in &targets {
        let Some(&hash) = built_map.get(name) else { continue };
        let Some((_, _, imps)) = by_name.get(name) else { continue };
        if !imps.iter().all(|i| good.contains(&i.module)) {
            continue;
        }
        good.insert(name.clone());
        let user_path = crate::artifact::path(&user_store, &hash);
        let path = if user_path.is_file() {
            user_path
        } else {
            crate::artifact::path(&out_store, &hash)
        };
        result.push((name.clone(), hash, path));
    }
    Ok(result)
}

/// Select the maximal subset of `candidates` (in topological order) whose direct imports are all
/// present with the exact artifact hashes they were built over in their own `.lake/leap/set`.
/// Returns `(ordered_accepted, rejected_names)`.
fn filter_consistent_leap_modules(
    tc_hashes: &FxHashMap<String, Hash>,
    set_hashes: &[FxHashMap<String, Hash>],
    candidates: &[(String, Hash, PathBuf, Vec<String>, usize)],
) -> (Vec<(String, Hash, PathBuf)>, Vec<String>) {
    let mut by_name: FxHashMap<&str, (Hash, &PathBuf, &[String], usize)> = FxHashMap::default();
    for (name, hash, path, direct, set_idx) in candidates {
        by_name.insert(name.as_str(), (*hash, path, direct.as_slice(), *set_idx));
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Visiting,
        Ok,
        Bad,
    }
    let mut states: FxHashMap<String, State> = FxHashMap::default();
    let mut chosen_hashes: FxHashMap<String, Hash> = tc_hashes.clone();
    let mut ordered = Vec::new();
    fn visit(
        name: &str,
        tc_hashes: &FxHashMap<String, Hash>,
        set_hashes: &[FxHashMap<String, Hash>],
        by_name: &FxHashMap<&str, (Hash, &PathBuf, &[String], usize)>,
        states: &mut FxHashMap<String, State>,
        chosen_hashes: &mut FxHashMap<String, Hash>,
        ordered: &mut Vec<(String, Hash, PathBuf)>,
    ) -> bool {
        if tc_hashes.contains_key(name) {
            return true;
        }
        if let Some(&s) = states.get(name) {
            return s == State::Ok;
        }
        let Some(&(hash, path, direct, set_idx)) = by_name.get(name) else {
            return false;
        };
        states.insert(name.to_owned(), State::Visiting);
        let own_set = &set_hashes[set_idx];
        for dep in direct {
            if !visit(dep, tc_hashes, set_hashes, by_name, states, chosen_hashes, ordered) {
                states.insert(name.to_owned(), State::Bad);
                return false;
            }
            if chosen_hashes.get(dep) != own_set.get(dep) {
                states.insert(name.to_owned(), State::Bad);
                return false;
            }
        }
        states.insert(name.to_owned(), State::Ok);
        chosen_hashes.insert(name.to_owned(), hash);
        ordered.push((name.to_owned(), hash, path.clone()));
        true
    }
    let mut rejected = Vec::new();
    for (name, _, _, _, _) in candidates {
        if !visit(name, tc_hashes, set_hashes, &by_name, &mut states, &mut chosen_hashes, &mut ordered) {
            rejected.push(name.clone());
        }
    }
    (ordered, rejected)
}

/// Fast read-only probe: whether any module in `missing` is present on the non-toolchain prefix
/// of `search_path` (either as a `.olean` file or in a complete `.lake/leap/set`). Performs no
/// conversions or writes, so a doomed dynamic import fails immediately while genuine unknown modules
/// still reach the standard `unknown module` error.
pub(crate) fn any_on_search_path(
    toolchain: &DependencySet,
    search_path: &[String],
    missing: &[String],
) -> bool {
    let entries = search_path_prefix(search_path);
    if entries.is_empty() || missing.is_empty() {
        return false;
    }
    let prefix_paths: Vec<PathBuf> = entries.iter().map(PathBuf::from).collect();
    if missing.iter().any(|m| locate_olean_on_prefix(&prefix_paths, m).0.is_some()) {
        return true;
    }
    let missing_set: FxHashSet<&str> = missing.iter().map(String::as_str).collect();
    let mut seen_projects: FxHashSet<PathBuf> = FxHashSet::default();
    for entry in &prefix_paths {
        if let Some(proj) = find_project_root(entry)
            && seen_projects.insert(proj.clone())
        {
            let set_dir = proj.join(".lake/leap/set");
            if DependencySet::is_complete(&set_dir)
                && let Ok(Some((mods, _))) = read_leap_set_entries(toolchain, &set_dir)
                && mods.iter().any(|(name, _, _)| missing_set.contains(name.as_str()))
            {
                return true;
            }
        }
    }
    false
}

/// Resolve ONLY `requested` and their transitive imports on `search_path` (from `.lake/leap/set`
/// workspaces and/or stock `.olean` directories) into a verified, cached [`DependencySet`] in
/// `~/.cache/leap/sets/<key>`. Unrelated modules on `search_path` are never opened or converted.
///
/// Returns `Ok(None)` when `search_path` has no non-toolchain entries or none of `requested` are
/// resolvable on it (so the caller reports the standard `unknown module` error).
pub(crate) fn resolve_imports_from_search_path(
    toolchain: &DependencySet,
    search_path: &[String],
    requested: &[String],
) -> Result<Option<PathBuf>, String> {
    let entries = search_path_prefix(search_path);
    if entries.is_empty() {
        return Ok(None);
    }
    let tc_names: FxHashSet<&str> = toolchain.names().collect();
    let mut sorted_roots: Vec<String> = requested
        .iter()
        .filter(|m| !tc_names.contains(m.as_str()))
        .cloned()
        .collect();
    sorted_roots.sort();
    sorted_roots.dedup();
    if sorted_roots.is_empty() {
        return Ok(None);
    }
    if let Some(dir) = try_load_cached_set(toolchain, &entries, &sorted_roots) {
        return Ok(Some(dir));
    }
    if crate::elab::lean_meta::cache_base_dir().is_none()
        && crate::elab::lean_meta::read_only_home().is_ok_and(|h| h.is_some())
    {
        return Ok(None);
    }

    let tc_hashes: FxHashMap<String, Hash> = toolchain
        .modules
        .iter()
        .map(|m| (m.header.module.clone(), m.hash))
        .collect();
    let prefix_paths: Vec<PathBuf> = entries.iter().map(PathBuf::from).collect();

    // Index any complete `.lake/leap/set` workspaces referenced by `entries` (just their `modules.txt`).
    let mut project_dirs: Vec<PathBuf> = Vec::new();
    let mut seen_projects: FxHashSet<PathBuf> = FxHashSet::default();
    let mut leases = Vec::new();
    let mut leap_set_hashes: Vec<FxHashMap<String, Hash>> = Vec::new();
    let mut leap_index: FxHashMap<String, (Hash, PathBuf, Option<std::time::SystemTime>, usize)> = FxHashMap::default();
    for entry in &prefix_paths {
        if let Some(proj) = find_project_root(entry)
            && seen_projects.insert(proj.clone())
        {
            project_dirs.push(proj.clone());
            let set_dir = proj.join(".lake/leap/set");
            if DependencySet::is_complete(&set_dir) {
                leases.push(acquire_reader_lease(&set_dir));
                if let Some((mods, mtime)) = read_leap_set_entries(toolchain, &set_dir)? {
                    let set_idx = leap_set_hashes.len();
                    let mut this_set = tc_hashes.clone();
                    for (name, hash, _) in &mods {
                        this_set.insert(name.clone(), *hash);
                    }
                    leap_set_hashes.push(this_set);
                    for (name, hash, path) in mods {
                        if !tc_names.contains(name.as_str()) {
                            leap_index.entry(name).or_insert((hash, path, mtime, set_idx));
                        }
                    }
                }
            }
        }
    }

    // Parallel wave BFS over ONLY the transitive import closure of `sorted_roots`.
    enum Discovered {
        Leap {
            name: String,
            hash: Hash,
            path: PathBuf,
            direct: Vec<String>,
            set_idx: usize,
            fallback_olean: Option<PathBuf>,
            watched_dirs: Vec<PathBuf>,
        },
        Olean {
            name: String,
            path: PathBuf,
            is_mod: bool,
            imports: Vec<crate::build::plan::Import>,
            watched_dirs: Vec<PathBuf>,
        },
        Missing(String),
    }

    let mut visited: FxHashSet<String> = FxHashSet::default();
    let mut frontier: Vec<String> = Vec::new();
    for r in &sorted_roots {
        if visited.insert(r.clone()) {
            frontier.push(r.clone());
        }
    }

    let mut leap_candidates: Vec<(String, Hash, PathBuf, Vec<String>, usize)> = Vec::new();
    let mut fallback_oleans: FxHashMap<String, PathBuf> = FxHashMap::default();
    let mut olean_headers: FxHashMap<String, (PathBuf, bool, Vec<crate::build::plan::Import>)> = FxHashMap::default();
    let mut olean_order: Vec<String> = Vec::new();
    let mut watched_dirs: Vec<PathBuf> = Vec::new();
    let mut watched_oleans: Vec<PathBuf> = Vec::new();
    let mut first_missing: Option<String> = None;

    while !frontier.is_empty() {
        let wave: Vec<Result<Discovered, String>> = par::map(&frontier, |mod_name| {
            let (olean_path, dirs) = locate_olean_on_prefix(&prefix_paths, mod_name);
            if let Some((hash, art_path, set_mtime, set_idx)) = leap_index.get(mod_name) {
                let olean_is_newer = olean_path.as_ref().is_some_and(|op| {
                    let om = std::fs::metadata(op).ok().and_then(|m| m.modified().ok());
                    match (om, set_mtime) {
                        (Some(o), Some(s)) => o > *s,
                        _ => false,
                    }
                });
                if !olean_is_newer {
                    let art = Artifact::map(art_path, hash).map_err(|e| format!("{mod_name}: {e}"))?;
                    let direct = art.header.direct.iter().map(|i| i.module.clone()).collect();
                    return Ok(Discovered::Leap {
                        name: mod_name.clone(),
                        hash: *hash,
                        path: art_path.clone(),
                        direct,
                        set_idx: *set_idx,
                        fallback_olean: olean_path,
                        watched_dirs: dirs,
                    });
                }
            }
            let Some(op) = olean_path else {
                return Ok(Discovered::Missing(mod_name.clone()));
            };
            let (is_mod, imports) = crate::elab::lean_meta::stock_header_or_untraced(&op)
                .map_err(|e| format!("{mod_name} ({}): {e}", op.display()))?;
            Ok(Discovered::Olean {
                name: mod_name.clone(),
                path: op,
                is_mod,
                imports,
                watched_dirs: dirs,
            })
        });

        let mut next_frontier = Vec::new();
        for res in wave {
            match res? {
                Discovered::Leap { name, hash, path, direct, set_idx, fallback_olean, watched_dirs: dirs } => {
                    watched_dirs.extend(dirs);
                    if let Some(op) = fallback_olean {
                        watched_oleans.push(op.clone());
                        fallback_oleans.insert(name.clone(), op);
                    }
                    for dep in &direct {
                        if !tc_names.contains(dep.as_str()) && visited.insert(dep.clone()) {
                            next_frontier.push(dep.clone());
                        }
                    }
                    leap_candidates.push((name, hash, path, direct, set_idx));
                }
                Discovered::Olean { name, path, is_mod, imports, watched_dirs: dirs } => {
                    watched_dirs.extend(dirs);
                    watched_oleans.push(path.clone());
                    for imp in &imports {
                        if !tc_names.contains(imp.module.as_str()) && visited.insert(imp.module.clone()) {
                            next_frontier.push(imp.module.clone());
                        }
                    }
                    olean_order.push(name.clone());
                    olean_headers.insert(name, (path, is_mod, imports));
                }
                Discovered::Missing(name) => {
                    if first_missing.is_none() {
                        first_missing = Some(name);
                    }
                }
            }
        }
        if first_missing.is_some() {
            break;
        }
        frontier = next_frontier;
    }

    if leap_candidates.is_empty() && olean_order.is_empty() {
        return Ok(None);
    }
    if let Some(missing) = first_missing {
        return Err(format!(
            "unknown module '{missing}': not found in the toolchain or on Lean.searchPathRef"
        ));
    }

    let (leap_base, rejected) = if leap_candidates.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        filter_consistent_leap_modules(&tc_hashes, &leap_set_hashes, &leap_candidates)
    };

    // Any Leap-set module rejected for cross-set import-hash mismatch falls back to its `.olean` if available.
    if !rejected.is_empty() {
        let parsed: Vec<Result<Option<(String, PathBuf, bool, Vec<crate::build::plan::Import>)>, String>> =
            par::map(&rejected, |name| {
                let Some(op) = fallback_oleans.get(name) else { return Ok(None) };
                let (is_mod, imports) = crate::elab::lean_meta::stock_header_or_untraced(op)
                    .map_err(|e| format!("{name} ({}): {e}", op.display()))?;
                Ok(Some((name.clone(), op.clone(), is_mod, imports)))
            });
        for res in parsed {
            if let Some((name, op, is_mod, imports)) = res? {
                if !olean_headers.contains_key(&name) {
                    olean_order.push(name.clone());
                    olean_headers.insert(name, (op, is_mod, imports));
                }
            }
        }
    }

    let user_store = crate::elab::lean_meta::cache_dir().join("artifacts");
    let readonly_store = crate::elab::lean_meta::cache_base_dir().map(|d| d.join("artifacts"));
    let is_foreign = |path: &Path, hash: &Hash| -> bool {
        !same_file(path, &crate::artifact::path(&user_store, hash))
            && !readonly_store
                .as_deref()
                .is_some_and(|ro| same_file(path, &crate::artifact::path(ro, hash)))
    };

    let foreign_files: Vec<PathBuf> = leap_base
        .iter()
        .filter(|(_, h, p)| is_foreign(p, h))
        .map(|(_, _, p)| p.clone())
        .collect();
    let leap_base_dir = if leap_base.is_empty() {
        toolchain.dir.clone()
    } else {
        persist_verified_set(toolchain, &leap_base, None)?
    };

    let all_ws = if olean_order.is_empty() {
        leap_base
    } else {
        let mut base_names: FxHashSet<String> = tc_names.iter().map(|s| (*s).to_owned()).collect();
        base_names.extend(leap_base.iter().map(|(n, _, _)| n.clone()));
        let converted = convert_stock_oleans(&leap_base_dir, &base_names, &olean_headers, &olean_order)?;
        let mut combined = leap_base;
        combined.extend(converted);
        combined
    };

    let resolved_names: FxHashSet<&str> = tc_names
        .iter()
        .copied()
        .chain(all_ws.iter().map(|(n, _, _)| n.as_str()))
        .collect();
    if !sorted_roots.iter().all(|r| resolved_names.contains(r.as_str())) {
        return Ok(None);
    }

    let set_dir = persist_verified_set(toolchain, &all_ws, None)?;
    drop(leases);
    let watched = collect_watched_stamps(&project_dirs, &watched_dirs, &watched_oleans, &foreign_files);
    save_cached_set(toolchain, &entries, &sorted_roots, watched, &set_dir);
    Ok(Some(set_dir))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn search_path_prefix_stops_at_toolchain_lib() {
        let dir = crate::cli::TempDir::new("leap-dyn-prefix");
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let a = root.join("proj_a");
        let b = root.join("proj_b");
        let tc = root.join("tc/lib/lean");
        let after = root.join("after");
        for d in [&a, &b, &tc, &after] {
            std::fs::create_dir_all(d).unwrap();
        }
        let sp = vec![
            a.display().to_string(),
            b.display().to_string(),
            tc.display().to_string(),
            after.display().to_string(),
        ];
        let got = search_path_prefix_with_libs(&sp, std::slice::from_ref(&tc));
        assert_eq!(got, vec![a.display().to_string(), b.display().to_string()]);
    }

    #[test]
    fn locate_olean_watches_earlier_dirs_and_ignores_unrelated_siblings() {
        let dir = crate::cli::TempDir::new("leap-dyn-stamps");
        let root = dir.path();
        let early = root.join("early");
        let late = root.join("late");
        std::fs::create_dir_all(&early).unwrap();
        std::fs::create_dir_all(&late).unwrap();
        let olean = late.join("Foo.olean");
        std::fs::write(&olean, b"v1").unwrap();
        // An unrelated corrupt sibling in `early` must never affect locating `Foo`.
        std::fs::write(early.join("Broken.olean"), b"corrupt").unwrap();
        let (found, dirs) = locate_olean_on_prefix(&[early.clone(), late.clone()], "Foo");
        assert_eq!(found, Some(olean.clone()));
        assert_eq!(dirs, vec![early.clone(), late.clone()]);
        let watched = collect_watched_stamps(&[], &dirs, &[olean.clone()], &[]);
        assert!(watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        // Mutating `Foo.olean` invalidates the stamp.
        std::fs::write(&olean, b"v2-longer").unwrap();
        assert!(!watched.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        // Re-snapshot, then add a shadowing `Foo.olean` in `early`.
        let watched2 = collect_watched_stamps(&[], &dirs, &[olean], &[]);
        assert!(watched2.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(early.join("Foo.olean"), b"shadow").unwrap();
        assert!(!watched2.iter().all(|(p, expected)| plan_cache::stamp(p).map(|s| s.parts()) == *expected));
    }

    #[test]
    fn verify_and_stage_rejects_tampered_artifact_without_polluting_user_store() {
        let dir = crate::cli::TempDir::new("leap-dyn-tamper");
        let root = dir.path();
        let user_store = root.join("user-artifacts");
        let staging_store = root.join("staging-artifacts");
        std::fs::create_dir_all(&user_store).unwrap();
        let bad_file = root.join("tampered.oleap");
        std::fs::write(&bad_file, b"not-a-valid-oleap-artifact").unwrap();
        let claimed_hash = [7u8; 32];
        let err = verify_and_stage_one("Tampered", &bad_file, &claimed_hash, &user_store, None, &staging_store)
            .expect_err("tampered artifact must be rejected");
        assert!(err.contains("Tampered"), "unexpected error: {err}");
        assert!(!crate::artifact::path(&user_store, &claimed_hash).exists());
    }

    #[test]
    fn find_project_root_picks_outermost_workspace() {
        let dir = crate::cli::TempDir::new("leap-dyn-root");
        let root = std::fs::canonicalize(dir.path()).unwrap();
        let ws = root.join("mathlib");
        let dep_lib = ws.join(".lake/packages/batteries/.lake/build/lib/lean");
        let standalone = root.join("standalone");
        std::fs::create_dir_all(&dep_lib).unwrap();
        std::fs::create_dir_all(&standalone).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"mathlib\"\n").unwrap();
        std::fs::write(ws.join(".lake/packages/batteries/lakefile.toml"), "name = \"batteries\"\n").unwrap();
        assert_eq!(find_project_root(&dep_lib), Some(ws.clone()));
        assert_eq!(find_project_root(&ws.join(".lake/build/lib/lean")), Some(ws));
        assert_eq!(find_project_root(&standalone), None);
    }

    #[test]
    fn filter_consistent_leap_modules_rejects_mismatched_import_hashes_across_sets() {
        let mut tc_hashes = FxHashMap::default();
        tc_hashes.insert("Init".to_owned(), [0u8; 32]);
        let shared_v1 = [1u8; 32];
        let shared_v2 = [2u8; 32];
        let only_a_h = [3u8; 32];
        let only_b_h = [4u8; 32];
        let indep_b_h = [5u8; 32];

        let mut set_a = tc_hashes.clone();
        set_a.insert("Shared".to_owned(), shared_v1);
        set_a.insert("OnlyA".to_owned(), only_a_h);

        let mut set_b = tc_hashes.clone();
        set_b.insert("Shared".to_owned(), shared_v2);
        set_b.insert("OnlyB".to_owned(), only_b_h);
        set_b.insert("IndepB".to_owned(), indep_b_h);

        let candidates = vec![
            ("Shared".to_owned(), shared_v1, PathBuf::from("/a/shared"), vec!["Init".to_owned()], 0),
            ("OnlyA".to_owned(), only_a_h, PathBuf::from("/a/onlya"), vec!["Shared".to_owned()], 0),
            ("OnlyB".to_owned(), only_b_h, PathBuf::from("/b/onlyb"), vec!["Shared".to_owned()], 1),
            ("IndepB".to_owned(), indep_b_h, PathBuf::from("/b/indepb"), vec!["Init".to_owned()], 1),
        ];
        let (accepted, rejected) = filter_consistent_leap_modules(&tc_hashes, &[set_a, set_b], &candidates);
        let accepted_names: Vec<&str> = accepted.iter().map(|(n, _, _)| n.as_str()).collect();
        assert_eq!(accepted_names, vec!["Shared", "OnlyA", "IndepB"]);
        assert_eq!(rejected, vec!["OnlyB".to_owned()]);
    }

    #[test]
    fn try_load_rejects_set_with_missing_last_artifact_without_panicking() {
        let dir = crate::cli::TempDir::new("leap-dyn-missing-art");
        let set_dir = dir.path().join("set");
        let arts = set_dir.join("artifacts");
        std::fs::create_dir_all(&arts).unwrap();
        std::fs::write(set_dir.join("format"), format!("{}\n", hex(&crate::artifact::toolchain()))).unwrap();
        std::fs::write(set_dir.join("head.jsonl"), b"").unwrap();
        std::fs::write(set_dir.join(crate::build::deps::BUILTIN_PARSER), b"").unwrap();
        let h = [0x42u8; 32];
        std::fs::write(set_dir.join("modules.txt"), format!("Fake.Mod {}\n", hex(&h))).unwrap();
        assert!(DependencySet::is_complete(&set_dir));
        assert!(!DependencySet::has_all_artifacts(&set_dir));
        let err = DependencySet::try_load(&set_dir).err().expect("missing artifact must return Err, not panic");
        assert!(err.contains("Fake.Mod"), "unexpected error: {err}");
    }

    #[test]
    fn try_load_rejects_malformed_layers_without_panicking() {
        let dir = crate::cli::TempDir::new("leap-dyn-bad-layers");
        let set_dir = dir.path().join("set");
        std::fs::create_dir_all(set_dir.join("artifacts")).unwrap();
        std::fs::write(set_dir.join("format"), format!("{}\n", hex(&crate::artifact::toolchain()))).unwrap();
        std::fs::write(set_dir.join("head.jsonl"), b"").unwrap();
        std::fs::write(set_dir.join(crate::build::deps::BUILTIN_PARSER), b"").unwrap();
        std::fs::write(set_dir.join("modules.txt"), b"").unwrap();
        // Legitimate absence of `layers` succeeds.
        assert!(DependencySet::has_all_artifacts(&set_dir));
        assert!(DependencySet::try_load(&set_dir).is_ok());
        // Present but malformed `layers` is rejected without panicking.
        std::fs::write(set_dir.join("layers"), "toolchain 0\nbase ").unwrap();
        assert!(!DependencySet::has_all_artifacts(&set_dir));
        let err = DependencySet::try_load(&set_dir).err().expect("malformed layers must return Err");
        assert!(err.contains("layers"), "unexpected error: {err}");
    }

    #[test]
    fn publish_or_repair_preserves_concurrent_leased_set_and_repairs_in_place() {
        use std::os::unix::fs::MetadataExt;
        let dir = crate::cli::TempDir::new("leap-dyn-concurrent-publish");
        let tc_dir = dir.path().join("tc");
        std::fs::create_dir_all(tc_dir.join("artifacts")).unwrap();
        std::fs::write(tc_dir.join("format"), format!("{}\n", hex(&crate::artifact::toolchain()))).unwrap();
        std::fs::write(tc_dir.join("head.jsonl"), b"").unwrap();
        std::fs::write(tc_dir.join(crate::build::deps::BUILTIN_PARSER), b"").unwrap();
        std::fs::write(tc_dir.join("modules.txt"), b"").unwrap();
        let tc = DependencySet::try_load(&tc_dir).unwrap();

        let store = dir.path().join("store");
        std::fs::create_dir_all(&store).unwrap();
        let header = crate::artifact::Header {
            module: "ModA".into(),
            origin: crate::artifact::Origin::Built,
            base: [0; 32],
            direct: Vec::new(),
        };
        let h = crate::kernel::recorded::store_for_test(&store, &header, &[], &[(crate::artifact::Section::Module, b"{}")]).unwrap();

        let set_dir = dir.path().join("sets").join("k");
        let head = tc_dir.join("head.jsonl");
        let layers = Some(Layers { toolchain: 0, base: 1 });
        let pairs = vec![("ModA".to_string(), h)];

        // Simulate A observing `!has_all_artifacts(&set_dir)` before `set_dir` exists.
        assert!(!DependencySet::has_all_artifacts(&set_dir));
        // Concurrent B publishes `set_dir` and acquires a shared reader lease.
        DependencySet::publish_or_repair_from_stores(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers).unwrap();
        let lease_b = crate::build::deps::acquire_reader_lease(&set_dir).expect("reader lease");
        let ino_b = std::fs::metadata(&set_dir).unwrap().ino();
        let art_path = crate::artifact::path(&set_dir.join("artifacts"), &h);
        let art_ino_b = std::fs::metadata(&art_path).unwrap().ino();

        // A resumes both via `publish_or_repair_from_stores` and directly in the post-miss cold
        // rename race (`publish_staged_cold`): B's published, leased directory must survive with
        // identical inode and files.
        DependencySet::publish_or_repair_from_stores(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers).unwrap();
        assert_eq!(std::fs::metadata(&set_dir).unwrap().ino(), ino_b);
        assert_eq!(std::fs::metadata(&art_path).unwrap().ino(), art_ino_b);
        DependencySet::publish_staged_cold(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers).unwrap();
        assert_eq!(std::fs::metadata(&set_dir).unwrap().ino(), ino_b);
        assert_eq!(std::fs::metadata(&art_path).unwrap().ino(), art_ino_b);

        // Now delete the artifact link while B holds its lease: repair restores the missing link
        // in place without retiring `set_dir`.
        std::fs::remove_file(&art_path).unwrap();
        assert!(!DependencySet::has_all_artifacts(&set_dir));
        DependencySet::publish_or_repair_from_stores(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers).unwrap();
        assert_eq!(std::fs::metadata(&set_dir).unwrap().ino(), ino_b);
        assert!(DependencySet::has_all_artifacts(&set_dir));

        // Corrupt `layers` while B holds its lease: cannot retire while leased, returns retryable
        // error without removing B's directory; once B releases its lease, repair rewrites it.
        std::fs::write(set_dir.join("layers"), "toolchain 0\nbase ").unwrap();
        assert!(!DependencySet::has_all_artifacts(&set_dir));
        let err = DependencySet::publish_or_repair_from_stores(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers)
            .expect_err("corrupt metadata under active reader lease must return retryable error");
        assert!(err.contains("in use by another reader"), "unexpected error: {err}");
        assert_eq!(std::fs::metadata(&set_dir).unwrap().ino(), ino_b);
        drop(lease_b);
        DependencySet::publish_or_repair_from_stores(&set_dir, &tc, &[store.as_path()], &pairs, &head, layers).unwrap();
        assert!(DependencySet::has_all_artifacts(&set_dir));
        assert!(DependencySet::try_load(&set_dir).is_ok());
    }
}
