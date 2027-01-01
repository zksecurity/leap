//! A Lake build plan, assembled from `LakeOptions meta` (leap/lean-meta/LakeOptions.lean) and parallel header scans:
//! the targets, and the workspace modules they take in import order, each with its source file, package, header and
//! effective options.
use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::path::{Path, PathBuf};

#[derive(Deserialize, Serialize, Clone)]
pub struct Plan {
    /// The workspace's root package.
    pub root: Option<String>,
    pub targets: Vec<Target>,
    pub modules: Vec<Module>,
    /// The environment Lake runs the workspace's programs in (`Workspace.augmentedEnvVars`): each variable with its
    /// value, or none to unset it.
    pub env: Vec<(String, Option<String>)>,
    /// The libraries of the planned modules that take more than their modules: targets they need built first (`needs`,
    /// `extraDepTargets`), libraries Lean loads for them (`dynlibs`) or objects their modules' native code links
    /// (`moreLinkObjs`, `moreLinkLibs`, `extern_lib`).
    pub natives: Vec<Natives>,
    /// Leap's own builds alone (`leap build --no-olean`): no module from stock's `.olean` of it, and of the user's cache
    /// no stand-in and nothing built over one.
    #[serde(default, rename = "leapOnly")]
    pub leap_only: bool,
    /// Reuse cached artifacts and convert existing up-to-date stock `.olean` files only (`leap build --olean-only`):
    /// modules without a cache hit or usable stock `.olean` are not elaborated from source.
    #[serde(default, rename = "oleanOnly")]
    pub olean_only: bool,
    /// Custom Lake `target` declarations requested directly (e.g. `leap build auditModules`).
    #[serde(default, rename = "customTargets")]
    pub custom_targets: Vec<CustomTarget>,
    /// The modules the requested targets build without their IR: module targets requested as `M:olean` or
    /// `M:elabArts`, library targets' `elabArts`, and `lake lean`'s file, whose setup alone Lake builds. Lake runs
    /// no `irArts` job for them unless a module it builds imports them.
    #[serde(default)]
    pub elab_only_targets: Vec<String>,
    /// What the planned modules' libraries need built before them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub needs: Vec<Needs>,
    /// Resolved native library mappings for this build invocation, embedded directly into a per-invocation plan file
    /// so child builds never race on a shared `natives.json` and `--olean-only` builds never panic when natives are
    /// absent or stale.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "nativeFiles")]
    pub native_files: Option<Vec<NativeFile>>,
    /// Lake's `ws.leanOptions` (`ws.root.leanOptions`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootLeanOptions")]
    pub root_lean_options: Option<Box<RawValue>>,
    /// Lake's `ws.leanArgs` (`ws.root.moreLeanArgs`) for files outside declared libraries (`lake lean`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "rootLeanArgs")]
    pub root_lean_args: Vec<String>,
    /// Lake's `ws.root.moreGlobalServerArgs` (passed by `lake serve` to `lean --server`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "moreGlobalServerArgs")]
    pub more_global_server_args: Vec<String>,
    /// Lake's `ws.serverOptions` (`ws.root.moreServerOptions`) for files outside declared libs.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "rootServerOptions")]
    pub root_server_options: Option<Box<RawValue>>,
    /// Materialized Git dependencies in Lake traversal order, including packages outside the target closure.
    #[serde(default, rename = "gitCheckouts", skip_serializing_if = "Vec::is_empty")]
    pub git_checkouts: Vec<(String, PathBuf)>,
    /// The modules that a script's build takes for the workspace's own, each with the package it is of: its settings and key name that one.
    #[serde(skip)]
    pub package_of: rustc_hash::FxHashMap<String, Option<String>>,
    /// What decides which shared libraries Lean loads for a module. None when it loads none that isn't made of Lean code for
    /// any module of the workspace.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_tables: Option<super::load_order::Tables>,
    /// Active Lean patch version (`leap/lean-meta/lean-patches.tsv`) selected by the parent process for this plan.
    #[serde(rename = "leanVersion")]
    pub lean_version: String,
    /// Workspace packages, libraries, and executable roots in Lake search order.
    #[serde(default, skip_serializing_if = "WorkspaceLayout::is_empty")]
    pub workspace: WorkspaceLayout,
    /// BLAKE3 digest of the serialized `plan.json` bytes this plan was loaded from or written to,
    /// valid as long as the external dependency modules (`m.package != self.root`) and their settings,
    /// imports, and `.olean` metadata are unchanged. `dep_memo_fast_key` folds the external-dependency
    /// count so added or dropped dependencies miss the fast key on their own; in-place edits to
    /// external modules rely on clearing `source_hash` and on the `LEAP_VERIFY_DEP_MEMO_KEY`
    /// cross-check in tests.
    #[serde(skip)]
    pub(crate) source_hash: Option<crate::artifact::Hash>,
}

/// Workspace packages, libraries, and executable roots in Lake search order (`ws.packages` forward,
/// each package's `leanLibs` / `leanExes` reversed), keyed by unique package `keyName`.
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceLayout {
    pub packages: Vec<WorkspacePkg>,
    pub libraries: Vec<WorkspaceLib>,
    pub exe_roots: Vec<WorkspaceExe>,
    /// Resolved explicit Lean plugin module names of the root package (`ws.root.plugins`).
    #[serde(default)]
    pub root_plugins: Vec<String>,
}

impl WorkspaceLayout {
    pub fn is_empty(&self) -> bool {
        self.packages.is_empty() && self.libraries.is_empty() && self.exe_roots.is_empty() && self.root_plugins.is_empty()
    }
}

/// A workspace package in `ws.packages` order, carrying its unique `keyName`, directory, `leanLibDir`, and `irDir`.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct WorkspacePkg {
    pub key_name: String,
    pub dir: PathBuf,
    pub lean_lib_dir: String,
    pub ir_dir: String,
}

/// A workspace library in `Workspace.findModule?` search order (packages forward, `pkg.leanLibs` reversed).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceLib {
    pub pkg_key_name: String,
    #[serde(default)]
    pub name: String,
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    pub globs: Vec<GlobMeta>,
    #[serde(default)]
    pub precompile_modules: bool,
    #[serde(default)]
    pub should_precompile: bool,
    pub should_precompile_imports: bool,
    #[serde(default)]
    pub is_plugin: bool,
    /// Resolved explicit plugin module names of this library (`lib.plugins`).
    #[serde(default)]
    pub plugins: Vec<String>,
}

/// A workspace executable root module in `Workspace.findTargetModule?` search order.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceExe {
    pub pkg_key_name: String,
    #[serde(default)]
    pub name: String,
    pub root: String,
    pub src_file: PathBuf,
    #[serde(default)]
    pub precompile_modules: bool,
    pub should_precompile_imports: bool,
    /// Resolved explicit plugin module names of this executable (`exe.plugins`).
    #[serde(default)]
    pub plugins: Vec<String>,
}

/// Module identified by [`WorkspaceLayout::find_module_by_src`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceModuleMatch {
    pub module: String,
    pub rel_file: String,
    pub pkg_key_name: String,
    pub lib_name: String,
    pub precompile_modules: bool,
    pub should_precompile_imports: bool,
    /// Its library's index in [`WorkspaceLayout::libraries`], which is the one in [`super::load_order::Tables::libraries`]; none for an
    /// executable's root.
    pub library: Option<usize>,
    pub explicit_plugins: Vec<String>,
}

/// One library's native code besides its modules', persisted in `.lake/leap/natives.json` and embedded in a build's plan.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeFile {
    #[serde(default)]
    pub package: String,
    #[serde(default)]
    pub library: String,
    pub modules: Vec<String>,
    /// The shared library of its `moreLinkObjs`.
    pub file: Option<PathBuf>,
    /// The shared libraries that it links or has Lean load, those of the package's `extern_lib`s linked by leap.
    pub foreign: super::load_order::ForeignLibraries,
    /// Content hash (BLAKE3 hex) of all `inputs` and of what `foreign` has in which order, empty when there is nothing of it.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub hash: String,
    /// What `file` and the `extern_lib`s are linked from, and the other shared libraries, with their file stamps, so stale mappings
    /// (a deleted `.so` or modified/removed `.o`/`.a`/`.so` inputs) are rejected.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub inputs: Vec<NativeInput>,
    /// The hash of Lake's trace of the library's extra inputs ([`NativeKey::inputs`]).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trace: Option<String>,
}

/// What a module's entries in the user's cache depend on besides its source, its settings and its imports' artifacts.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeKey {
    /// The fingerprint of the libraries of [`Plan::natives`] in the module's import closure, a part of its key.
    pub key: String,
    /// Lake's trace of what its own library takes besides its modules (`needs`, `extraDepTargets`, `dynlibs`), which
    /// Lake hashes into the trace of each of the library's modules. None when the library takes nothing, or when no
    /// job of Lake's told.
    pub inputs: Option<String>,
}

impl NativeKey {
    /// Whether a library in the module's import closure is not known to be up to date.
    pub fn is_unverified(&self) -> bool {
        self.key.starts_with("u:")
    }

    pub fn hash_into(&self, h: &mut blake3::Hasher) {
        for part in [Some(self.key.as_str()), self.inputs.as_deref()] {
            h.update(&part.map_or(u64::MAX, |p| p.len() as u64).to_le_bytes()).update(part.unwrap_or_default().as_bytes());
        }
    }
}

/// One link input of a [`NativeFile`] with its file stamp at link time.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NativeInput {
    pub path: PathBuf,
    pub len: u64,
    pub modified: i64,
    pub dev: u64,
    pub ino: u64,
    /// Whether a linked file holds a copy of it, as of an object, and a shared library isn't loaded from it.
    #[serde(default)]
    pub copied: bool,
}

impl NativeFile {
    /// The shared libraries that leap linked for it.
    fn linked(&self) -> impl Iterator<Item = &PathBuf> { self.file.iter().chain(self.foreign.extern_libs.iter().map(|lib| &lib.path)) }

    /// Whether this native mapping carries package/library identity, a content hash if it has anything, its linked shared libraries still
    /// exist on disk with recorded inputs, and every recorded input still exists with the same stamp.
    pub fn is_fresh(&self) -> bool {
        let links = self.file.is_some() || !self.foreign.is_empty();
        if self.package.is_empty() || self.library.is_empty() || links == self.hash.is_empty() { return false; }
        if self.linked().any(|file| self.inputs.is_empty() || !file.is_file()) { return false; }
        self.inputs.iter().all(|inp| {
            super::plan_cache::stamp(&inp.path)
                .is_some_and(|s| s.matches(inp.len, inp.modified, inp.dev, inp.ino))
        })
    }

    /// This library as it was linked last, whatever became since of the inputs it holds copies of: its inputs are the linked files
    /// and the shared libraries that are loaded with them. `None` when one of these is gone or not as it was.
    pub fn as_linked(&self) -> Option<NativeFile> {
        let mut inputs = self.linked().map(|file| {
            let (len, modified, dev, ino) = super::plan_cache::stamp(file).filter(|_| file.is_file())?.parts();
            Some(NativeInput { path: file.clone(), len, modified, dev, ino, copied: false })
        }).collect::<Option<Vec<_>>>()?;
        inputs.extend(self.inputs.iter().filter(|i| !i.copied).cloned());
        Some(NativeFile { inputs, ..self.clone() }).filter(NativeFile::is_fresh)
    }

    /// Whether this mapping's recorded link inputs have the exact ordered path list `expected`.
    pub fn matches_input_paths(&self, expected: &[PathBuf]) -> bool {
        self.inputs.len() == expected.len()
            && self.inputs.iter().zip(expected).all(|(inp, exp)| inp.path == *exp)
    }
}

/// Verified native libraries and derived per-module native cache keys resolved once for a build invocation.
#[derive(Default)]
pub struct ResolvedNatives {
    /// Where the plan has the order in which Lean loads libraries ([`Plan::load_tables`]).
    pub loads: Option<super::load_order::Loads>,
    pub unverified_modules: rustc_hash::FxHashSet<String>,
    pub fingerprints: std::collections::HashMap<String, NativeKey>,
}

/// A custom Lake `target` declaration ([`Plan::custom_targets`]).
#[derive(Deserialize, Serialize, Debug, Clone, PartialEq, Eq)]
pub struct CustomTarget {
    pub package: String,
    pub target: String,
}

/// Self-contained leaf package configuration for running `LakeOptions pkg-natives`
/// without loading unrelated workspace packages.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct StandaloneNativePkg {
    pub dir: PathBuf,
    pub rel_config_file: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub lake_opts: Vec<(String, String)>,
}

/// A library that takes more than its modules ([`Plan::natives`]), with its planned modules.
#[derive(Deserialize, Serialize, Clone)]
pub struct Natives {
    pub package: String,
    pub library: String,
    pub modules: Vec<String>,
    /// Whether Lean loads its native code for one of the plan's modules ([`super::load_order::Tables::linked`]).
    pub links: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub standalone: Option<StandaloneNativePkg>,
}

impl Natives {
    /// The library in the lines that LakeOptions' `nativeLibs` reads, which the results of its checks are kept by.
    pub fn spec(&self) -> String { native_spec(&self.package, &self.library, self.links) }
}

/// [`Natives::spec`].
pub fn native_spec(package: &str, library: &str, links: bool) -> String {
    format!("{package} {library} {}", if links { "links" } else { "inputs" })
}

/// A target as Lake's command line resolves its name.
#[derive(Deserialize, Serialize, Clone)]
pub struct Target {
    pub target: String,
    pub modules: Vec<String>,
    pub exe: Option<Exe>,
}

/// The Lean code of the workspace that a library, or an executable, needs built before its first module (`needs`,
/// `extraDepTargets`, its package's).
#[derive(Deserialize, Serialize, Clone)]
pub struct Needs {
    /// The modules of the plan that wait for it: the library's, or the executable's root.
    pub waiting: Vec<String>,
    /// The needed libraries and executables as `leap build` takes them, those of a group in one build. A plan has one module of a
    /// name, so executables with roots of the same name are in different groups.
    pub builds: Vec<Vec<String>>,
}

/// Native C-compilation specification of a workspace module (matching Lake's `Module.recBuildLeanCToOExport`
/// and `LakeOptions.executable` checks).
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct NativeCompileSpec {
    pub weak_leanc_args: Vec<String>,
    pub leanc_args: Vec<String>,
    pub backend_llvm: bool,
    pub custom_native_facet: Option<String>,
    pub has_link_inputs: bool,
    pub pkg_bootstrap: bool,
}

/// Native link specification of an executable target (matching `LakeOptions.executable` and
/// `Module.recComputeModuleLinkInfo`).
#[derive(Deserialize, Serialize, Clone, Debug, Default, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct ExeLinkSpec {
    pub support_interpreter: bool,
    pub shared_lean: bool,
    pub exe_only_link_args: Vec<String>,
    pub weak_link_args: Vec<String>,
    pub link_args: Vec<String>,
    pub has_extern_libs: bool,
    pub root_native: NativeCompileSpec,
}

/// An executable target: its root module and its file's path (relative to the workspace, as Lake writes it).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct Exe {
    pub root: String,
    pub file: PathBuf,
    pub link: Option<ExeLinkSpec>,
}

#[derive(Deserialize, Serialize, Clone)]
pub struct Module {
    pub name: String,
    pub file: PathBuf,
    pub package: Option<String>,
    /// Whether the module is a module of the module system (`module` in its header).
    pub module: bool,
    /// Its header's imports (Lean's `HeaderSyntax.imports`), the toolchain's included.
    pub imports: Vec<Import>,
    /// Whether `imports` are another's than its file's header's: a setup file's (`lean --setup`).
    #[serde(default, rename = "givenImports", skip_serializing_if = "is_false")]
    pub given_imports: bool,
    /// Whether a setup file makes it a module of the module system, whatever its file's header says.
    #[serde(default, rename = "givenModule", skip_serializing_if = "is_false")]
    pub given_module: bool,
    /// The modules of its library's plugins ([`PluginMeta::module`]), whose initializers run before its imports' do. The module does not
    /// import them.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub plugins: Vec<String>,
    pub settings: Box<RawValue>,
    pub precompile: bool,
    /// Lake-level warnings for this module (e.g. importing a `requiresModuleSystem` package without `module`).
    #[serde(default)]
    pub warnings: Vec<String>,
    /// Its `.olean` of stock's build, when Lake's build would take it as it is: the command line adds it to the plan
    /// (`cli`'s stock check) unless the build uses leap's own artifacts alone.
    #[serde(default)]
    pub olean: Option<PathBuf>,
    /// Lake's `mod.leanArgs` (`buildType.leanArgs ++ pkg.moreLeanArgs ++ lib.moreLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "leanArgs")]
    pub lean_args: Vec<String>,
    /// Lake's `mod.weakLeanArgs` (`pkg.weakLeanArgs ++ lib.weakLeanArgs`).
    #[serde(default, skip_serializing_if = "Vec::is_empty", rename = "weakLeanArgs")]
    pub weak_lean_args: Vec<String>,
    /// Lake's `mod.serverOptions` (`leanOptions ++ moreServerOptions`) when distinct from `settings`.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "serverOptions")]
    pub server_options: Option<Box<RawValue>>,
    /// Set on the target module of `leap lean` when `weakLeanArgs` `-D`s were stripped to match stock `lake lean`
    /// (`prepareLeanCommand` passes `mod.leanArgs` only), or on `rawLean` invocations: prevents reusing a
    /// `weakLeanArgs`-built / default stock `.olean` or polluting `dependency_set`.
    #[serde(default, skip_serializing_if = "std::ops::Not::not", rename = "skipStockOlean")]
    pub skip_stock_olean: bool,
    /// The `.olean` of stock's build that the module stands for as `lean` reads it, without Lake's word that it is up to date.
    /// The file's path is part of the module's cache key: no build of the workspace takes what was made of such a file, nor does
    /// one that reads another file.
    #[serde(default, skip_serializing_if = "Option::is_none", rename = "oleanAsIs")]
    pub olean_as_is: Option<PathBuf>,
    /// Whether this module's stock `.olean` may be read without a Lake `.trace` (only for
    /// `lean --setup`'s `LEAN_PATH` fallback; gone-source workspace modules and `take_oleans_as_is`
    /// keep requiring `.trace`).
    #[serde(default, skip_serializing_if = "is_false", rename = "untracedOlean")]
    pub untraced_olean: bool,
    /// Raw CLI `-D name=value` overrides passed to `leap lean` / `lake env lean` / `lean` for this module,
    /// in command-line order. Kept empty on normal plans; when non-empty, every entry is validated against
    /// Lean's option registry and hashed into [`Plan::settings`] so default and overridden cache keys stay disjoint.
    #[serde(default, rename = "cliDefines", skip_serializing_if = "Vec::is_empty")]
    pub cli_defines: Vec<(String, String)>,
    /// Whether this module is elaborated under raw `lean` / `lake env lean` semantics without Lake's
    /// `--setup` options, package, or precompile flag.
    #[serde(default, rename = "rawLean", skip_serializing_if = "is_false")]
    pub raw_lean: bool,
    /// Whether this module's settings match Lake's `Workspace.findModuleBySrc?` winner for `self.file`
    /// (i.e. a single-file `leap lean FILE` lookup can safely reuse this plan entry without mis-selecting
    /// an executable's or shadowed library's options).
    #[serde(default, rename = "bySrcOwner", skip_serializing_if = "is_false")]
    pub by_src_owner: bool,
    /// Native C-compilation specification for this module when linking a native executable directly.
    pub native: Option<NativeCompileSpec>,
}

fn is_false(b: &bool) -> bool {
    !*b
}

impl Module {
    /// Its library's plugins with their digests, none while `digests` has not those of one.
    pub(crate) fn plugin_digests(&self, digests: impl Fn(&str) -> Option<super::interface::ModuleDigests>) -> Option<Vec<(&str, super::interface::ModuleDigests)>> {
        self.plugins.iter().map(|p| Some((p.as_str(), digests(p)?))).collect()
    }

    /// The modules that are built before it: those it imports and its library's plugins.
    pub fn dependencies(&self) -> impl Iterator<Item = &str> {
        self.imports.iter().map(|i| i.module.as_str()).chain(self.plugins.iter().map(String::as_str))
    }

    /// Whether this module has an ad-hoc CLI invocation override (`rawLean`, `-D`, or stripped `weakLeanArgs`)
    /// that must stay isolated from default workspace builds, stock `.olean` reuse, and shared dependency sets.
    pub fn is_ad_hoc_override(&self) -> bool {
        self.raw_lean || !self.cli_defines.is_empty() || self.skip_stock_olean
    }
}

const PLAN_BIN_MAGIC: &[u8; 8] = b"LPBN0013";
const RUN_PLAN_BIN_MAGIC: &[u8; 8] = b"LPRN0013";

/// Extra metadata carried alongside a per-invocation run plan (`RUN_PLAN_BIN_MAGIC`) so trimmed workspace run plans
/// preserve precomputed native keys and precompiled dependency module names without shipping full dependency rows.
#[derive(Default)]
pub struct RunPlanMeta {
    pub native_keys: Option<std::collections::HashMap<String, NativeKey>>,
    pub precompiled_deps: Vec<String>,
}

#[derive(Deserialize, Serialize)]
struct StandaloneNativePkgBin {
    dir: PathBuf,
    rel_config_file: String,
    lake_opts: Vec<(String, String)>,
}

#[derive(Deserialize, Serialize)]
struct NativesBin {
    package: String,
    library: String,
    modules: Vec<String>,
    links: bool,
    standalone: Option<StandaloneNativePkgBin>,
}

#[derive(Deserialize, Serialize)]
struct NativeFileBin {
    package: String,
    library: String,
    modules: Vec<String>,
    file: Option<PathBuf>,
    foreign: super::load_order::ForeignLibraries,
    hash: String,
    inputs: Vec<NativeInput>,
    trace: Option<String>,
}

#[derive(Deserialize, Serialize)]
pub(crate) struct PlanBin {
    root: Option<String>,
    targets: Vec<Target>,
    modules: Vec<ModuleBin>,
    env: Vec<(String, Option<String>)>,
    natives: Vec<NativesBin>,
    leap_only: bool,
    olean_only: bool,
    custom_targets: Vec<CustomTarget>,
    #[serde(default)]
    elab_only_targets: Vec<String>,
    needs: Vec<Needs>,
    native_files: Option<Vec<NativeFileBin>>,
    root_lean_options: Option<String>,
    root_lean_args: Vec<String>,
    more_global_server_args: Vec<String>,
    root_server_options: Option<String>,
    git_checkouts: Vec<(String, PathBuf)>,
    lean_version: String,
    workspace: WorkspaceLayout,
    package_of: Vec<(String, Option<String>)>,
    load_tables: Option<super::load_order::Tables>,
}

#[derive(Deserialize, Serialize)]
struct ModuleBin {
    name: String,
    file: PathBuf,
    package: Option<String>,
    module: bool,
    imports: Vec<Import>,
    plugins: Vec<String>,
    settings: String,
    precompile: bool,
    warnings: Vec<String>,
    olean: Option<PathBuf>,
    lean_args: Vec<String>,
    weak_lean_args: Vec<String>,
    server_options: Option<String>,
    skip_stock_olean: bool,
    olean_as_is: Option<PathBuf>,
    untraced_olean: bool,
    cli_defines: Vec<(String, String)>,
    raw_lean: bool,
    by_src_owner: bool,
    given_imports: bool,
    given_module: bool,
    native: Option<NativeCompileSpec>,
}

impl PlanBin {
    pub(crate) fn from_plan(plan: &Plan) -> Self {
        PlanBin {
            root: plan.root.clone(),
            targets: plan.targets.clone(),
            modules: plan
                .modules
                .iter()
                .map(|m| ModuleBin {
                    name: m.name.clone(),
                    file: m.file.clone(),
                    package: m.package.clone(),
                    module: m.module,
                    imports: m.imports.clone(),
                    plugins: m.plugins.clone(),
                    settings: m.settings.get().to_owned(),
                    precompile: m.precompile,
                    warnings: m.warnings.clone(),
                    olean: m.olean.clone(),
                    lean_args: m.lean_args.clone(),
                    weak_lean_args: m.weak_lean_args.clone(),
                    server_options: m.server_options.as_ref().map(|r| r.get().to_owned()),
                    skip_stock_olean: m.skip_stock_olean,
                    olean_as_is: m.olean_as_is.clone(),
                    untraced_olean: m.untraced_olean,
                    cli_defines: m.cli_defines.clone(),
                    raw_lean: m.raw_lean,
                    by_src_owner: m.by_src_owner,
                    given_imports: m.given_imports,
                    given_module: m.given_module,
                    native: m.native.clone(),
                })
                .collect(),
            env: plan.env.clone(),
            natives: plan
                .natives
                .iter()
                .map(|n| NativesBin {
                    package: n.package.clone(),
                    library: n.library.clone(),
                    modules: n.modules.clone(),
                    links: n.links,
                    standalone: n.standalone.as_ref().map(|s| StandaloneNativePkgBin {
                        dir: s.dir.clone(),
                        rel_config_file: s.rel_config_file.clone(),
                        lake_opts: s.lake_opts.clone(),
                    }),
                })
                .collect(),
            leap_only: plan.leap_only,
            olean_only: plan.olean_only,
            custom_targets: plan.custom_targets.clone(),
            elab_only_targets: plan.elab_only_targets.clone(),
            needs: plan.needs.clone(),
            native_files: plan.native_files.as_ref().map(|rows| {
                rows.iter()
                    .map(|r| NativeFileBin {
                        package: r.package.clone(),
                        library: r.library.clone(),
                        modules: r.modules.clone(),
                        file: r.file.clone(),
                        foreign: r.foreign.clone(),
                        hash: r.hash.clone(),
                        inputs: r.inputs.clone(),
                        trace: r.trace.clone(),
                    })
                    .collect()
            }),
            root_lean_options: plan.root_lean_options.as_ref().map(|r| r.get().to_owned()),
            root_lean_args: plan.root_lean_args.clone(),
            more_global_server_args: plan.more_global_server_args.clone(),
            root_server_options: plan.root_server_options.as_ref().map(|r| r.get().to_owned()),
            git_checkouts: plan.git_checkouts.clone(),
            lean_version: plan.lean_version.clone(),
            workspace: plan.workspace.clone(),
            package_of: plan.package_of.iter().map(|(m, package)| (m.clone(), package.clone())).collect(),
            load_tables: plan.load_tables.clone(),
        }
    }

    pub(crate) fn into_plan(self) -> Result<Plan, serde_json::Error> {
        let mut modules = Vec::with_capacity(self.modules.len());
        for m in self.modules {
            let settings = RawValue::from_string(m.settings)?;
            let server_options = m.server_options.map(RawValue::from_string).transpose()?;
            modules.push(Module {
                name: m.name,
                file: m.file,
                package: m.package,
                module: m.module,
                imports: m.imports,
                plugins: m.plugins,
                settings,
                precompile: m.precompile,
                warnings: m.warnings,
                olean: m.olean,
                lean_args: m.lean_args,
                weak_lean_args: m.weak_lean_args,
                server_options,
                skip_stock_olean: m.skip_stock_olean,
                olean_as_is: m.olean_as_is,
                untraced_olean: m.untraced_olean,
                cli_defines: m.cli_defines,
                raw_lean: m.raw_lean,
                by_src_owner: m.by_src_owner,
                given_imports: m.given_imports,
                given_module: m.given_module,
                native: m.native,
            });
        }
        Ok(Plan {
            package_of: self.package_of.into_iter().collect(),
            load_tables: self.load_tables,
            root: self.root,
            targets: self.targets,
            modules,
            env: self.env,
            natives: self
                .natives
                .into_iter()
                .map(|n| Natives {
                    package: n.package,
                    library: n.library,
                    modules: n.modules,
                    links: n.links,
                    standalone: n.standalone.map(|s| StandaloneNativePkg {
                        dir: s.dir,
                        rel_config_file: s.rel_config_file,
                        lake_opts: s.lake_opts,
                    }),
                })
                .collect(),
            leap_only: self.leap_only,
            olean_only: self.olean_only,
            custom_targets: self.custom_targets,
            elab_only_targets: self.elab_only_targets,
            needs: self.needs,
            native_files: self.native_files.map(|rows| {
                rows.into_iter()
                    .map(|r| NativeFile {
                        package: r.package,
                        library: r.library,
                        modules: r.modules,
                        file: r.file,
                        foreign: r.foreign,
                        hash: r.hash,
                        inputs: r.inputs,
                        trace: r.trace,
                    })
                    .collect()
            }),
            root_lean_options: self.root_lean_options.map(RawValue::from_string).transpose()?,
            root_lean_args: self.root_lean_args,
            more_global_server_args: self.more_global_server_args,
            root_server_options: self.root_server_options.map(RawValue::from_string).transpose()?,
            git_checkouts: self.git_checkouts,
            lean_version: self.lean_version,
            workspace: self.workspace,
            source_hash: None,
        })
    }
}

/// Lean's `Import`.
#[derive(Deserialize, Serialize, Debug, Clone)]
#[serde(rename_all = "camelCase")]
pub struct Import {
    pub module: String,
    pub import_all: bool,
    pub is_exported: bool,
    pub is_meta: bool,
}

impl Import {
    /// The import's flags as `imports.txt` writes them: `p` public, `a` import all, `m` meta.
    pub fn flags(&self) -> &'static str {
        super::deps::import_flags_str(self.is_exported, self.import_all, self.is_meta)
    }
}

#[derive(Hash, PartialEq, Eq)]
pub(crate) struct SettingsMemoKey<'a> {
    raw_lean: bool,
    precompile: bool,
    sync_root: bool,
    package: Option<&'a str>,
    settings: &'a str,
    weak_lean_args: &'a [String],
    lean_args: &'a [String],
    cli_defines: &'a [(String, String)],
    olean_as_is: Option<&'a Path>,
}

impl Plan {
    /// Match each library in [`Plan::natives`] against `rows`, keeping only fresh rows whose `(package, library)`
    /// matches and whose linked `.so`, content hash, and input stamps still hold. Each returned [`NativeFile`] carries
    /// the current plan's `modules` list rather than any stale module list from an earlier build.
    pub fn match_native_rows(&self, rows: &[NativeFile]) -> (Vec<NativeFile>, rustc_hash::FxHashSet<(String, String)>) {
        let mut matched = Vec::new();
        let mut verified = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if let Some(row) = rows.iter().find(|r| r.package == n.package && r.library == n.library && r.is_fresh()) {
                verified.insert((n.package.clone(), n.library.clone()));
                matched.push(NativeFile { modules: n.modules.clone(), ..row.clone() });
            }
        }
        (matched, verified)
    }

    /// Modules belonging to any library in [`Plan::natives`] whose `(package, library)` is not in `verified`.
    /// Excluding these from `precompiled` when natives have not been built prevents `dlopen(RTLD_NOW)` from aborting
    /// on unresolved native C symbols under `--olean-only` / LSP `dependencyBuildMode: "never"`.
    pub fn unverified_native_modules(&self, verified: &rustc_hash::FxHashSet<(String, String)>) -> rustc_hash::FxHashSet<String> {
        let mut out = rustc_hash::FxHashSet::default();
        for n in &self.natives {
            if !verified.contains(&(n.package.clone(), n.library.clone())) {
                for m in &n.modules {
                    out.insert(m.clone());
                }
            }
        }
        out
    }

    /// Per-module native key: its transitive fingerprint for `UserCache::module_key_with_natives`, and its own library's extra inputs. A module whose transitive
    /// import closure (including itself) touches no library in [`Plan::natives`] is omitted (pure-Lean modules keep
    /// their exact base `UserCache::module_key`). Modules reaching any native library get a deterministic BLAKE3 hex
    /// over every reachable `(package, library, state)` where `state` is `"hash:<hex>"`, `"none"`, or `"unverified"`.
    pub fn native_fingerprints(
        &self,
        rows: &[NativeFile],
        verified: &rustc_hash::FxHashSet<(String, String)>,
    ) -> std::collections::HashMap<String, NativeKey> {
        if self.natives.is_empty() || self.modules.is_empty() {
            return Default::default();
        }
        let mut row_map: rustc_hash::FxHashMap<(&str, &str), &NativeFile> = Default::default();
        for r in rows {
            row_map.insert((r.package.as_str(), r.library.as_str()), r);
        }
        let mut unique_libs: Vec<(&str, &str)> = self
            .natives
            .iter()
            .map(|n| (n.package.as_str(), n.library.as_str()))
            .collect();
        unique_libs.sort_unstable();
        unique_libs.dedup();

        let lib_index: rustc_hash::FxHashMap<(&str, &str), usize> = unique_libs
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        let lib_states: Vec<(&str, &str, String, bool)> = unique_libs
            .iter()
            .map(|&(pkg, lib)| {
                let is_verified = verified.contains(&(pkg.to_owned(), lib.to_owned()));
                let (state, unverified) = if is_verified {
                    match row_map.get(&(pkg, lib)) {
                        Some(r) if !r.hash.is_empty() => (format!("hash:{}", r.hash), false),
                        Some(_) => (String::from("none"), false),
                        None => (String::from("unverified"), true),
                    }
                } else {
                    (String::from("unverified"), true)
                };
                (pkg, lib, state, unverified)
            })
            .collect();

        let own_inputs: rustc_hash::FxHashMap<&str, &str> = self.natives.iter()
            .filter(|n| verified.contains(&(n.package.clone(), n.library.clone())))
            .filter_map(|n| Some((n, row_map.get(&(n.package.as_str(), n.library.as_str()))?.trace.as_deref()?)))
            .flat_map(|(n, trace)| n.modules.iter().map(move |m| (m.as_str(), trace)))
            .collect();

        let n_mods = self.modules.len();
        let words = unique_libs.len().div_ceil(64);
        let mod_idx: rustc_hash::FxHashMap<&str, usize> = self
            .modules
            .iter()
            .enumerate()
            .map(|(i, m)| (m.name.as_str(), i))
            .collect();
        let mut bits = vec![0u64; n_mods * words];
        for n in &self.natives {
            let bit = lib_index[&(n.package.as_str(), n.library.as_str())];
            let (w, mask) = (bit / 64, 1u64 << (bit % 64));
            for m in &n.modules {
                if let Some(&idx) = mod_idx.get(m.as_str()) {
                    bits[idx * words + w] |= mask;
                }
            }
        }

        // Single iterative post-order DFS over the module graph: O(V + E * ceil(N/64)), handling diamonds,
        // arbitrary module orders, and defensive cycles without quadratic per-module traversals.
        let mut state = vec![0u8; n_mods]; // 0 = unvisited, 1 = on stack, 2 = done
        let mut stack: Vec<(usize, usize)> = Vec::new();
        for start in 0..n_mods {
            if state[start] != 0 {
                continue;
            }
            state[start] = 1;
            stack.push((start, 0));
            while let Some((u, edge)) = stack.last_mut() {
                let u_idx = *u;
                if let Some(imp_name) = self.modules[u_idx].dependencies().nth(*edge) {
                    *edge += 1;
                    if let Some(&v) = mod_idx.get(imp_name) {
                        if state[v] == 0 {
                            state[v] = 1;
                            stack.push((v, 0));
                        } else if state[v] == 2 {
                            let (dst, src) = (u_idx * words, v * words);
                            for w in 0..words {
                                bits[dst + w] |= bits[src + w];
                            }
                        }
                    }
                } else {
                    state[u_idx] = 2;
                    stack.pop();
                    if let Some(&(parent, _)) = stack.last() {
                        let (dst, src) = (parent * words, u_idx * words);
                        for w in 0..words {
                            bits[dst + w] |= bits[src + w];
                        }
                    }
                }
            }
        }

        // What Lean loads for a module reaches libraries that it doesn't import ([`super::load_order`]).
        let listed = self.load_tables.as_ref().map(|tables| {
            let native: Vec<Option<usize>> = tables.libraries.iter()
                .map(|l| lib_index.get(&(l.package.as_str(), l.name.as_str())).copied()).collect();
            let sets: rustc_hash::FxHashMap<&str, (super::load_order::LibrarySet, usize)> =
                tables.modules.iter().zip(tables.listed()).map(|(m, set)| (m.name.as_str(), (set, m.library))).collect();
            let order: Vec<std::cell::OnceCell<String>> = vec![Default::default(); tables.libraries.len()];
            (tables, native, order, sets)
        });
        if let Some((_, native, _, sets)) = &listed {
            for (idx, m) in self.modules.iter().enumerate() {
                let Some((set, _)) = sets.get(m.name.as_str()) else { continue };
                for bit in set.iter().filter_map(|l| native[l]) { bits[idx * words + bit / 64] |= 1 << (bit % 64); }
            }
        }

        // Memoize hashes by exact bitset so long chains sharing the same native closure hash once.
        let mut hash_cache: rustc_hash::FxHashMap<(&[u64], Option<&(super::load_order::LibrarySet, usize)>), String> = Default::default();
        let mut out = std::collections::HashMap::new();
        for (idx, m) in self.modules.iter().enumerate() {
            let slice = &bits[idx * words..(idx + 1) * words];
            if slice.iter().all(|&w| w == 0) {
                continue;
            }
            let list = listed.as_ref().and_then(|(.., sets)| sets.get(m.name.as_str()));
            let fp = hash_cache
                .entry((slice, list))
                .or_insert_with(|| {
                    let mut h = blake3::Hasher::new_derive_key("leap module natives v2");
                    let mut any_unverified = false;
                    for (w_idx, &word) in slice.iter().enumerate() {
                        let mut rem = word;
                        while rem != 0 {
                            let tz = rem.trailing_zeros() as usize;
                            let bit = w_idx * 64 + tz;
                            let (pkg, lib, ref st, unv) = lib_states[bit];
                            if unv {
                                any_unverified = true;
                            }
                            for part in [pkg.as_bytes(), lib.as_bytes(), st.as_bytes()] {
                                h.update(&(part.len() as u64).to_le_bytes());
                                h.update(part);
                            }
                            rem &= rem - 1;
                        }
                    }
                    // Which of them is loaded first decides which one's function is called: by what its own library asks for and by what the listed are.
                    if let Some(((tables, _, order, _), (set, own))) = listed.as_ref().zip(list) {
                        for l in std::iter::once(*own).chain(set.iter()) {
                            let order = order[l].get_or_init(|| tables.order_text(l));
                            h.update(&(order.len() as u64).to_le_bytes()).update(order.as_bytes());
                        }
                    }
                    let prefix = if any_unverified { "u:" } else { "v:" };
                    format!("{prefix}{}", h.finalize().to_hex())
                })
                .clone();
            out.insert(m.name.clone(), NativeKey { key: fp, inputs: own_inputs.get(m.name.as_str()).map(|&t| t.to_owned()) });
        }
        out
    }

    /// Resolve and verify this plan's native libraries once for a child build at `path`.
    /// Under [`Plan::olean_only`], missing or stale native mappings never panic and their libraries' modules are
    /// reported in [`ResolvedNatives::unverified_modules`]. In normal mode (`!olean_only`), any missing or stale
    /// native mapping fails closed instead of silently dropping native files while leaving `precompile` enabled.
    pub fn resolve_natives_for_run(&self, path: &Path) -> ResolvedNatives {
        self.resolve_natives_for_run_with(path, None)
    }

    pub fn resolve_natives_for_run_with(
        &self,
        path: &Path,
        precomputed_fingerprints: Option<std::collections::HashMap<String, NativeKey>>,
    ) -> ResolvedNatives {
        if self.natives.is_empty() {
            return ResolvedNatives::default();
        }
        let source_rows: Option<Vec<NativeFile>> = if let Some(ref rows) = self.native_files {
            Some(rows.clone())
        } else {
            let file = path.with_file_name("natives.json");
            if self.olean_only {
                std::fs::read_to_string(&file).ok().and_then(|t| serde_json::from_str(&t).ok())
            } else {
                let text = std::fs::read_to_string(&file)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                let rows: Vec<NativeFile> = serde_json::from_str(&text)
                    .unwrap_or_else(|e| panic!("{}: {e}", file.display()));
                Some(rows)
            }
        };
        let (matched, verified) = match source_rows {
            Some(ref rows) => self.match_native_rows(rows),
            None => (Vec::new(), Default::default()),
        };
        let unverified_modules = self.unverified_native_modules(&verified);
        if !self.olean_only && !unverified_modules.is_empty() {
            let missing: Vec<String> = self
                .natives
                .iter()
                .filter(|n| !verified.contains(&(n.package.clone(), n.library.clone())))
                .map(|n| format!("{} {}", n.package, n.library))
                .collect();
            panic!(
                "{}: missing or stale native library mapping(s) in normal build: {}",
                path.display(),
                missing.join(", ")
            );
        }
        let fingerprints = precomputed_fingerprints
            .unwrap_or_else(|| self.native_fingerprints(&matched, &verified));
        let loads = self.load_tables.as_ref().map(|tables| super::load_order::Loads::new(super::load_order::LoadInputs { tables: tables.clone(), natives: matched }));
        ResolvedNatives { loads, unverified_modules, fingerprints }
    }

    pub fn load(path: &Path) -> Plan {
        Self::load_for_run(path).0
    }

    /// Load a build plan file (per-invocation run plan with optional precomputed native keys and trimmed
    /// precompiled dependency names, binary plan, or JSON plan), applying its `leanVersion` when set.
    pub fn load_for_run(path: &Path) -> (Plan, RunPlanMeta) {
        let text = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let (plan, meta) = if let Some(decoded) = Self::from_run_bin(&text) {
            decoded
        } else if let Some(plan) = Self::from_bin(&text) {
            (plan, RunPlanMeta::default())
        } else {
            let plan = serde_json::from_slice(&text).unwrap_or_else(|e| panic!("{}: a Lake build plan: {e}", path.display()));
            (plan, RunPlanMeta::default())
        };
        lean_rt::patches::set_active_version(&plan.lean_version)
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        (plan, meta)
    }

    /// Names of all precompiled modules in this plan, including any omitted from a trimmed run plan (`extra`).
    pub fn precompiled_modules(&self, extra: &[String]) -> Vec<String> {
        self.modules
            .iter()
            .filter(|m| m.precompile)
            .map(|m| m.name.clone())
            .chain(extra.iter().cloned())
            .collect()
    }

    /// Encode this plan in a compact binary format (`PLAN_BIN_MAGIC`) for fast internal cache and daemon IPC reads.
    pub fn to_bin(&self) -> Vec<u8> {
        let bin = PlanBin::from_plan(self);
        let body = bincode::serialize(&bin).expect("serialize binary build plan");
        let mut out = Vec::with_capacity(PLAN_BIN_MAGIC.len() + body.len());
        out.extend_from_slice(PLAN_BIN_MAGIC);
        out.extend_from_slice(&body);
        out
    }

    /// Encode a per-invocation run plan (`RUN_PLAN_BIN_MAGIC`), optionally carrying precomputed transitive native
    /// fingerprints for the kept modules and the names of precompiled dependency modules omitted by trimming.
    pub fn to_run_bin(
        &self,
        native_keys: Option<&std::collections::HashMap<String, NativeKey>>,
        precompiled_deps: &[String],
    ) -> Vec<u8> {
        let bin = PlanBin::from_plan(self);
        let keys: Option<Vec<(String, NativeKey)>> = native_keys.map(|m| {
            m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
        });
        let body = bincode::serialize(&(bin, keys, precompiled_deps)).expect("serialize binary run plan");
        let mut out = Vec::with_capacity(RUN_PLAN_BIN_MAGIC.len() + body.len());
        out.extend_from_slice(RUN_PLAN_BIN_MAGIC);
        out.extend_from_slice(&body);
        out
    }

    /// Decode a plan previously encoded by [`Plan::to_bin`], returning `None` if `bytes` is not in that format.
    pub fn from_bin(bytes: &[u8]) -> Option<Plan> {
        let body = bytes.strip_prefix(PLAN_BIN_MAGIC)?;
        let bin: PlanBin = bincode::deserialize(body).ok()?;
        bin.into_plan().ok()
    }

    /// Decode a per-invocation run plan previously encoded by [`Plan::to_run_bin`].
    pub fn from_run_bin(bytes: &[u8]) -> Option<(Plan, RunPlanMeta)> {
        let body = bytes.strip_prefix(RUN_PLAN_BIN_MAGIC)?;
        let (bin, keys, precompiled_deps): (PlanBin, Option<Vec<(String, NativeKey)>>, Vec<String>) =
            bincode::deserialize(body).ok()?;
        let plan = bin.into_plan().ok()?;
        let native_keys = keys.map(|v| v.into_iter().collect());
        Some((plan, RunPlanMeta { native_keys, precompiled_deps }))
    }

    /// The directories of the workspace's `.olean` files, where `lean` finds them under `lake env`.
    pub(crate) fn search_path(&self) -> Vec<String> {
        lean_path(&self.env)
    }

    /// The modules of the workspace's other packages in plan order (without canonical topological sorting),
    /// excluding any module with ad-hoc CLI overrides (`rawLean` or `-D`) and anything transitively importing one.
    pub(crate) fn dependencies_unordered(&self) -> Vec<&Module> {
        if !self.modules.iter().any(|m| m.is_ad_hoc_override()) {
            self.modules.iter().filter(|m| m.package != self.root).collect()
        } else {
            let mut tainted: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
            for m in &self.modules {
                if m.is_ad_hoc_override() || m.dependencies().any(|d| tainted.contains(d)) {
                    tainted.insert(m.name.as_str());
                }
            }
            self.modules
                .iter()
                .filter(|m| m.package != self.root && !tainted.contains(m.name.as_str()))
                .collect()
        }
    }

    /// The names of the plan's modules that are not among its dependencies ([`Plan::dependencies`]): the root package's, and
    /// another package's with overrides of the command line.
    pub fn not_dependencies(&self) -> rustc_hash::FxHashSet<&str> {
        let dependencies: rustc_hash::FxHashSet<&str> = self.dependencies_unordered().iter().map(|m| m.name.as_str()).collect();
        self.modules.iter().map(|m| m.name.as_str()).filter(|m| !dependencies.contains(m)).collect()
    }

    /// The modules of the workspace's other packages in canonical topological order, excluding any module with
    /// ad-hoc CLI overrides (`rawLean` or `-D`) and anything transitively importing one, so overridden
    /// targets under `.lake/packages` never enter or pollute the shared dependency set and sibling targets
    /// sharing the same dependency closure produce identical `dependency-set.json` memos.
    pub fn dependencies(&self) -> Vec<&Module> {
        canonical(self.dependencies_unordered())
    }

    /// The dependency modules `roots` and those they import, transitively, as [`Plan::dependencies`] has them, in its
    /// order of those alone: the dependencies of a workspace whose own modules import `roots`. None when a root is not one
    /// of the plan's dependency modules.
    pub fn closure(&self, roots: &[String]) -> Option<Vec<&Module>> {
        let deps = self.dependencies();
        let by_name: rustc_hash::FxHashMap<&str, &Module> = deps.iter().map(|m| (m.name.as_str(), *m)).collect();
        let mut todo = roots.iter().map(|r| by_name.get(r.as_str()).copied()).collect::<Option<Vec<_>>>()?;
        let mut seen: rustc_hash::FxHashSet<&str> = rustc_hash::FxHashSet::default();
        let mut closure = Vec::new();
        while let Some(m) = todo.pop() {
            if !seen.insert(m.name.as_str()) { continue; }
            closure.push(m);
            todo.extend(m.dependencies().filter_map(|d| by_name.get(d).copied()));
        }
        Some(canonical(closure))
    }

    /// Compute a single module's Lake settings JSON row (matching [`Self::settings`]), memoized by its
    /// effective settings tuple in `memo` so workspaces with thousands of modules sharing package defaults
    /// build each distinct JSON row once.
    fn module_settings_raw<'a, 'b>(
        &'a self,
        m: &'a Module,
        sync: &rustc_hash::FxHashSet<&str>,
        memo: &'b mut rustc_hash::FxHashMap<SettingsMemoKey<'a>, Box<RawValue>>,
    ) -> &'b RawValue {
        let package = self.package_of.get(&m.name).unwrap_or(&m.package);
        let sync_root = !m.raw_lean && *package == self.root && sync.contains(m.name.as_str());
        let key = SettingsMemoKey {
            raw_lean: m.raw_lean,
            precompile: m.precompile,
            sync_root,
            package: package.as_deref(),
            settings: m.settings.get(),
            weak_lean_args: m.weak_lean_args.as_slice(),
            lean_args: m.lean_args.as_slice(),
            cli_defines: m.cli_defines.as_slice(),
            olean_as_is: m.olean_as_is.as_deref(),
        };
        memo.entry(key).or_insert_with(|| {
            let row = if m.raw_lean {
                let val = if m.cli_defines.is_empty() {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                    })
                } else {
                    serde_json::json!({
                        "settings": [],
                        "package": serde_json::Value::Null,
                        "precompile": false,
                        "rawLean": true,
                        "cliDefines": &m.cli_defines,
                    })
                };
                RawValue::from_string(val.to_string()).expect("a module's settings")
            } else {
                let defines = if m.weak_lean_args.is_empty() && m.lean_args.is_empty() {
                    Ok(m.cli_defines.clone())
                } else {
                    let mut combined = Vec::with_capacity(m.weak_lean_args.len() + m.lean_args.len());
                    combined.extend_from_slice(&m.weak_lean_args);
                    combined.extend_from_slice(&m.lean_args);
                    extract_lean_arg_defines(&combined, true).map(|mut defs| {
                        defs.extend(m.cli_defines.iter().cloned());
                        defs
                    })
                };
                let row = settings_row_json(&m.settings, package.as_deref(), m.precompile, defines);
                if m.lean_args.is_empty() { row } else { with_lean_args(&row, &m.lean_args) }
            };
            let row = if sync_root { synchronous(Some(&row)) } else { row };
            match &m.olean_as_is { Some(olean) => as_is(&row, olean), None => row }
        })
    }

    /// The modules that the heartbeat report's synchronous pass is asked for, none in another build. What they import is
    /// the normal build's, as on stock's side of the report: a module elaborated synchronously can export more than in a
    /// normal build, and then two of them can clash in an importer (`… already contains … from …`).
    fn synchronous_modules(&self) -> rustc_hash::FxHashSet<&str> {
        if !synchronous_pass() { return Default::default(); }
        self.targets.iter().flat_map(|t| &t.modules).map(String::as_str).collect()
    }

    /// Visit each module in `modules` with its computed Lake settings JSON string without building a
    /// per-module `HashMap<String, Box<RawValue>>`, memoizing identical settings tuples across modules.
    pub(crate) fn for_each_settings<'a>(&'a self, modules: &[&'a Module], mut visit: impl FnMut(&'a Module, &str)) {
        let sync = self.synchronous_modules();
        let mut memo: rustc_hash::FxHashMap<SettingsMemoKey<'a>, Box<RawValue>> = Default::default();
        for &m in modules {
            let row = self.module_settings_raw(m, &sync, &mut memo);
            visit(m, row.get());
        }
    }

    /// Each module's Lake settings, as the meta layer reads a module's (`lean_meta::begin_module`): its options, its
    /// package, whether Lake precompiles it, and any `-D` defines extracted from `mod.weakLeanArgs ++ mod.leanArgs`
    /// (`Lake/Build/Module.lean:1107`); in the heartbeat report's synchronous pass ([`synchronous`]) those of the
    /// root package's that it is asked for with `Elab.async` false.
    pub fn settings(&self) -> std::collections::HashMap<String, Box<RawValue>> {
        self.settings_filtered(|_| true)
    }

    /// Like [`Plan::settings`], restricted to modules matching `keep` so builds with large
    /// already-built dependency sets skip JSON-encoding settings for modules they will never build.
    pub fn settings_for(&self, names: &rustc_hash::FxHashSet<&str>) -> std::collections::HashMap<String, Box<RawValue>> {
        self.settings_filtered(|m| names.contains(m.name.as_str()))
    }

    fn settings_filtered(&self, mut keep: impl FnMut(&Module) -> bool) -> std::collections::HashMap<String, Box<RawValue>> {
        let sync = self.synchronous_modules();
        let mut memo: rustc_hash::FxHashMap<SettingsMemoKey<'_>, Box<RawValue>> = Default::default();
        self.modules.iter().filter(|m| keep(m)).map(|m| {
            let row = self.module_settings_raw(m, &sync, &mut memo).to_owned();
            (m.name.clone(), row)
        }).collect()
    }

    /// Effective language-server settings for a declared module (`setupEditedModule` + `Lake/CLI/Serve.lean:95`):
    /// `mod.serverOptions` (`leanOptions ++ moreServerOptions`) merged over `ws.root.moreGlobalServerArgs` `-D`s,
    /// without `mod.leanArgs` or `mod.weakLeanArgs`.
    pub fn server_settings(&self, module: &str) -> Option<Box<RawValue>> {
        let m = self.modules.iter().find(|m| m.name == module)?;
        let opts = m.server_options.as_deref().unwrap_or(&m.settings);
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        Some(settings_row_json(opts, m.package.as_deref(), m.precompile, defines))
    }

    /// Effective language-server settings for a workspace file outside declared libraries (`setupExternalModule` +
    /// `Lake/CLI/Serve.lean:95`): `ws.serverOptions` merged over `ws.root.moreGlobalServerArgs` `-D`s.
    pub fn external_server_settings(&self) -> Option<Box<RawValue>> {
        let defines = extract_lean_arg_defines(&self.more_global_server_args, false);
        let has_defines = !matches!(&defines, Ok(v) if v.is_empty());
        let has_opts = self.root_server_options.as_deref().is_some_and(|raw| raw.get() != "[]");
        if !has_defines && !has_opts {
            return None;
        }
        let empty = RawValue::from_string("[]".to_owned()).expect("empty JSON array");
        let opts = self.root_server_options.as_deref().unwrap_or(&empty);
        Some(settings_row_json(opts, None, false, defines))
    }

    /// Keep of the native parts those that the plan's modules need, which some modules left.
    pub fn keep_natives(&mut self) {
        let planned: rustc_hash::FxHashSet<&str> = self.modules.iter().map(|m| m.name.as_str()).collect();
        for n in &mut self.natives { n.modules.retain(|m| planned.contains(m.as_str())); }
        if !self.natives.is_empty() { link_natives(&mut self.natives, self.load_tables.as_ref(), &planned); }
        self.natives.retain(|n| n.links || !n.modules.is_empty());
    }

    /// Keep of the native parts those that the dependency packages' modules need.
    pub fn keep_dependency_natives(&mut self) {
        let modules: rustc_hash::FxHashSet<String> = self.dependencies_unordered().into_iter().map(|m| m.name.clone()).collect();
        let names: rustc_hash::FxHashSet<&str> = modules.iter().map(String::as_str).collect();
        let linked = self.load_tables.as_ref().map(|tables| tables.linked_names(&names)).unwrap_or_default();
        self.natives.retain(|n| n.modules.iter().any(|m| modules.contains(m)) || linked.contains(&(n.package.as_str(), n.library.as_str())));
    }

    /// Add the native parts of another plan of the same workspace.
    pub fn merge_natives(&mut self, natives: Vec<Natives>, load_tables: Option<super::load_order::Tables>) {
        for other in natives {
            let Some(n) = self.natives.iter_mut().find(|n| n.package == other.package && n.library == other.library) else {
                self.natives.push(other);
                continue;
            };
            n.links |= other.links;
            for m in other.modules { if !n.modules.contains(&m) { n.modules.push(m); } }
        }
        match (&mut self.load_tables, load_tables) {
            (Some(tables), Some(other)) => tables.merge(other),
            (tables, other) => if tables.is_none() { *tables = other },
        }
    }

    /// Have the native parts of a file that imports `imports` too: one of the workspace's modules, `name`, whose library is `library` in the
    /// workspace's order, or one of no library.
    pub fn add_file_natives(&mut self, name: &str, library: Option<usize>, imports: &[String]) {
        let Some(tables) = &mut self.load_tables else { return };
        tables.set_imports(name, library, imports);
        if let Some(own) = library.map(|l| &tables.libraries[l]).filter(|own| own.natives) {
            match self.natives.iter_mut().find(|n| n.package == own.package && n.library == own.name) {
                Some(n) if n.modules.iter().any(|m| m == name) => {}
                Some(n) => n.modules.push(name.to_owned()),
                None => self.natives.push(Natives {
                    package: own.package.clone(), library: own.name.clone(), modules: vec![name.to_owned()], links: false, standalone: None,
                }),
            }
        }
        let planned: rustc_hash::FxHashSet<&str> = self.modules.iter().map(|m| m.name.as_str()).chain([name]).collect();
        link_natives(&mut self.natives, self.load_tables.as_ref(), &planned);
    }

    /// Let the plan's module `module`, which no other one of it imports, be one of the root package by the name `name`, with none of the native
    /// libraries of its own.
    pub fn rename_as_own(&mut self, module: &str, name: &str) {
        let root = self.root.clone();
        let m = self.modules.iter_mut().find(|m| m.name == module).expect("a module of the plan");
        let was_dep = m.package != root;
        m.name = name.to_owned();
        m.package = root;
        self.keep_natives();
        for m in self.targets.iter_mut().flat_map(|t| &mut t.modules).filter(|m| *m == module) { *m = name.to_owned(); }
        if was_dep { self.source_hash = None; }
    }

    /// Match stock `lake lean` (`Lake/Build/Module.lean:1733`, `prepareLeanCommand`) for the target module: pass
    /// `mod.leanArgs` without `mod.weakLeanArgs` (while keeping `weakLeanArgs` on imported dependencies).
    /// Returns whether the module is then not the one that a build makes: when `weakLeanArgs` contained `-D` options (or a malformed
    /// `-D`), or in a dependency, whose builds are shared and taken as they are, though the file is checked with Lake's variables in its
    /// environment. `skip_stock_olean` is set on it so that it is elaborated rather than taken from a build.
    pub fn strip_target_weak_lean_args(&mut self, module: &str) -> bool {
        let Some(m) = self.modules.iter_mut().find(|m| m.name == module) else {
            return false;
        };
        let had_defines = !matches!(extract_lean_arg_defines(&m.weak_lean_args, true), Ok(ref v) if v.is_empty());
        let is_dep = m.package != self.root;
        let is_apart = had_defines || is_dep;
        if is_dep { self.source_hash = None; }
        m.weak_lean_args.clear();
        m.skip_stock_olean |= is_apart;
        is_apart
    }
}

/// Extract `-D name=value` defines from a Lean CLI argv list (`moreLeanArgs`, `weakLeanArgs`, `moreGlobalServerArgs`)
/// following Lean 4.36's `getopt_long` flag arities (`Lean/Shell.lean`):
/// - Handles `-Dname=val`, `-D` + `name=val`, and clustered short options like `-qDname=val`.
/// - Skips required arguments of other Lean flags (`-R`, `-o`, `-j`, `--root`, etc.) so `-R -Dfoo=bar` is not misparsed.
/// - Stops scanning at `--`.
/// - Reports stock's `"invalid -D parameter, argument must contain '='"` on `-D` without `=` (and on a trailing `-D`
///   when `trailing_missing_eq` is true, as `compileLeanModule` / `prepareLeanCommand` follow `args` with `<leanFile>`;
///   or `"argument missing for option '-D'"` when `trailing_missing_eq` is false, as in `lake serve`).
pub fn extract_lean_arg_defines(args: &[String], trailing_missing_eq: bool) -> Result<Vec<(String, String)>, String> {
    const MISSING_EQ: &str = "invalid -D parameter, argument must contain '='";
    const MISSING_ARG: &str = "argument missing for option '-D'";
    fn takes_long_arg(flag: &str) -> bool {
        matches!(
            flag,
            "--root"
                | "--o"
                | "--i"
                | "--c"
                | "--bc"
                | "--trust"
                | "--memory"
                | "--timeout"
                | "--threads"
                | "--tstack"
                | "--plugin"
                | "--load-dynlib"
                | "--setup"
                | "--error"
                | "--debug"
                | "--incr-save"
                | "--incr-load"
                | "--incr-header-save"
        )
    }
    fn is_no_arg_short(c: char) -> bool {
        matches!(c, 'h' | 'v' | 'V' | 'g' | 'q' | 'd' | 'O' | 'N' | 'J' | 'a' | 'x' | 'L' | 'S' | 'W' | 'P' | 'e')
    }
    fn is_other_arg_short(c: char) -> bool {
        matches!(c, 'R' | 'o' | 'i' | 'c' | 'b' | 't' | 'M' | 'T' | 'j' | 's' | 'p' | 'l' | 'u' | 'E' | 'B' | 'Y' | 'Z' | 'H')
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if let Some(rest) = arg.strip_prefix("--") {
            if !rest.contains('=') && takes_long_arg(arg) {
                i += 1;
            }
            i += 1;
            continue;
        }
        if let Some(shorts) = arg.strip_prefix('-')
            && !shorts.is_empty()
        {
            let mut chars = shorts.char_indices();
            while let Some((pos, c)) = chars.next() {
                if c == 'D' {
                    let tail = &shorts[pos + c.len_utf8()..];
                    let raw = if !tail.is_empty() {
                        tail
                    } else if i + 1 < args.len() {
                        i += 1;
                        args[i].as_str()
                    } else {
                        return Err(if trailing_missing_eq { MISSING_EQ } else { MISSING_ARG }.to_owned());
                    };
                    let Some((name, value)) = raw.split_once('=') else {
                        return Err(MISSING_EQ.to_owned());
                    };
                    out.push((name.to_owned(), value.to_owned()));
                    break;
                } else if is_other_arg_short(c) {
                    let tail = &shorts[pos + c.len_utf8()..];
                    if tail.is_empty() {
                        i += 1;
                    }
                    break;
                } else if !is_no_arg_short(c) {
                    break;
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

fn settings_row_json(
    settings: &RawValue,
    package: Option<&str>,
    precompile: bool,
    defines: Result<Vec<(String, String)>, String>,
) -> Box<RawValue> {
    let row = match defines {
        Ok(defs) if defs.is_empty() => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
        }),
        Ok(defs) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefines": defs,
        }),
        Err(err) => serde_json::json!({
            "settings": settings,
            "package": package,
            "precompile": precompile,
            "cliDefineError": err,
        }),
    };
    RawValue::from_string(row.to_string()).expect("a module's settings")
}

/// The settings row `row` with Lake's `mod.leanArgs`, which Lake hashes into a module's trace whole, in order: a module built with
/// others is not up to date.
fn with_lean_args(row: &RawValue, lean_args: &[String]) -> Box<RawValue> {
    let mut row: serde_json::Value = serde_json::from_str(row.get()).expect("a module's settings");
    row["leanArgs"] = serde_json::json!(lean_args);
    RawValue::from_string(row.to_string()).expect("a module's settings")
}

/// Normalize a `LakeOptions options` JSON row (used by `build::options::resolve`) by folding its `weakLeanArgs` and
/// `leanArgs` `-D` entries into `cliDefines` / `cliDefineError`, matching [`Plan::settings`].
pub(crate) fn apply_lake_args_to_options_row(row: &mut serde_json::Value) {
    let Some(obj) = row.as_object_mut() else { return };
    let weak: Vec<String> = obj
        .remove("weakLeanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    let lean: Vec<String> = obj
        .remove("leanArgs")
        .and_then(|v| serde_json::from_value(v).ok())
        .unwrap_or_default();
    if weak.is_empty() && lean.is_empty() {
        return;
    }
    let mut combined = Vec::with_capacity(weak.len() + lean.len());
    combined.extend(weak);
    combined.extend(lean);
    match extract_lean_arg_defines(&combined, true) {
        Ok(defs) if defs.is_empty() => {}
        Ok(defs) => {
            obj.insert("cliDefines".into(), serde_json::json!(defs));
        }
        Err(err) => {
            obj.insert("cliDefineError".into(), serde_json::json!(err));
        }
    }
}

/// Record raw CLI `-D name=value` overrides on a single requested module, keeping Lake's `module.settings`
/// unmodified so the elaborator's `options::prepare_import` performs stock Lean 4.36's two-phase validation
/// (`Lean/Shell.lean:264-276`), exact-key setup merge (`Lean/Elab/Frontend.lean:306`), and `reparseOptions`.
pub fn apply_cli_defines(module: &mut Module, defines: &[(String, String)]) {
    if defines.is_empty() {
        return;
    }
    module.cli_defines = defines.to_vec();
}

/// Configure a single requested module for raw `lean` / `lake env lean` semantics: clear Lake's `--setup`
/// options, precompile flag, and Lake-level warnings while preserving `module.package` for plan/layout
/// classification (`Plan::settings` emits `"package": null` and `"rawLean": true`), and apply only explicit
/// CLI `-D` overrides.
pub fn apply_raw_lean(module: &mut Module, defines: &[(String, String)]) {
    // `lean` loads the plugins of its own command line alone.
    module.plugins.clear();
    module.raw_lean = true;
    module.settings = RawValue::from_string("[]".to_owned()).expect("empty settings");
    module.precompile = false;
    module.warnings.clear();
    module.lean_args.clear();
    module.weak_lean_args.clear();
    module.server_options = None;
    module.skip_stock_olean = true;
    module.cli_defines = defines.to_vec();
}

/// Whether this build is the heartbeat report's synchronous pass (`LEAP_ELAB_SYNC`; ideas/heartbeats.md, G2).
pub(crate) fn synchronous_pass() -> bool {
    std::env::var_os("LEAP_ELAB_SYNC").is_some()
}

/// The Lake settings `row` (none: no Lake settings) of a root module that the synchronous pass is asked for, as the pass
/// elaborates it: `Elab.async` false unless Lake sets it, so that a command's proofs and linters run inside the command,
/// as on stock's side of the report (`bench/heartbeats/stock-heartbeats.lean`). Its module key changes with its settings; other modules' do not.
pub(crate) fn synchronous(row: Option<&RawValue>) -> Box<RawValue> {
    let mut row: serde_json::Value = row.map_or_else(
        || serde_json::json!({"settings": [], "package": null, "precompile": false}),
        |raw| serde_json::from_str(raw.get()).expect("a module's Lake settings"));
    let list = row.get_mut("settings").and_then(|s| s.as_array_mut()).expect("a module's Lake settings list");
    if !list.iter().any(|s| s.get("name").and_then(|n| n.as_str()) == Some("Elab.async")) {
        list.push(serde_json::json!({"name": "Elab.async", "value": false, "frontend": true}));
    }
    serde_json::value::to_raw_value(&row).expect("a module's Lake settings")
}

/// Whether the settings `row` are of a module that stands for a file of stock's build as it is ([`Module::olean_as_is`]).
pub fn is_as_is(row: &RawValue) -> bool {
    serde_json::from_str::<serde_json::Value>(row.get()).is_ok_and(|row| row["oleanAsIs"].is_string())
}

/// The settings `row` of a module that stands for the file `olean` as it is ([`Module::olean_as_is`]).
fn as_is(row: &RawValue, olean: &Path) -> Box<RawValue> {
    let mut row: serde_json::Value = serde_json::from_str(row.get()).expect("a module's Lake settings");
    row["oleanAsIs"] = olean.to_string_lossy().into();
    serde_json::value::to_raw_value(&row).expect("a module's Lake settings")
}

/// Source diagnostics include the token expected by the full parser.
pub fn parse_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, String)> {
    lake_imports(input).map_err(|(pos, msg)| {
        let msg = if msg == HEADER_EOI { "unexpected end of input; expected identifier" } else { msg };
        (pos, msg.to_owned())
    })
}

/// Imports parsed from a module header, matching stock `Lean.Elab.printImports` / `printImportSrcs`
/// (`Parser.parseHeader` + `HeaderSyntax.imports`): bad modifiers (`public`/`meta`/`all` without
/// `module`) do not stop the loop, an error inside an `import` clause yields `[anonymous]` (which
/// `findOLean` / `findLean` rejects with exit 1), and an error before the header yields no imports.
pub fn parse_imports_lossy(input: &str) -> Vec<Import> {
    let mut s = HeaderState::read_raw(input, true, true, |parts, import_all, is_exported, is_meta| {
        let module = module_name(parts).expect("an identifier's part has no closing quote");
        Import { module, import_all, is_exported, is_meta }
    });
    if s.failed_import {
        s.imports.push(Import {
            module: "[anonymous]".into(),
            import_all: false,
            is_exported: true,
            is_meta: false,
        });
    }
    s.imports
}

/// Only the explicit `import` statements of a module header (without implicit `Init`), matching
/// `Lean.Server.collectImports` (`headerToImports headerStx (includeInit := false)`).
pub fn parse_explicit_imports(input: &str) -> Result<Vec<Import>, (usize, String)> {
    parse_header_raw(input, false, |parts, import_all, is_exported, is_meta| {
        let module = module_name(parts).expect("an identifier's part has no closing quote");
        Import { module, import_all, is_exported, is_meta }
    })
    .0
    .map(|(_, imports)| imports)
    .map_err(|(pos, msg)| {
        let msg = if msg == HEADER_EOI { "unexpected end of input; expected identifier" } else { msg };
        (pos, msg.to_owned())
    })
}

/// The module name of the parts `parts` as a plan writes it: a part that is no identifier is quoted (`«a-b»`). None when a
/// part has the closing quote, which no name can be written with.
pub(crate) fn module_name(parts: &[&str]) -> Option<String> {
    if parts.iter().any(|part| part.contains(crate::parse::chars::ID_END_ESCAPE)) { return None; }
    let mut module = String::new();
    for part in parts { crate::name::push_module_part(&mut module, part); }
    Some(module)
}

/// A module's header as Lake's build reads it (`Lean.parseImports'`, `Lean.Elab.ParseImportsFast`): whether it is a
/// module of the module system, and its imports, Init's first unless it says `prelude`; or the error at a byte position.
pub(crate) fn lake_imports(input: &str) -> Result<(bool, Vec<Import>), (usize, &'static str)> {
    parse_header(input, |parts, import_all, is_exported, is_meta| {
        let module = module_name(parts).expect("an identifier's part has no closing quote");
        Import { module, import_all, is_exported, is_meta }
    }).map(|(is_module, imports, _)| (is_module, imports))
}

const HEADER_EOI: &str = "unexpected end of input";

/// Equal length preserves end-of-input decisions. Only the prefix through the last
/// lookahead can affect a successful parse. Stop at the first differing 64-byte block.
pub(crate) fn same_header_input(a: &[u8], b: &[u8], examined: usize) -> bool {
    if a.len() != b.len() { return false; }
    if a.as_ptr() == b.as_ptr() { return true; }
    let (a, b) = (&a[..examined], &b[..examined]);
    let mismatch = a.chunks(64).zip(b.chunks(64)).position(|(x, y)| x != y);
    let bytes = mismatch.map_or(a.len(), |i| (64 * (i + 1)).min(a.len()));
    crate::units::blocks(crate::units::Path::Compare, bytes);
    mismatch.is_none()
}

/// Keep name components separate until the consumer chooses its representation. In particular
/// an escaped component can contain dots that are not module separators.
pub(crate) fn parse_header<'a, I>(
    input: &'a str, import: impl FnMut(&[&'a str], bool, bool, bool) -> I,
) -> Result<(bool, Vec<I>, usize), (usize, &'static str)> {
    let (res, bytes) = parse_header_raw(input, true, import);
    crate::units::blocks(crate::units::Path::Scan, bytes);
    res.map(|(is_module, imports)| (is_module, imports, bytes))
}

fn parse_header_raw<'a, I>(
    input: &'a str, include_init: bool, import: impl FnMut(&[&'a str], bool, bool, bool) -> I,
) -> (Result<(bool, Vec<I>), (usize, &'static str)>, usize) {
    let s = HeaderState::read_raw(input, include_init, false, import);
    let bytes = s.examined.max(s.pos.saturating_add(1)).min(input.len());
    let res = match s.error {
        Some(e) => Err((s.pos, e)),
        None => Ok((s.is_module, s.imports)),
    };
    (res, bytes)
}

/// Whether `input` is a header that imports a module other than Init, with comments, and nothing else.
pub(crate) fn only_imports(input: &str) -> bool {
    let s = HeaderState::read(input, |parts, _, _, _| parts != ["Init"]);
    s.error.is_none() && s.at_end(s.pos) && s.imports.contains(&true)
}

/// `ParseImports.State`.
struct HeaderState<'a, F, I> {
    import: F,
    input: &'a str,
    pos: usize,
    // A successful parse ends with a failed keyword test or a recovered error.
    // Include each keyword lookahead and whitespace read before an atomic rewind.
    examined: usize,
    imports: Vec<I>,
    // The preceding import's namespace (including the trailing dot) and its decoded components.
    prefix: &'a str,
    parts: smallvec::SmallVec<[&'a str; 8]>,
    bad_modifier: bool,
    failed_import: bool,
    error: Option<&'static str>,
    is_module: bool,
    // The current import's modifiers, which `module_ident` consumes.
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

impl<'a, F: FnMut(&[&'a str], bool, bool, bool) -> I, I> HeaderState<'a, F, I> {
    /// The state after the header of `input`.
    fn read(input: &'a str, import: F) -> Self {
        Self::read_raw(input, true, false, import)
    }

    fn read_raw(input: &'a str, include_init: bool, lossy: bool, import: F) -> Self {
        let mut s = HeaderState {
            input, import, pos: 0, examined: 0, imports: Vec::new(), prefix: "", parts: smallvec::SmallVec::new(),
            bad_modifier: false, failed_import: false, error: None, is_module: false, is_meta: false, is_exported: false, import_all: false,
        };
        s.whitespace();
        if s.error.is_none() { s.header(include_init, lossy); }
        s
    }

    /// The character at byte position `i` (Lean's `String.Pos.Raw.get`: `default`, `'A'`, at the end).
    fn at(&self, i: usize) -> char {
        self.input[i..].chars().next().unwrap_or('A')
    }

    fn next_pos(&self, i: usize) -> usize {
        i + self.input[i..].chars().next().map_or(1, char::len_utf8)
    }

    fn at_end(&self, i: usize) -> bool {
        i >= self.input.len()
    }

    fn fail(&mut self, msg: &'static str) {
        self.error = Some(msg);
    }

    fn whitespace(&mut self) {
        loop {
            let i = self.pos;
            if self.at_end(i) { return; }
            let c = self.at(i);
            if c == '\t' {
                return self.fail("tabs are not allowed; please configure your editor to expand them");
            } else if crate::parse::chars::is_whitespace(c) {
                self.pos = self.next_pos(i);
            } else if c == '-' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                self.pos = self.next_pos(j);
                while !self.at_end(self.pos) && self.at(self.pos) != '\n' { self.pos = self.next_pos(self.pos); }
            } else if c == '/' {
                let j = self.next_pos(i);
                if self.at(j) != '-' { return; }
                let k = self.next_pos(j);
                // `/--` and `/-!`, doc comments, are tokens.
                if matches!(self.at(k), '-' | '!') { return; }
                // `whitespace` consumes the character it inspected for a doc comment as well.
                self.pos = self.next_pos(k);
                self.finish_comment_block();
                if self.error.is_some() { return; }
            } else {
                return;
            }
        }
    }

    fn finish_comment_block(&mut self) {
        let mut nesting = 1;
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail("unterminated comment"); }
            let c = self.at(i);
            let i = self.next_pos(i);
            if c == '-' || c == '/' {
                if self.at_end(i) { return self.fail("unterminated comment"); }
                let d = self.at(i);
                if c == '-' && d == '/' {
                    self.pos = self.next_pos(i);
                    nesting -= 1;
                    if nesting == 0 { return; }
                    continue;
                }
                if c == '/' && d == '-' {
                    self.pos = self.next_pos(i);
                    nesting += 1;
                    continue;
                }
            }
            self.pos = i;
        }
    }

    /// `keywordCore k`: whether `k` follows, then consumed with the whitespace after it.
    fn keyword(&mut self, k: &str) -> bool {
        self.examined = self.examined.max(self.pos + k.len());
        if !self.input[self.pos..].starts_with(k) { return false; }
        self.pos += k.len();
        self.whitespace();
        true
    }

    /// The character following a dot in `isIdCont`.
    fn starts_component(&self, i: usize) -> bool {
        if self.at_end(i) { return false; }
        let c = self.at(i);
        crate::parse::chars::is_id_first(c) || c == crate::parse::chars::ID_BEGIN_ESCAPE
    }

    /// `moduleIdent`: a module name, the import of it with the modifiers read, and the whitespace after it.
    fn module_ident(&mut self, lossy: bool) {
        use crate::parse::chars::{ID_BEGIN_ESCAPE, ID_END_ESCAPE, is_id_first, is_id_rest};
        // A byte-identical namespace has the same components, even with escapes. The last dot
        // belongs to the name only if another identifier follows it.
        let start = self.pos;
        if !self.prefix.is_empty() && self.input[start..].starts_with(self.prefix)
            && self.starts_component(start + self.prefix.len())
        {
            self.pos += self.prefix.len();
        } else {
            self.parts.clear();
        }
        loop {
            let i = self.pos;
            if self.at_end(i) { return self.fail(HEADER_EOI); }
            let c = self.at(i);
            if c == ID_BEGIN_ESCAPE {
                let start = self.next_pos(i);
                let Some(len) = self.input[start..].find(ID_END_ESCAPE) else {
                    self.pos = self.input.len();
                    return self.fail("unterminated identifier escape");
                };
                self.parts.push(&self.input[start..start + len]);
                self.pos = self.next_pos(start + len);
            } else if is_id_first(c) {
                let mut j = i + c.len_utf8();
                while let Some(&b) = self.input.as_bytes().get(j) {
                    if b.is_ascii_alphanumeric() {
                        j += 1;
                    } else if matches!(b, b'.' | b' ' | b'\n') {
                        break;
                    } else {
                        let c = self.at(j);
                        if !is_id_rest(c) { break; }
                        j += c.len_utf8();
                    }
                }
                self.parts.push(&self.input[i..j]);
                self.pos = j;
            } else {
                return self.fail("expected identifier");
            }
            if self.input.as_bytes().get(self.pos) != Some(&b'.') || !self.starts_component(self.pos + 1) {
                if lossy && self.input.as_bytes().get(self.pos) == Some(&b'.') {
                    return self.fail("expected identifier");
                }
                self.prefix = &self.input[start..i];
                break;
            }
            self.pos += 1;
        }
        self.imports.push((self.import)(&self.parts, self.import_all, self.is_exported, self.is_meta));
        self.parts.pop();
        self.whitespace();
        (self.is_meta, self.import_all, self.is_exported) = (false, false, !self.is_module);
    }

    /// A modifier keyword `k`, which only a module's imports may have.
    fn modifier(&mut self, k: &str) -> bool {
        let present = self.keyword(k);
        if present && !self.is_module { self.bad_modifier = true; }
        present
    }

    /// `ParseImports.main`.
    fn header(&mut self, include_init: bool, lossy: bool) {
        self.is_module = self.keyword("module");
        self.is_exported = !self.is_module;
        if self.error.is_some() { return; }
        let prelude = self.keyword("prelude");
        if self.error.is_some() { return; }
        if !prelude && include_init {
            for meta in [false, true] {
                self.imports.push((self.import)(&["Init"], false, true, meta));
            }
        }
        // `manyImports (atomic (public? meta? "import") >> all? >> moduleIdent)`.
        loop {
            let start = self.pos;
            let public = self.modifier("public");
            if public { self.is_exported = true; }
            let meta = self.error.is_none() && self.modifier("meta");
            if meta { self.is_meta = true; }
            if self.error.is_none() && !self.keyword("import") {
                if self.error.is_none() { self.fail("`import` expected"); }
            }
            if self.error.is_some() {
                // `atomic`: the modifiers' and keyword's failure leaves the position where it was.
                self.examined = self.examined.max(self.pos + 1);
                self.pos = start;
            } else {
                let before = self.imports.len();
                if self.modifier("all") { self.import_all = true; }
                if self.error.is_none() { self.module_ident(lossy); }
                if lossy && self.error.is_some() {
                    self.imports.truncate(before);
                    self.failed_import = true;
                }
            }
            if self.error.is_some() {
                if self.pos == start { self.error = None; self.bad_modifier = false; }
                return;
            }
            if self.bad_modifier {
                self.bad_modifier = false;
                if !lossy {
                    self.examined = self.examined.max(self.pos + 1);
                    self.pos = start;
                    return self.fail("cannot use 'public', 'meta', or 'all' without 'module'");
                }
            }
        }
    }
}

/// The directories of `LEAN_PATH` in the environment `env` of a workspace's programs.
fn lean_path(env: &[(String, Option<String>)]) -> Vec<String> {
    let path = env.iter().rev().find(|(k, _)| k == "LEAN_PATH").and_then(|(_, v)| v.as_deref()).unwrap_or_default();
    path.split(':').filter(|dir| !dir.is_empty()).map(str::to_owned).collect()
}

/// Whether the trace beside module `name`'s `.olean` (`olean`), of source `file`, records its source as it is now: the
/// input naming the source has its Lake hash (`verified::lake_hash` of its text, its line endings Lake's). A trace
/// naming no source (one `lake exe cache get` fetched records its outputs and dependency hash alone) is left to Lake's
/// check.
pub fn source_traced(name: &str, file: &Path, olean: &Path) -> bool {
    traced_source_is(name, file, olean).unwrap_or(true)
}

/// Whether stock's build `olean` of module `name` is one of its source `file` as it is, for a command that takes the build as it is.
///
/// A trace may name no source, as after `lake exe cache get`. Such a build counts as one of the source only in a pinned Git checkout,
/// one of `pinned` ([`pinned_dirs`]), and when it is newer than the source: Git writes a source anew that a move of the pin changes, so
/// a build from before the move is older. Elsewhere it may be of any source.
///
/// The times can mislead: a build of another revision may be restored with new times after the checkout, and a move of the pin may
/// point a source that is a link at an older file. A script then runs the pinned source, where stock's `lean` runs the older build
/// (#915). Taking no build without a recorded source as one of the source there is would make leap convert all of a fetched Mathlib,
/// which takes minutes, though it has the same modules cached.
pub fn built_from(name: &str, file: &Path, olean: &Path, pinned: &[PathBuf]) -> bool {
    traced_source_is(name, file, olean).unwrap_or_else(|| is_pinned_build(file, olean, pinned))
}

/// Whether the build `olean`, which names no source, counts as one of `file` ([`built_from`]).
pub fn is_pinned_build(file: &Path, olean: &Path, pinned: &[PathBuf]) -> bool {
    let modified = |path: &Path| std::fs::metadata(path).and_then(|m| m.modified()).ok();
    // Where the file really is: a path into a checkout may lead out of it again.
    std::fs::canonicalize(file).is_ok_and(|file| pinned.iter().any(|checkout| file.starts_with(checkout)))
        && modified(olean).zip(modified(file)).is_some_and(|(build, source)| build > source)
}

/// The real directories of the pinned Git `checkouts` of the workspace `dir`.
pub fn pinned_dirs(checkouts: &[(String, PathBuf)], dir: &Path) -> Vec<PathBuf> {
    checkouts.iter().filter_map(|(_, checkout)| std::fs::canonicalize(dir.join(checkout)).ok()).collect()
}

/// The hash that the trace beside `olean` records for the source of module `name`: none when it names no source, `Err` without a trace.
fn traced_source(name: &str, olean: &Path) -> Result<Option<String>, ()> {
    let text = std::fs::read_to_string(olean.with_extension("trace")).map_err(|_| ())?;
    let trace: serde_json::Value = serde_json::from_str(&text).map_err(|_| ())?;
    let relative = crate::name::module_file(name, "lean");
    fn recorded<'a>(v: &'a serde_json::Value, relative: &Path) -> Option<&'a str> {
        let serde_json::Value::Array(items) = v else { return None };
        if let [serde_json::Value::String(input), serde_json::Value::String(hash)] = items.as_slice()
            && Path::new(input).ends_with(relative)
        {
            return Some(hash);
        }
        items.iter().find_map(|item| recorded(item, relative))
    }
    Ok(recorded(&trace["inputs"], &relative).map(str::to_owned))
}

/// Whether the trace beside `olean`, the build of module `name`, names no source, as a fetched build's.
pub fn names_no_source(name: &str, olean: &Path) -> bool {
    traced_source(name, olean) == Ok(None)
}

/// Whether the source that the trace beside `olean` records for module `name` is `file` as it is: none when it names no source.
fn traced_source_is(name: &str, file: &Path, olean: &Path) -> Option<bool> {
    let Ok(hash) = traced_source(name, olean) else { return Some(false) };
    let hash = hash?;
    let Ok(source) = std::fs::read(file) else { return Some(false) };
    let source = String::from_utf8_lossy(&source).replace("\r\n", "\n");
    Some(hash == format!("{:016x}", lean_rt::verified::lake_hash(source.as_bytes())))
}

/// Where a plan has a module's imports from. One that looks at stock's builds is made anew by each command: it depends on much
/// more than one of the sources does, and costs little beside what its command does.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Headers {
    /// Its source.
    #[default]
    Sources,
    /// Its source, or stock's build of it when that is gone: for a file that is checked (`leap env lean`).
    SourcesElseBuilds,
    /// Stock's build of it, when it has one that is not of its source as it is, or its source is gone: what `lean` imports for a
    /// script (`leap env lean --run`).
    Builds,
}

/// Slim workspace metadata emitted by `LakeOptions meta` so the driver can scan all module headers in parallel in Rust.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceMeta {
    pub root: Option<String>,
    pub root_base_name: String,
    pub targets: Vec<Target>,
    pub seed_modules: Vec<SeedModuleMeta>,
    pub root_modules: Vec<String>,
    pub libs: Vec<LibMeta>,
    #[serde(default)]
    pub exes: Vec<ExeMeta>,
    #[serde(default)]
    pub packages: Vec<PkgMeta>,
    pub env: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub custom_targets: Vec<CustomTarget>,
    #[serde(default)]
    pub needs: Vec<NeedsMeta>,
    #[serde(default)]
    pub elab_only_targets: Vec<String>,
    #[serde(default)]
    pub root_lean_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub root_lean_args: Vec<String>,
    #[serde(default)]
    pub root_plugins: Vec<PluginMeta>,
    #[serde(default)]
    pub more_global_server_args: Vec<String>,
    #[serde(default)]
    pub root_server_options: Option<Box<RawValue>>,
    #[serde(default, rename = "gitCheckouts", skip_serializing_if = "Vec::is_empty")]
    pub git_checkouts: Vec<(String, PathBuf)>,
    #[serde(default)]
    pub pkg_configs: Vec<super::toml_workspace::ExtractedPkgConfig>,
    #[serde(default)]
    pub kept_checked: bool,
    #[serde(default)]
    pub kept_text: Option<String>,
    #[serde(skip)]
    pub headers: Headers,
}

/// Target-independent workspace metadata persisted in `.lake/leap/workspace-meta` so switching to a sibling
/// `.lean` file or another named target resolves targets and scans headers directly in Rust without re-running
/// `LakeOptions meta`.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct WorkspaceCatalog {
    pub root: Option<String>,
    pub root_base_name: String,
    pub libs: Vec<LibMeta>,
    pub exes: Vec<ExeMeta>,
    pub packages: Vec<PkgMeta>,
    #[serde(default)]
    pub needs: Vec<NeedsMeta>,
    pub env: Vec<(String, Option<String>)>,
    #[serde(default)]
    pub root_lean_options: Option<Box<RawValue>>,
    #[serde(default)]
    pub root_lean_args: Vec<String>,
    #[serde(default)]
    pub root_plugins: Vec<PluginMeta>,
    #[serde(default)]
    pub more_global_server_args: Vec<String>,
    #[serde(default)]
    pub root_server_options: Option<Box<RawValue>>,
    #[serde(default, rename = "gitCheckouts", skip_serializing_if = "Vec::is_empty")]
    pub git_checkouts: Vec<(String, PathBuf)>,
    #[serde(skip)]
    pub headers: Headers,
}

impl WorkspaceMeta {
    pub fn to_catalog(&self) -> WorkspaceCatalog {
        WorkspaceCatalog {
            root: self.root.clone(),
            root_base_name: self.root_base_name.clone(),
            libs: self.libs.clone(),
            exes: self.exes.clone(),
            packages: self.packages.clone(),
            needs: self.needs.clone(),
            env: self.env.clone(),
            root_lean_options: self.root_lean_options.clone(),
            root_lean_args: self.root_lean_args.clone(),
            root_plugins: self.root_plugins.clone(),
            more_global_server_args: self.more_global_server_args.clone(),
            root_server_options: self.root_server_options.clone(),
            git_checkouts: self.git_checkouts.clone(),
            headers: self.headers,
        }
    }
}

/// A workspace executable target in `Workspace.findTargetModule?` search order (packages forward, `leanExes` reversed).
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct ExeMeta {
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub name: String,
    pub file: PathBuf,
    pub root_src_stem: PathBuf,
    pub root: SeedModuleMeta,
    pub link: Option<ExeLinkSpec>,
}

/// Package-level target metadata in `ws.packages` order.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct PkgMeta {
    pub base_name: String,
    pub key_name: String,
    pub dir: PathBuf,
    pub lean_lib_dir: String,
    pub ir_dir: String,
    #[serde(default)]
    pub default_targets: Vec<String>,
    #[serde(default)]
    pub custom_targets: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub standalone: Option<StandaloneNativePkg>,
}

/// Metadata for a target or root module resolved directly by Lake (`resolveTargets` / `rootModules`), covering both
/// library modules and executable roots.
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct SeedModuleMeta {
    pub name: String,
    pub file: PathBuf,
    pub rel_file: String,
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub lib_name: String,
    pub settings: Box<RawValue>,
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
    pub precompile: bool,
    pub precompile_imports: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
    /// Its library's plugins ([`LibMeta::plugins`]).
    pub plugins: Vec<PluginMeta>,
    /// Whether it is an executable's root, which Lake builds as a library of the executable's name, and that library takes
    /// something besides its modules ([`NativeKey::inputs`]).
    pub exe_inputs: bool,
    pub native: Option<NativeCompileSpec>,
}

/// The Lean code of the workspace that a library needs first (`needs`, `extraDepTargets`, its package's), or an executable, as the
/// library that its root is of.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct NeedsMeta {
    pub package: String,
    pub library: String,
    /// The needed libraries and executables as `leap build` takes them, an executable with its root module.
    pub targets: Vec<(String, Option<String>)>,
}

/// A plugin of a library.
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct PluginMeta {
    /// The target, as Lake writes it.
    pub name: String,
    /// Whether it is Lean code of the workspace: a library or a module.
    pub lean: bool,
    /// The module of that code whose initializer Lean runs. None when Lean finds none.
    pub module: Option<PluginModule>,
}

#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct PluginModule {
    pub name: String,
    pub file: PathBuf,
}

/// A workspace library in `Workspace.findModule?` search order (packages forward, each package's `leanLibs` reversed).
#[derive(Deserialize, Serialize, Clone)]
#[serde(rename_all = "camelCase")]
pub struct LibMeta {
    pub pkg_id: Option<String>,
    pub pkg_base_name: String,
    pub pkg_key_name: String,
    pub pkg_pretty_name: String,
    pub pkg_dir: String,
    pub name: String,
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    pub globs: Vec<GlobMeta>,
    pub settings: Box<RawValue>,
    #[serde(default)]
    pub lean_args: Vec<String>,
    #[serde(default)]
    pub weak_lean_args: Vec<String>,
    #[serde(default)]
    pub server_options: Option<Box<RawValue>>,
    pub precompile: bool,
    pub precompile_imports: bool,
    #[serde(default)]
    pub precompile_library: bool,
    #[serde(default)]
    pub is_plugin: bool,
    pub allow_non_modules: bool,
    pub requires_module_system: bool,
    pub has_natives: bool,
    /// What Lean loads for each of the library's modules before it elaborates them (`plugins`), in that order.
    pub plugins: Vec<PluginMeta>,
    /// The library's default facets build its modules' elaboration artifacts alone (`elabArts`), without their IR.
    pub elab_only_default: bool,
    pub native: Option<NativeCompileSpec>,
    /// None in a workspace where Lean loads no shared library that isn't made of Lean code.
    #[serde(default)]
    pub load_order: Option<super::load_order::Facts>,
}

/// A Lake library module glob (`Lake.Glob`).
#[derive(Deserialize, Serialize, Clone, Debug, PartialEq, Eq)]
pub struct GlobMeta {
    pub kind: String,
    pub name: String,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GlobKind {
    One,
    Submodules,
    AndSubmodules,
}

struct ParsedLib<'a> {
    lib: &'a LibMeta,
    roots: Vec<Vec<&'a str>>,
    globs: Vec<(GlobKind, Vec<&'a str>)>,
    /// Precomputed `clean_lexical_path(cwd, &lib.src_dir)` and its trailing-slash byte prefix when `cwd` is given.
    clean_src_dir: Option<PathBuf>,
    clean_src_prefix: Vec<u8>,
}

/// Split a Lean `Name.toString` into raw component strings (respecting `«...»` escapes so dots inside guillemets stay
/// intact, and stripping outer guillemets as `Lean.modToFilePath` and `Name.isPrefixOf` use the raw string).
fn split_lean_name(s: &str) -> Vec<&str> {
    if s.is_empty() || s == "[anonymous]" {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if s[i..].starts_with('«') {
            let start = i + '«'.len_utf8();
            if let Some(rel_end) = s[start..].find('»') {
                parts.push(&s[start..start + rel_end]);
                i = start + rel_end + '»'.len_utf8();
                if i < bytes.len() && bytes[i] == b'.' {
                    i += 1;
                }
            } else {
                parts.push(&s[i..]);
                break;
            }
        } else {
            let start = i;
            while i < bytes.len() && bytes[i] != b'.' {
                i += 1;
            }
            parts.push(&s[start..i]);
            if i < bytes.len() && bytes[i] == b'.' {
                i += 1;
            }
        }
    }
    parts
}

fn name_is_prefix_of(prefix: &[&str], name: &[&str]) -> bool {
    prefix.len() <= name.len() && &name[..prefix.len()] == prefix
}

fn glob_matches(kind: GlobKind, glob_parts: &[&str], mod_parts: &[&str]) -> bool {
    match kind {
        GlobKind::One => glob_parts == mod_parts,
        GlobKind::Submodules => name_is_prefix_of(glob_parts, mod_parts) && glob_parts != mod_parts,
        GlobKind::AndSubmodules => name_is_prefix_of(glob_parts, mod_parts),
    }
}

impl<'a> ParsedLib<'a> {
    fn new(lib: &'a LibMeta) -> Self {
        let roots = lib.roots.iter().map(|r| split_lean_name(r)).collect();
        let globs = lib.globs.iter().filter_map(|g| {
            let kind = match g.kind.as_str() {
                "one" => GlobKind::One,
                "submodules" => GlobKind::Submodules,
                "andSubmodules" => GlobKind::AndSubmodules,
                _ => return None,
            };
            Some((kind, split_lean_name(&g.name)))
        }).collect();
        Self { lib, roots, globs, clean_src_dir: None, clean_src_prefix: Vec::new() }
    }

    fn new_in(lib: &'a LibMeta, cwd: &Path) -> Self {
        let mut parsed = Self::new(lib);
        let clean = clean_lexical_path(cwd, &lib.src_dir);
        let bytes = clean.as_os_str().as_encoded_bytes();
        let mut prefix = Vec::with_capacity(bytes.len() + 1);
        prefix.extend_from_slice(bytes);
        if !prefix.is_empty() && *prefix.last().unwrap() != b'/' {
            prefix.push(b'/');
        }
        parsed.clean_src_dir = Some(clean);
        parsed.clean_src_prefix = prefix;
        parsed
    }

    /// `Lake.LeanLibConfig.isBuildableModule`.
    fn is_buildable_module(&self, mod_parts: &[&str]) -> bool {
        is_buildable_module_parts(&self.roots, &self.globs, mod_parts)
    }
}

/// `Lake.LeanLibConfig.isBuildableModule` (`Lake/Config/LeanLibConfig.lean:140-142`) on parsed roots and globs.
fn is_buildable_module_parts(
    roots: &[Vec<&str>],
    globs: &[(GlobKind, Vec<&str>)],
    mod_parts: &[&str],
) -> bool {
    globs.iter().any(|(k, gp)| glob_matches(*k, gp, mod_parts))
        || roots.iter().any(|rp| {
            name_is_prefix_of(rp, mod_parts)
                && globs.iter().any(|(k, gp)| glob_matches(*k, gp, rp))
        })
}

fn parse_glob_metas<'a>(globs: &'a [GlobMeta]) -> Vec<(GlobKind, Vec<&'a str>)> {
    globs
        .iter()
        .filter_map(|g| {
            let kind = match g.kind.as_str() {
                "one" => GlobKind::One,
                "submodules" => GlobKind::Submodules,
                "andSubmodules" => GlobKind::AndSubmodules,
                _ => return None,
            };
            Some((kind, split_lean_name(&g.name)))
        })
        .collect()
}

/// Extract module components from `clean_file` relative to `clean_src` (without the `.lean` extension).
fn src_file_module_parts(clean_file: &Path, clean_src: &Path) -> Option<Vec<String>> {
    let rel = clean_file.strip_prefix(clean_src).ok()?;
    let rel_no_ext = rel.with_extension("");
    let mut parts = Vec::new();
    for c in rel_no_ext.components() {
        match c {
            std::path::Component::Normal(os) => parts.push(os.to_str()?.to_owned()),
            _ => return None,
        }
    }
    (!parts.is_empty()).then_some(parts)
}

impl WorkspaceLib {
    /// `Lake.LeanLibConfig.isBuildableModule` on split module components.
    pub fn is_buildable_parts(&self, mod_parts: &[&str]) -> bool {
        let roots: Vec<Vec<&str>> = self.roots.iter().map(|r| split_lean_name(r)).collect();
        let globs = parse_glob_metas(&self.globs);
        is_buildable_module_parts(&roots, &globs, mod_parts)
    }

    /// Source file path (`Lake.Module.leanFile`) for `module` in this library.
    pub fn src_file(&self, module: &str) -> PathBuf {
        mod_to_file_path(&self.src_dir, module, "lean")
    }
}

impl WorkspaceLayout {
    /// Build a [`WorkspaceLayout`] from [`WorkspaceMeta`] packages, libraries, and executable roots.
    pub fn from_meta(meta: &WorkspaceMeta) -> Self {
        Self::from_parts(&meta.packages, &meta.libs, &meta.exes, &meta.root_plugins, None)
    }

    /// Build a [`WorkspaceLayout`] from a [`WorkspaceCatalog`].
    pub fn from_catalog(catalog: &WorkspaceCatalog) -> Self {
        Self::from_parts(&catalog.packages, &catalog.libs, &catalog.exes, &catalog.root_plugins, None)
    }

    fn from_parts(
        packages: &[PkgMeta],
        libs: &[LibMeta],
        exes: &[ExeMeta],
        root_plugins: &[PluginMeta],
        resolved_plugins: Option<(&[Vec<String>], &[Vec<String>], Vec<String>)>,
    ) -> Self {
        let (lib_plugins, exe_plugins, resolved_root) = match resolved_plugins {
            Some((lp, ep, rp)) => (Some(lp), Some(ep), Some(rp)),
            None => (None, None, None),
        };
        Self {
            packages: packages
                .iter()
                .map(|p| WorkspacePkg {
                    key_name: p.key_name.clone(),
                    dir: p.dir.clone(),
                    lean_lib_dir: p.lean_lib_dir.clone(),
                    ir_dir: p.ir_dir.clone(),
                })
                .collect(),
            libraries: libs
                .iter()
                .enumerate()
                .map(|(i, l)| WorkspaceLib {
                    pkg_key_name: l.pkg_key_name.clone(),
                    name: l.name.clone(),
                    src_dir: l.src_dir.clone(),
                    roots: l.roots.clone(),
                    globs: l.globs.clone(),
                    precompile_modules: l.precompile,
                    should_precompile: l.precompile || l.precompile_library,
                    should_precompile_imports: l.precompile_imports,
                    is_plugin: l.is_plugin,
                    plugins: lib_plugins
                        .and_then(|lp| lp.get(i).cloned())
                        .unwrap_or_else(|| l.plugins.iter().filter_map(|p| p.module.as_ref().map(|m| m.name.clone())).collect()),
                })
                .collect(),
            exe_roots: exes
                .iter()
                .enumerate()
                .map(|(i, e)| WorkspaceExe {
                    pkg_key_name: e.pkg_key_name.clone(),
                    name: e.name.clone(),
                    root: e.root.name.clone(),
                    src_file: e.root.file.clone(),
                    precompile_modules: e.root.precompile,
                    should_precompile_imports: e.root.precompile_imports,
                    plugins: exe_plugins
                        .and_then(|ep| ep.get(i).cloned())
                        .unwrap_or_else(|| e.root.plugins.iter().filter_map(|p| p.module.as_ref().map(|m| m.name.clone())).collect()),
                })
                .collect(),
            root_plugins: resolved_root
                .unwrap_or_else(|| root_plugins.iter().filter_map(|p| p.module.as_ref().map(|m| m.name.clone())).collect()),
        }
    }

    /// Mirror `Workspace.findModule?` (`Lake/Config/Workspace.lean:274`): return the index into
    /// `self.libraries` of the first buildable library for `module` (packages forward, `pkg.leanLibs` reversed).
    pub fn find_buildable_lib_idx(&self, module: &str) -> Option<usize> {
        let parts = split_lean_name(module);
        for pkg in &self.packages {
            if let Some(idx) = self
                .libraries
                .iter()
                .position(|l| l.pkg_key_name == pkg.key_name && l.is_buildable_parts(&parts))
            {
                return Some(idx);
            }
        }
        None
    }

    /// Compute the precompiled-import plugins for a module or external file over this layout,
    /// mirroring `Lake/Build/Module.lean`'s `computePrecompileImportsAux` / `computeTransImportsAux`,
    /// `Module.fetchImportLibs` / `fetchImportLibs`, `mkLoadOrder`, and `computeModuleDeps`, plus
    /// `Lake/Build/Library.lean`'s `LeanLib.recCollectLocalModules` and `LeanLib.recBuildShared`.
    ///
    /// Returns immediately with no allocations or walks when the importer does not precompile its
    /// imports and no library has `should_precompile`.
    pub fn precompiled_import_plugins(
        &self,
        self_mod: Option<&WorkspaceModuleMatch>,
        direct_imports: &[&str],
        plan_modules: &[Module],
        cwd: &Path,
    ) -> Vec<String> {
        let self_precompile = self_mod.is_some_and(|m| m.precompile_modules);
        let self_precompile_imports = self_mod.is_some_and(|m| m.should_precompile_imports);
        if !self_precompile_imports && !self.libraries.iter().any(|l| l.should_precompile) {
            return Vec::new();
        }
        let libs: Vec<PrecompileLibInfo<'_>> = self
            .libraries
            .iter()
            .map(|l| PrecompileLibInfo {
                pkg_key_name: l.pkg_key_name.as_str(),
                name: l.name.as_str(),
                should_precompile: l.should_precompile,
                is_plugin: l.is_plugin,
                root: l.is_plugin.then(|| l.roots.first().map(String::as_str)).flatten(),
            })
            .collect();
        let planned_by_name: rustc_hash::FxHashMap<&str, &[Import]> = plan_modules
            .iter()
            .map(|m| (m.name.as_str(), m.imports.as_slice()))
            .collect();
        let mut resolver = PrecompileResolver::new(&libs);
        let self_lib = self_mod.map(|m| (m.pkg_key_name.as_str(), m.lib_name.as_str()));
        let mut find_lib = |m: &str| self.find_buildable_lib_idx(m);
        let mut imports_of = |m: &str| -> Vec<String> {
            if let Some(imps) = planned_by_name.get(m) {
                return imps.iter().map(|i| i.module.clone()).collect();
            }
            let Some(li) = self.find_buildable_lib_idx(m) else { return Vec::new() };
            let path = clean_lexical_path(cwd, &self.libraries[li].src_file(m));
            let Ok(text) = std::fs::read_to_string(&path) else { return Vec::new() };
            match lake_imports(&text) {
                Ok((_, imps)) => imps.into_iter().map(|i| i.module).collect(),
                Err(_) => Vec::new(),
            }
        };
        let mut lib_modules = |li: usize| -> Vec<String> {
            let lib = &self.libraries[li];
            let mut listed = Vec::new();
            let mut captured = super::plan_cache::CapturedObs::default();
            let mut checked = Vec::new();
            collect_glob_modules(&lib.src_dir, &lib.globs, cwd, true, &mut listed, &mut captured, &mut checked)
                .unwrap_or_else(|| lib.roots.clone())
        };
        let mut has_root = |li: usize, root: &str| -> bool {
            planned_by_name.contains_key(root)
                || clean_lexical_path(cwd, &self.libraries[li].src_file(root)).is_file()
                || self.libraries[li].globs.iter().any(|g| {
                    matches!(g.kind.as_str(), "one" | "andSubmodules") && g.name == root
                })
        };
        resolver.plugins_for(
            self_lib,
            self_precompile,
            self_precompile_imports,
            direct_imports,
            &mut find_lib,
            &mut imports_of,
            &mut lib_modules,
            &mut has_root,
        )
    }

    /// Package-relative source path (`mod.relLeanFile`) for `abs_src` owned by package `pkg_key_name`.
    pub fn rel_lean_file(&self, pkg_key_name: &str, abs_src: &Path, cwd: &Path) -> String {
        let clean = clean_lexical_path(cwd, abs_src);
        match self.packages.iter().find(|p| p.key_name == pkg_key_name) {
            Some(pkg) => rel_path_from(&pkg.dir.display().to_string(), &clean),
            None => clean.display().to_string(),
        }
    }

    /// Mirror `Workspace.findModules` (`Lake/Config/Workspace.lean:285`): for each workspace package
    /// in package order, return the first library (in reversed `pkg.leanLibs` order) where `module`
    /// is buildable (`LeanLibConfig.isBuildableModule`).
    pub fn find_buildable_libs(&self, module: &str) -> Vec<&WorkspaceLib> {
        let parts = split_lean_name(module);
        let mut out = Vec::new();
        for pkg in &self.packages {
            if let Some(lib) = self
                .libraries
                .iter()
                .find(|l| l.pkg_key_name == pkg.key_name && l.is_buildable_parts(&parts))
            {
                out.push(lib);
            }
        }
        out
    }

    /// The workspace package that owns `module` (searching each package's libraries then
    /// executable roots in `Workspace.findTargetModule?` order).
    pub fn module_pkg(&self, module: &str) -> Option<&WorkspacePkg> {
        self.owners([(module, None)])[0].map(|k| &self.packages[k])
    }

    /// The index of the package that owns each of `modules`: the one whose library has the source given with it, as two packages may have
    /// a module of the name, else the first that has the module ([`WorkspaceLayout::module_pkg`]).
    pub fn owners<'a>(&self, modules: impl IntoIterator<Item = (&'a str, Option<&'a Path>)>) -> Vec<Option<usize>> {
        let packages: Vec<_> = self.packages.iter().map(|pkg| {
            let libraries: Vec<_> = self.libraries.iter().filter(|l| l.pkg_key_name == pkg.key_name)
                .map(|l| (l, l.roots.iter().map(|r| split_lean_name(r)).collect::<Vec<_>>(), parse_glob_metas(&l.globs))).collect();
            let roots: Vec<&WorkspaceExe> = self.exe_roots.iter().filter(|e| e.pkg_key_name == pkg.key_name).collect();
            (libraries, roots)
        }).collect();
        modules.into_iter().map(|(module, source)| {
            let parts = split_lean_name(module);
            let mut owners = packages.iter().enumerate().flat_map(|(k, (libraries, exe_roots))| {
                let of_library = libraries.iter().filter(|(_, roots, globs)| is_buildable_module_parts(roots, globs, &parts))
                    .map(|(l, ..)| l.src_file(module));
                of_library.chain(exe_roots.iter().filter(|e| e.root == module).map(|e| e.src_file.clone())).map(move |file| (k, file))
            });
            let (first, file) = owners.next()?;
            let Some(source) = source.filter(|source| *source != file) else { return Some(first) };
            Some(owners.find(|(_, file)| *source == *file).map_or(first, |(k, _)| k))
        }).collect()
    }

    /// The packages with a place for `module`, the one that owns it first: the index of each, and the module's source there.
    pub fn module_places<'s, 'm>(&'s self, module: &'m str) -> impl Iterator<Item = (usize, PathBuf)> + use<'s, 'm> {
        let parts = split_lean_name(module);
        self.packages.iter().enumerate().filter_map(move |(i, pkg)| {
            let library = self.libraries.iter().find(|l| l.pkg_key_name == pkg.key_name && l.is_buildable_parts(&parts)).map(|l| l.src_file(module));
            let source = library.or_else(|| self.exe_roots.iter().find(|e| e.pkg_key_name == pkg.key_name && e.root == module).map(|e| e.src_file.clone()));
            Some((i, source?))
        })
    }

    /// Whether Lake's build of each of `modules` can be taken as far as its source tells: its `.olean` is in the directory of its
    /// package, and beside it a trace that records the source as it is now ([`source_traced`]). Lake's check is asked for a
    /// module by its name and answers for the first library that has it (`Workspace.findModule?`): that one has to have the source.
    pub fn lake_traced(&self, modules: &[&Module]) -> Vec<bool> {
        let libraries: Vec<_> = self.packages.iter().flat_map(|pkg| self.libraries.iter().filter(|l| l.pkg_key_name == pkg.key_name)
            .map(move |l| (pkg, l, l.roots.iter().map(|r| split_lean_name(r)).collect::<Vec<_>>(), parse_glob_metas(&l.globs)))).collect();
        super::par::map(modules, |m| {
            let parts = split_lean_name(&m.name);
            let Some((pkg, library, ..)) = libraries.iter().find(|(_, _, roots, globs)| is_buildable_module_parts(roots, globs, &parts)) else { return false };
            let olean = mod_to_file_path(Path::new(&pkg.lean_lib_dir), &m.name, "olean");
            library.src_file(&m.name) == m.file && olean.is_file() && source_traced(&m.name, &m.file, &olean)
        })
    }

    /// The Lake `leanLibDir` (`LEAN_PATH` entry) of the package that owns `module`.
    pub fn module_lean_lib_dir(&self, module: &str) -> Option<&str> {
        self.module_pkg(module).map(|pkg| pkg.lean_lib_dir.as_str())
    }

    /// Mirror `Workspace.findModuleBySrc?` (`Lake/Config/Workspace.lean:293`, `LeanExe.lean:138-140`):
    /// search package by package (`leanLibs` reversed, then `leanExes` reversed), returning the
    /// owning buildable `.lean` module match.
    pub fn find_module_by_src(&self, abs_file: &Path, cwd: &Path) -> Option<WorkspaceModuleMatch> {
        if abs_file.extension() != Some(std::ffi::OsStr::new("lean")) {
            return None;
        }
        let clean_file = clean_lexical_path(cwd, abs_file);
        for pkg in &self.packages {
            for (index, lib) in self.libraries.iter().enumerate().filter(|(_, l)| l.pkg_key_name == pkg.key_name) {
                let clean_src = clean_lexical_path(cwd, &lib.src_dir);
                let Some(parts) = src_file_module_parts(&clean_file, &clean_src) else {
                    continue;
                };
                let part_refs: Vec<&str> = parts.iter().map(String::as_str).collect();
                if lib.is_buildable_parts(&part_refs) {
                    let mod_name = parts.join(".");
                    let rel_file = rel_path_from(&pkg.dir.display().to_string(), &clean_file);
                    return Some(WorkspaceModuleMatch {
                        module: mod_name,
                        rel_file,
                        pkg_key_name: lib.pkg_key_name.clone(),
                        lib_name: lib.name.clone(),
                        precompile_modules: lib.precompile_modules,
                        should_precompile_imports: lib.should_precompile_imports,
                        library: Some(index),
                        explicit_plugins: lib.plugins.clone(),
                    });
                }
            }
            for exe in self.exe_roots.iter().filter(|e| e.pkg_key_name == pkg.key_name) {
                if clean_lexical_path(cwd, &exe.src_file) == clean_file {
                    let rel_file = rel_path_from(&pkg.dir.display().to_string(), &clean_file);
                    return Some(WorkspaceModuleMatch {
                        module: exe.root.clone(),
                        rel_file,
                        pkg_key_name: exe.pkg_key_name.clone(),
                        lib_name: exe.name.clone(),
                        precompile_modules: exe.precompile_modules,
                        should_precompile_imports: exe.should_precompile_imports,
                        library: None,
                        explicit_plugins: exe.plugins.clone(),
                    });
                }
            }
        }
        None
    }
}

/// Whether raw path bytes are a clean absolute POSIX path (no `//`, `/./`, or trailing `/.`) so byte-prefix
/// matching against a `clean_lexical_path` directory with trailing `/` matches `Path::strip_prefix` exactly.
fn is_clean_absolute_bytes(b: &[u8]) -> bool {
    !b.is_empty()
        && b[0] == b'/'
        && !b.windows(2).any(|w| w == b"//")
        && !b.windows(3).any(|w| w == b"/./")
        && !b.ends_with(b"/.")
}

/// Mirror `Workspace.findModuleBySrc?` over `parsed_libs` (already ordered `packages` forward, `pkg.leanLibs.reverse`):
/// returns the first library index and module components whose `srcDir` + buildable-module rule owns `abs_file`.
fn find_ws_lib_by_src<'a>(abs_file: &'a Path, parsed_libs: &[ParsedLib<'_>], cwd: &Path) -> Option<(usize, Vec<String>)> {
    if abs_file.extension() != Some(std::ffi::OsStr::new("lean")) {
        return None;
    }
    let abs_bytes = abs_file.as_os_str().as_encoded_bytes();
    let abs_clean = is_clean_absolute_bytes(abs_bytes);
    for (li, parsed) in parsed_libs.iter().enumerate() {
        if abs_clean && !parsed.clean_src_prefix.is_empty() && parsed.clean_src_prefix[0] == b'/' {
            let Some(rel_bytes) = abs_bytes.strip_prefix(parsed.clean_src_prefix.as_slice()) else {
                continue;
            };
            let Some(rel_str) = std::str::from_utf8(rel_bytes).ok() else { continue };
            let Some(stem) = rel_str.strip_suffix(".lean") else { continue };
            let mut part_refs: smallvec::SmallVec<[&str; 8]> = smallvec::SmallVec::new();
            let mut ok = true;
            for seg in stem.split('/') {
                if seg.is_empty() || seg == "." || seg == ".." {
                    ok = false;
                    break;
                }
                part_refs.push(seg);
            }
            if !ok || part_refs.is_empty() {
                continue;
            }
            if parsed.is_buildable_module(&part_refs) {
                return Some((li, part_refs.into_iter().map(str::to_owned).collect()));
            }
            continue;
        }
        let owned_src_dir;
        let src_dir: &Path = match &parsed.clean_src_dir {
            Some(d) => d.as_path(),
            None => {
                owned_src_dir = clean_lexical_path(cwd, &parsed.lib.src_dir);
                owned_src_dir.as_path()
            }
        };
        let Some(parts) = src_file_module_parts(abs_file, src_dir) else { continue };
        let part_refs: Vec<&str> = parts.iter().map(String::as_str).collect();
        if parsed.is_buildable_module(&part_refs) {
            return Some((li, parts));
        }
    }
    None
}

/// The modules that the header of `text` imports; none when it doesn't parse.
pub fn import_names(text: &str) -> Vec<String> {
    parse_imports(text).map_or_else(|_| Vec::new(), |(_, imports)| imports.into_iter().map(|i| i.module).collect())
}

/// `Lean.modToFilePath dir mod_name ext`.
pub fn mod_to_file_path(dir: &Path, module: &str, ext: &str) -> PathBuf {
    let mod_parts = split_lean_name(module);
    let mut path = dir.to_path_buf();
    for (i, part) in mod_parts.iter().enumerate() {
        if i + 1 == mod_parts.len() {
            path.push(format!("{part}.{ext}"));
        } else {
            path.push(part);
        }
    }
    path
}

/// `Lake.relPathFrom root path`.
fn rel_path_from(root: &str, path: &Path) -> String {
    let s = path.to_string_lossy();
    if let Some(rest) = s.strip_prefix(root) {
        rest.strip_prefix('/').unwrap_or(rest).to_owned()
    } else {
        s.into_owned()
    }
}

pub(crate) fn line_col(input: &str, pos: usize) -> (usize, usize) {
    // FileMap.toPosition measures past-EOF offsets from the end of the source.
    if pos > input.len() { return (1 + input.bytes().filter(|&b| b == b'\n').count(), pos - input.len()); }
    let mut line = 1;
    let mut last_nl = 0;
    for (i, b) in input.as_bytes()[..pos].iter().enumerate() {
        if *b == b'\n' {
            line += 1;
            last_nl = i + 1;
        }
    }
    let col = input[last_nl..pos].chars().count();
    (line, col)
}

/// Clean `.` components and anchor relative paths against `base` without resolving symlinks.
fn clean_lexical_path(base: &Path, path: &Path) -> PathBuf {
    let joined = if path.is_absolute() { path.to_path_buf() } else { base.join(path) };
    let mut out = PathBuf::new();
    for comp in joined.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

/// Library properties read by Lake's precompiled-import plugin resolution (`Lake/Build/Module.lean`).
struct PrecompileLibInfo<'a> {
    pkg_key_name: &'a str,
    name: &'a str,
    should_precompile: bool,
    is_plugin: bool,
    root: Option<&'a str>,
}

/// Memoized port of Lake's precompiled-import plugin resolution
/// (`Lake/Build/Module.lean`: `computePrecompileImportsAux`, `computeTransImportsAux`,
/// `Module.fetchImportLibs`, `fetchImportLibs`, `mkLoadOrder`, `computeModuleDeps`;
/// `Lake/Build/Library.lean`: `LeanLib.recCollectLocalModules`, `LeanLib.recBuildShared`).
///
/// Deliberate difference from Lake: Lake deduplicates loaded libraries by `imp.lib.name` alone
/// (`NameSet`), whereas this resolver identifies libraries by index (`(pkg_key_name, lib_name)`)
/// so identically named libraries in different packages stay distinct.
struct PrecompileResolver<'a> {
    libs: &'a [PrecompileLibInfo<'a>],
    any_lib_should_precompile: bool,
    lib_of: rustc_hash::FxHashMap<String, Option<usize>>,
    ws_imports: rustc_hash::FxHashMap<String, Vec<String>>,
    /// Memoized `computePrecompileImportsAux` projected onto library indices (post-order, deduplicated).
    /// Excludes `m` itself; callers append `lib(m)` when `libs[lib(m)].should_precompile`.
    precompile_libs: rustc_hash::FxHashMap<String, Vec<usize>>,
    /// Memoized `computeTransImportsAux` projected onto library indices (post-order, deduplicated).
    /// Excludes `m` itself; callers append `lib(m)`.
    trans_libs: rustc_hash::FxHashMap<String, Vec<usize>>,
    /// Memoized `LeanLib.recCollectLocalModules` per library.
    lib_local_mods: Vec<Option<Vec<String>>>,
    /// Memoized `LeanLib.recBuildShared` dependency libraries (`imp.lib.shared`) per library.
    lib_shared_deps: Vec<Option<Vec<usize>>>,
    /// Memoized topological `mkLoadOrder` library list for `ImpLib::Lib(li)` (ending with `li`).
    lib_shared_order: Vec<Option<Vec<usize>>>,
    /// Memoized valid plugin root module name per library.
    lib_plugin_root: Vec<Option<Option<&'a str>>>,
    /// Memoized `mkLoadOrder` plugin sequence for `ImpLib::Mod(m)` inside a `precompileModules = true` library.
    mod_dynlib_plugins: rustc_hash::FxHashMap<(usize, String), Vec<String>>,
}

impl<'a> PrecompileResolver<'a> {
    fn new(libs: &'a [PrecompileLibInfo<'a>]) -> Self {
        let n = libs.len();
        Self {
            libs,
            any_lib_should_precompile: libs.iter().any(|l| l.should_precompile),
            lib_of: Default::default(),
            ws_imports: Default::default(),
            precompile_libs: Default::default(),
            trans_libs: Default::default(),
            lib_local_mods: vec![None; n],
            lib_shared_deps: vec![None; n],
            lib_shared_order: vec![None; n],
            lib_plugin_root: vec![None; n],
            mod_dynlib_plugins: Default::default(),
        }
    }

    fn get_lib(&mut self, m: &str, find_lib: &mut dyn FnMut(&str) -> Option<usize>) -> Option<usize> {
        if let Some(&cached) = self.lib_of.get(m) {
            return cached;
        }
        let res = find_lib(m);
        self.lib_of.insert(m.to_owned(), res);
        res
    }

    fn get_ws_imports(
        &mut self,
        m: &str,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
    ) -> Vec<String> {
        if let Some(cached) = self.ws_imports.get(m) {
            return cached.clone();
        }
        let raw = imports_of(m);
        let mut seen: rustc_hash::FxHashSet<String> = Default::default();
        let mut filtered = Vec::new();
        for imp in raw {
            if self.get_lib(&imp, find_lib).is_some() && seen.insert(imp.clone()) {
                filtered.push(imp);
            }
        }
        self.ws_imports.insert(m.to_owned(), filtered.clone());
        filtered
    }

    fn compute_precompile_libs(
        &mut self,
        m: &str,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        active: &mut rustc_hash::FxHashSet<String>,
        hit_cycle: &mut bool,
    ) -> Vec<usize> {
        if let Some(cached) = self.precompile_libs.get(m) {
            return cached.clone();
        }
        if !active.insert(m.to_owned()) {
            *hit_cycle = true;
            return Vec::new();
        }
        let imps = self.get_ws_imports(m, find_lib, imports_of);
        let mut out: Vec<usize> = Vec::new();
        let mut local_cycle = false;
        for child in imps {
            let Some(child_li) = self.get_lib(&child, find_lib) else { continue };
            let sub = self.compute_precompile_libs(&child, find_lib, imports_of, active, &mut local_cycle);
            for li in sub {
                if !out.contains(&li) {
                    out.push(li);
                }
            }
            if self.libs[child_li].should_precompile && !out.contains(&child_li) {
                out.push(child_li);
            }
        }
        active.remove(m);
        if local_cycle {
            *hit_cycle = true;
        } else {
            self.precompile_libs.insert(m.to_owned(), out.clone());
        }
        out
    }

    fn compute_trans_libs(
        &mut self,
        m: &str,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        active: &mut rustc_hash::FxHashSet<String>,
        hit_cycle: &mut bool,
    ) -> Vec<usize> {
        if let Some(cached) = self.trans_libs.get(m) {
            return cached.clone();
        }
        if !active.insert(m.to_owned()) {
            *hit_cycle = true;
            return Vec::new();
        }
        let imps = self.get_ws_imports(m, find_lib, imports_of);
        let mut out: Vec<usize> = Vec::new();
        let mut local_cycle = false;
        for child in imps {
            let Some(child_li) = self.get_lib(&child, find_lib) else { continue };
            let sub = self.compute_trans_libs(&child, find_lib, imports_of, active, &mut local_cycle);
            for li in sub {
                if !out.contains(&li) {
                    out.push(li);
                }
            }
            if !out.contains(&child_li) {
                out.push(child_li);
            }
        }
        active.remove(m);
        if local_cycle {
            *hit_cycle = true;
        } else {
            self.trans_libs.insert(m.to_owned(), out.clone());
        }
        out
    }

    /// Port of `LeanLib.recCollectLocalModules` (`Lake/Build/Library.lean`): every module matched by
    /// the library's globs (`getModuleArray`) plus its transitive local imports inside the library.
    fn compute_lib_local_mods(
        &mut self,
        li: usize,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
    ) -> Vec<String> {
        if let Some(cached) = &self.lib_local_mods[li] {
            return cached.clone();
        }
        let mut seen: rustc_hash::FxHashSet<String> = Default::default();
        let mut mods: Vec<String> = Vec::new();
        fn go(
            resolver: &mut PrecompileResolver<'_>,
            root: String,
            li: usize,
            find_lib: &mut dyn FnMut(&str) -> Option<usize>,
            imports_of: &mut dyn FnMut(&str) -> Vec<String>,
            seen: &mut rustc_hash::FxHashSet<String>,
            mods: &mut Vec<String>,
        ) {
            if !seen.insert(root.clone()) {
                return;
            }
            let imps = resolver.get_ws_imports(&root, find_lib, imports_of);
            for child in imps {
                if resolver.get_lib(&child, find_lib) == Some(li) {
                    go(resolver, child, li, find_lib, imports_of, seen, mods);
                }
            }
            mods.push(root);
        }
        for root in lib_modules(li) {
            go(self, root, li, find_lib, imports_of, &mut seen, &mut mods);
        }
        self.lib_local_mods[li] = Some(mods.clone());
        mods
    }

    /// Port of `LeanLib.recBuildShared` (`Lake/Build/Library.lean`): the other libraries in the
    /// transitive imports of every local module in library `li`.
    fn compute_lib_shared_deps(
        &mut self,
        li: usize,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
    ) -> Vec<usize> {
        if let Some(cached) = &self.lib_shared_deps[li] {
            return cached.clone();
        }
        let local_mods = self.compute_lib_local_mods(li, find_lib, imports_of, lib_modules);
        let mut deps: Vec<usize> = Vec::new();
        let mut active: rustc_hash::FxHashSet<String> = Default::default();
        let mut hit_cycle = false;
        for m in local_mods {
            let tlibs = self.compute_trans_libs(&m, find_lib, imports_of, &mut active, &mut hit_cycle);
            for dep_li in tlibs {
                if dep_li != li && !deps.contains(&dep_li) {
                    deps.push(dep_li);
                }
            }
        }
        self.lib_shared_deps[li] = Some(deps.clone());
        deps
    }

    /// Topological `mkLoadOrder` of library shared objects rooted at `li` (ending with `li`).
    fn compute_lib_shared_order(
        &mut self,
        li: usize,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
        active: &mut rustc_hash::FxHashSet<usize>,
        hit_cycle: &mut bool,
    ) -> Vec<usize> {
        if let Some(cached) = &self.lib_shared_order[li] {
            return cached.clone();
        }
        if !active.insert(li) {
            *hit_cycle = true;
            return Vec::new();
        }
        let deps = self.compute_lib_shared_deps(li, find_lib, imports_of, lib_modules);
        let mut order: Vec<usize> = Vec::new();
        let mut local_cycle = false;
        for dep_li in deps {
            let sub = self.compute_lib_shared_order(dep_li, find_lib, imports_of, lib_modules, active, &mut local_cycle);
            for x in sub {
                if !order.contains(&x) {
                    order.push(x);
                }
            }
        }
        if !order.contains(&li) {
            order.push(li);
        }
        active.remove(&li);
        if local_cycle {
            *hit_cycle = true;
        } else {
            self.lib_shared_order[li] = Some(order.clone());
        }
        order
    }

    fn plugin_root_of(
        &mut self,
        li: usize,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        has_plugin_root: &mut dyn FnMut(usize, &str) -> bool,
    ) -> Option<&'a str> {
        if let Some(cached) = self.lib_plugin_root[li] {
            return cached;
        }
        let res = self.libs[li]
            .root
            .filter(|r| self.get_lib(r, find_lib) == Some(li) && has_plugin_root(li, r));
        self.lib_plugin_root[li] = Some(res);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_lib_plugins(
        &mut self,
        li: usize,
        self_li: Option<usize>,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
        has_plugin_root: &mut dyn FnMut(usize, &str) -> bool,
        emitted: &mut rustc_hash::FxHashSet<String>,
        out: &mut Vec<String>,
    ) {
        let mut active: rustc_hash::FxHashSet<usize> = Default::default();
        let mut hit_cycle = false;
        let order = self.compute_lib_shared_order(li, find_lib, imports_of, lib_modules, &mut active, &mut hit_cycle);
        for dep_li in order {
            if Some(dep_li) == self_li {
                continue;
            }
            if let Some(root) = self.plugin_root_of(dep_li, find_lib, has_plugin_root)
                && emitted.insert(root.to_owned())
            {
                out.push(root.to_owned());
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_mod_dynlib_plugins(
        &mut self,
        m: &str,
        self_li: usize,
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
        has_plugin_root: &mut dyn FnMut(usize, &str) -> bool,
        active: &mut rustc_hash::FxHashSet<String>,
        hit_cycle: &mut bool,
    ) -> Vec<String> {
        let key = (self_li, m.to_owned());
        if let Some(cached) = self.mod_dynlib_plugins.get(&key) {
            return cached.clone();
        }
        if !active.insert(m.to_owned()) {
            *hit_cycle = true;
            return Vec::new();
        }
        let imps = self.get_ws_imports(m, find_lib, imports_of);
        let mut emitted: rustc_hash::FxHashSet<String> = Default::default();
        let mut out: Vec<String> = Vec::new();
        let mut local_cycle = false;
        let mut t_active: rustc_hash::FxHashSet<String> = Default::default();
        let mut t_cycle = false;
        for child in imps {
            let Some(c_li) = self.get_lib(&child, find_lib) else { continue };
            if c_li == self_li {
                let sub = self.compute_mod_dynlib_plugins(
                    &child, self_li, find_lib, imports_of, lib_modules, has_plugin_root, active, &mut local_cycle,
                );
                for p in sub {
                    if emitted.insert(p.clone()) {
                        out.push(p);
                    }
                }
            } else {
                let tlibs = self.compute_trans_libs(&child, find_lib, imports_of, &mut t_active, &mut t_cycle);
                for dep_li in tlibs.into_iter().chain(std::iter::once(c_li)) {
                    if dep_li != self_li {
                        self.emit_lib_plugins(
                            dep_li, Some(self_li), find_lib, imports_of, lib_modules, has_plugin_root, &mut emitted, &mut out,
                        );
                    }
                }
            }
        }
        if emitted.insert(m.to_owned()) {
            out.push(m.to_owned());
        }
        active.remove(m);
        if local_cycle || t_cycle {
            *hit_cycle = true;
        } else {
            self.mod_dynlib_plugins.insert(key, out.clone());
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn plugins_for(
        &mut self,
        self_lib: Option<(&str, &str)>,
        self_precompile: bool,
        self_precompile_imports: bool,
        direct_imports: &[&str],
        find_lib: &mut dyn FnMut(&str) -> Option<usize>,
        imports_of: &mut dyn FnMut(&str) -> Vec<String>,
        lib_modules: &mut dyn FnMut(usize) -> Vec<String>,
        has_plugin_root: &mut dyn FnMut(usize, &str) -> bool,
    ) -> Vec<String> {
        if !self_precompile_imports && !self.any_lib_should_precompile {
            return Vec::new();
        }
        let self_li = self_lib.and_then(|(pkg, name)| {
            self.libs.iter().position(|l| l.pkg_key_name == pkg && l.name == name)
        });
        let mut emitted: rustc_hash::FxHashSet<String> = Default::default();
        let mut out: Vec<String> = Vec::new();
        if self_precompile && let Some(s_li) = self_li {
            let mut active: rustc_hash::FxHashSet<String> = Default::default();
            let mut hit_cycle = false;
            let mut t_active: rustc_hash::FxHashSet<String> = Default::default();
            let mut t_cycle = false;
            for &imp in direct_imports {
                let Some(imp_li) = self.get_lib(imp, find_lib) else { continue };
                if imp_li == s_li {
                    let sub = self.compute_mod_dynlib_plugins(
                        imp, s_li, find_lib, imports_of, lib_modules, has_plugin_root, &mut active, &mut hit_cycle,
                    );
                    for p in sub {
                        if emitted.insert(p.clone()) {
                            out.push(p);
                        }
                    }
                } else {
                    let tlibs = self.compute_trans_libs(imp, find_lib, imports_of, &mut t_active, &mut t_cycle);
                    for dep_li in tlibs.into_iter().chain(std::iter::once(imp_li)) {
                        if dep_li != s_li {
                            self.emit_lib_plugins(
                                dep_li, Some(s_li), find_lib, imports_of, lib_modules, has_plugin_root, &mut emitted, &mut out,
                            );
                        }
                    }
                }
            }
        } else if self_precompile_imports {
            let mut imp_libs: Vec<usize> = Vec::new();
            let mut active: rustc_hash::FxHashSet<String> = Default::default();
            let mut hit_cycle = false;
            for &imp in direct_imports {
                let Some(imp_li) = self.get_lib(imp, find_lib) else { continue };
                let tlibs = self.compute_trans_libs(imp, find_lib, imports_of, &mut active, &mut hit_cycle);
                for dep_li in tlibs.into_iter().chain(std::iter::once(imp_li)) {
                    if Some(dep_li) != self_li && !imp_libs.contains(&dep_li) {
                        imp_libs.push(dep_li);
                    }
                }
            }
            for li in imp_libs {
                self.emit_lib_plugins(
                    li, self_li, find_lib, imports_of, lib_modules, has_plugin_root, &mut emitted, &mut out,
                );
            }
        } else {
            let mut imp_libs: Vec<usize> = Vec::new();
            let mut active: rustc_hash::FxHashSet<String> = Default::default();
            let mut hit_cycle = false;
            for &imp in direct_imports {
                let Some(imp_li) = self.get_lib(imp, find_lib) else { continue };
                let plibs = self.compute_precompile_libs(imp, find_lib, imports_of, &mut active, &mut hit_cycle);
                for dep_li in plibs {
                    if Some(dep_li) != self_li && !imp_libs.contains(&dep_li) {
                        imp_libs.push(dep_li);
                    }
                }
                if self.libs[imp_li].should_precompile && Some(imp_li) != self_li && !imp_libs.contains(&imp_li) {
                    imp_libs.push(imp_li);
                }
            }
            for li in imp_libs {
                self.emit_lib_plugins(
                    li, self_li, find_lib, imports_of, lib_modules, has_plugin_root, &mut emitted, &mut out,
                );
            }
        }
        out
    }
}

#[derive(Clone, Copy)]
enum ModRef {
    Seed(usize),
    Lib(usize),
}

/// The module whose initializers leap runs for `plugin`, or why it can't load it.
fn plugin_module<'a>(
    plugin: &'a PluginMeta,
    meta: &WorkspaceMeta,
    cwd: &Path,
    seed_idx: &rustc_hash::FxHashMap<&str, usize>,
    find_ws_lib: &mut dyn FnMut(&str) -> Option<usize>,
) -> Result<&'a String, String> {
    if !plugin.lean { return Err("which is no Lean library or module of the workspace".into()); }
    let Some(PluginModule { name, file }) = &plugin.module else {
        return Err("a Lean library without a module of the library's name, whose initializer Lean would run".into());
    };
    // A plan has one module of a name.
    let of_lib = find_ws_lib(name).map(|i| mod_to_file_path(&meta.libs[i].src_dir, name, "lean"));
    let of_seed = seed_idx.get(name.as_str()).map(|&i| meta.seed_modules[i].file.clone());
    let own = clean_lexical_path(cwd, file);
    if of_lib.is_none() || of_lib.into_iter().chain(of_seed).any(|other| clean_lexical_path(cwd, &other) != own) {
        return Err(format!("whose module `{name}` has the name of another module of the workspace"));
    }
    Ok(name)
}

enum Scanned {
    Ok {
        file: PathBuf,
        is_module: bool,
        imports: Vec<Import>,
    },
    Err(String),
}

/// Resolve a full [`Plan`] from `LakeOptions meta` output by scanning all reachable `.lean` headers in parallel,
/// matching `LakeOptions`'s DFS import order, cycle detection, `requiresModuleSystem` warnings, `kept` root-import
/// retention, and `natives` library grouping. Returns the plan and every source file path read (for `plan_cache`).
/// Source files and exact observations captured while resolving a [`Plan`] from workspace metadata.
pub struct ScannedHeaders {
    pub(crate) taken: i64,
    pub(crate) files: Vec<PathBuf>,
    pub(crate) listed_dirs: Vec<PathBuf>,
    pub(crate) checked_paths: Vec<PathBuf>,
    pub(crate) captured: super::plan_cache::CapturedObs,
}

/// Read `kept_path` (`.lake/leap/dependencies.txt`) once and capture its exact read + stat observation.
fn read_kept_captured(kept_path: &Path) -> (Vec<String>, PathBuf, super::plan_cache::CapturedRead, super::plan_cache::Kind) {
    let kept_abs = std::path::absolute(kept_path).unwrap_or_else(|_| kept_path.to_path_buf());
    let s1 = super::plan_cache::stamp(kept_path);
    let bytes_res = std::fs::read(kept_path);
    let s2 = super::plan_cache::stamp(kept_path);
    let cap_stamp = if s1 == s2 { s1 } else { None };
    let (names, content, stat_kind) = match bytes_res {
        Ok(bytes) => {
            let hash = blake3::hash(&bytes).to_hex().to_string();
            let names = std::str::from_utf8(&bytes)
                .map(|text| text.lines().map(str::to_owned).collect())
                .unwrap_or_default();
            (names, super::plan_cache::Content::Hash(hash), super::plan_cache::Kind::File)
        }
        Err(_) => {
            let k = super::plan_cache::path_kind(kept_path);
            (Vec::new(), super::plan_cache::Content::Kind(k), k)
        }
    };
    (names, kept_abs, super::plan_cache::CapturedRead { stamp: cap_stamp, content }, stat_kind)
}

/// The libraries whose shared library Lean can load for the modules read so far (`Lake.Module.fetchImportLibs`): a precompiled one that a
/// module imports, any when the module's library precompiles its imports, and those that their modules import
/// (`LeanLib.recBuildShared`).
fn shared_libraries(
    meta: &WorkspaceMeta, scanned: &rustc_hash::FxHashMap<String, Scanned>, find_ws_lib: &mut impl FnMut(&str) -> Option<usize>,
) -> Vec<usize> {
    let precompile_imports = meta.libs.iter().map(|lib| lib.precompile_imports)
        .chain(meta.seed_modules.iter().map(|seed| seed.precompile_imports)).any(|all| all);
    let mut found: Vec<usize> = Vec::new();
    for name in scanned.keys() {
        let Some(lib) = find_ws_lib(name) else { continue };
        let precompile = meta.libs[lib].load_order.as_ref().is_some_and(|facts| facts.precompile);
        if (precompile || precompile_imports) && !found.contains(&lib) { found.push(lib); }
    }
    let mut next = 0;
    // Those that one of the modules' libraries has Lean load by name, and those that such a library links by name.
    let named = |names: &[(String, String)]| -> Vec<usize> {
        names.iter().filter_map(|(package, name)| meta.libs.iter().position(|lib| lib.pkg_base_name == *package && lib.name == *name)).collect()
    };
    let owners: rustc_hash::FxHashSet<usize> = scanned.keys().filter_map(|name| find_ws_lib(name)).collect();
    for facts in owners.into_iter().filter_map(|lib| meta.libs[lib].load_order.as_ref()) {
        for lib in named(&facts.loads) { if !found.contains(&lib) { found.push(lib); } }
    }
    while next < found.len() {
        for lib in meta.libs[found[next]].load_order.iter().flat_map(|facts| named(&facts.links)) { if !found.contains(&lib) { found.push(lib); } }
        for (name, _) in meta.libs[found[next]].load_order.iter().flat_map(|facts| &facts.modules) {
            let Some(Scanned::Ok { imports, .. }) = scanned.get(name) else { continue };
            for import in imports {
                if let Some(lib) = find_ws_lib(&import.module) && !found.contains(&lib) { found.push(lib); }
            }
        }
        next += 1;
    }
    found
}

/// Have `natives` say which libraries' native code Lean loads for the modules `planned`, with those none of whose modules is
/// planned, which another's shared library needs.
fn link_natives(natives: &mut Vec<Natives>, tables: Option<&super::load_order::Tables>, planned: &rustc_hash::FxHashSet<&str>) {
    for n in &mut *natives { n.links = false; }
    let Some(tables) = tables else { return };
    let linked = tables.linked(planned);
    for lib in linked.iter().map(|l| &tables.libraries[l]).filter(|lib| lib.natives) {
        if let Some(n) = natives.iter_mut().find(|n| n.package == lib.package && n.library == lib.name) {
            n.links = true;
            continue;
        }
        let standalone = natives.iter().find(|n| n.package == lib.package).and_then(|n| n.standalone.clone());
        natives.push(Natives { package: lib.package.clone(), library: lib.name.clone(), modules: Vec::new(), links: true, standalone });
    }
}

/// The tables for the order in which Lean loads shared libraries for the planned modules `rows`.
fn load_tables(
    meta: &WorkspaceMeta, rows: &[Module], scanned: &rustc_hash::FxHashMap<String, Scanned>, seed_idx: &rustc_hash::FxHashMap<&str, usize>,
    find_ws_lib: &mut impl FnMut(&str) -> Option<usize>,
) -> super::load_order::Tables {
    use super::load_order::{Library, Module, Tables};
    let indices = |names: &[(String, String)]| names.iter()
        .filter_map(|(package, name)| meta.libs.iter().position(|lib| lib.pkg_base_name == *package && lib.name == *name)).collect();
    let mut libraries: Vec<Library> = meta.libs.iter().map(|lib| {
        let facts = lib.load_order.as_ref().expect("the facts of every library");
        Library {
            package: lib.pkg_base_name.clone(), name: lib.name.clone(), shared: facts.shared.clone(), plugin: facts.plugin,
            precompile_modules: lib.precompile, precompile: facts.precompile, precompile_imports: lib.precompile_imports, natives: lib.has_natives,
            links: indices(&facts.links), loads: indices(&facts.loads), ..Default::default()
        }
    }).collect();
    let shared: rustc_hash::FxHashMap<&str, &str> = meta.libs.iter().flat_map(|lib| &lib.load_order.as_ref().expect("its facts").modules)
        .map(|(name, shared)| (name.as_str(), shared.as_str())).collect();
    let mut index: rustc_hash::FxHashMap<&str, usize> = Default::default();
    let mut modules: Vec<Module> = Vec::new();
    for name in rows.iter().map(|row| row.name.as_str()).chain(scanned.keys().map(String::as_str)) {
        if index.contains_key(name) || !matches!(scanned.get(name), Some(Scanned::Ok { .. })) { continue; }
        let library = match (find_ws_lib(name), seed_idx.get(name)) {
            (Some(library), _) => library,
            // An executable's root, of a library of the executable's name.
            (None, Some(&i)) => {
                let seed = &meta.seed_modules[i];
                libraries.push(Library {
                    package: seed.pkg_base_name.clone(), name: seed.lib_name.clone(), precompile_modules: seed.precompile,
                    precompile_imports: seed.precompile_imports, natives: seed.exe_inputs, ..Default::default()
                });
                libraries.len() - 1
            }
            (None, None) => continue,
        };
        index.insert(name, modules.len());
        modules.push(Module { name: name.to_owned(), shared: shared.get(name).copied().unwrap_or(name).to_owned(), library, imports: Vec::new() });
    }
    for module in &mut modules {
        let Some(Scanned::Ok { imports, .. }) = scanned.get(&module.name) else { continue };
        for import in imports {
            if let Some(&i) = index.get(import.module.as_str()) && !module.imports.contains(&i) { module.imports.push(i); }
        }
    }
    for (library, lib) in libraries.iter_mut().zip(&meta.libs) {
        library.modules = lib.load_order.iter().flat_map(|facts| &facts.modules).filter_map(|(name, _)| index.get(name.as_str()).copied()).collect();
    }
    Tables { libraries, modules }
}

pub fn resolve_from_meta(meta: WorkspaceMeta, kept_path: &Path, cwd: &Path) -> Result<(Plan, ScannedHeaders), String> {
    resolve_from_meta_with_kept(meta, kept_path, cwd, None, super::plan_cache::CapturedObs::default())
}

fn resolve_from_meta_with_kept(
    meta: WorkspaceMeta,
    kept_path: &Path,
    cwd: &Path,
    pre_kept: Option<(i64, Vec<String>, PathBuf, super::plan_cache::CapturedRead, super::plan_cache::Kind)>,
    mut captured: super::plan_cache::CapturedObs,
) -> Result<(Plan, ScannedHeaders), String> {
    use rustc_hash::{FxHashMap, FxHashSet};

    let seed_idx: FxHashMap<&str, usize> = meta.seed_modules.iter().enumerate()
        .map(|(i, s)| (s.name.as_str(), i))
        .collect();
    let parsed_libs: Vec<ParsedLib<'_>> = meta.libs.iter().map(|lib| ParsedLib::new_in(lib, cwd)).collect();
    let mut ws_cache: FxHashMap<String, Option<usize>> = FxHashMap::default();
    let mut find_ws_lib = |name: &str| -> Option<usize> {
        if let Some(&cached) = ws_cache.get(name) {
            return cached;
        }
        let parts = split_lean_name(name);
        let found = parsed_libs.iter().position(|lib| lib.is_buildable_module(&parts));
        ws_cache.insert(name.to_owned(), found);
        found
    };

    let file_of = |name: &str, mref: ModRef| -> PathBuf {
        match mref {
            ModRef::Seed(i) => meta.seed_modules[i].file.clone(),
            ModRef::Lib(i) => mod_to_file_path(&meta.libs[i].src_dir, name, "lean"),
        }
    };

    let (scan_started, kept_names, kept_abs, kept_cap, kept_stat) = match pre_kept {
        Some(k) => k,
        None if meta.kept_checked => {
            let t = super::plan_cache::now();
            let abs = std::path::absolute(kept_path).unwrap_or_else(|_| kept_path.to_path_buf());
            let (names, content, st) = match &meta.kept_text {
                Some(text) => {
                    let hash = blake3::hash(text.as_bytes()).to_hex().to_string();
                    let names = text.lines().map(str::to_owned).collect();
                    (names, super::plan_cache::Content::Hash(hash), super::plan_cache::Kind::File)
                }
                None => (
                    Vec::new(),
                    super::plan_cache::Content::Kind(super::plan_cache::Kind::Missing),
                    super::plan_cache::Kind::Missing,
                ),
            };
            (t, names, abs, super::plan_cache::CapturedRead { stamp: None, content }, st)
        }
        None => {
            let t = super::plan_cache::now();
            let (names, abs, cap, st) = read_kept_captured(kept_path);
            (t, names, abs, cap, st)
        }
    };
    captured.read.insert(kept_abs.clone(), kept_cap.clone());
    captured.read.insert(kept_path.to_path_buf(), kept_cap);
    captured.stat.insert(kept_abs, kept_stat);
    captured.stat.insert(kept_path.to_path_buf(), kept_stat);

    // Wave-parallel BFS over target modules (and root modules when `kept` is non-empty) to read and parse
    // every reachable `.lean` header across cores, preserving Lake's lexical `mod.leanFile` paths (workspace
    // and package roots are already resolved by Lake; individual file/directory symlinks are not resolved).
    let mut discovered: FxHashSet<String> = FxHashSet::default();
    let mut frontier: Vec<(String, PathBuf)> = Vec::new();
    let mut read_files: Vec<PathBuf> = Vec::new();
    let enqueue = |name: String, file: PathBuf, discovered: &mut FxHashSet<String>, frontier: &mut Vec<(String, PathBuf)>| {
        if discovered.insert(name.clone()) {
            frontier.push((name, file));
        }
    };

    for t in &meta.targets {
        for name in &t.modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }
    if !kept_names.is_empty() {
        for name in &meta.root_modules {
            let mref = seed_idx.get(name.as_str()).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib));
            if let Some(mref) = mref {
                let file = file_of(name, mref);
                enqueue(name.clone(), file, &mut discovered, &mut frontier);
            }
        }
    }

    let search_path: Vec<String> = match meta.headers {
        Headers::Sources => Vec::new(),
        Headers::SourcesElseBuilds | Headers::Builds => lean_path(&meta.env),
    };
    let pinned = match meta.headers {
        Headers::Builds => pinned_dirs(&meta.git_checkouts, cwd),
        Headers::Sources | Headers::SourcesElseBuilds => Vec::new(),
    };
    // A module's file and header by stock's build of it, when that is what `lean` has.
    let by_build = |name: &str, source: &Path| -> Option<Scanned> {
        let gone = !source.is_file();
        if !gone && meta.headers != Headers::Builds { return None; }
        let olean = super::lsp_env::find_olean(name, &search_path, &[]).filter(|olean| olean.is_file())?;
        if !gone && built_from(name, source, &olean, &pinned) { return None; }
        let (is_module, imports) = crate::elab::lean_meta::stock_header(&olean).ok()?;
        Some(Scanned::Ok { file: if gone { olean } else { source.to_path_buf() }, is_module, imports })
    };
    let precompile_lib_infos: Vec<PrecompileLibInfo<'_>> = meta
        .libs
        .iter()
        .map(|l| PrecompileLibInfo {
            pkg_key_name: l.pkg_key_name.as_str(),
            name: l.name.as_str(),
            should_precompile: l.precompile || l.precompile_library,
            is_plugin: l.is_plugin,
            root: l.is_plugin.then(|| l.roots.first().map(String::as_str)).flatten(),
        })
        .collect();
    let any_lib_should_precompile = precompile_lib_infos.iter().any(|l| l.should_precompile);
    let mut expanded_shared_libs: FxHashSet<usize> = FxHashSet::default();
    let mut expanded_lib_modules: FxHashMap<usize, Vec<String>> = FxHashMap::default();
    let mut mods_by_lib: FxHashMap<usize, Vec<String>> = FxHashMap::default();
    let mut pending_shared_libs: Vec<usize> = Vec::new();
    let mut scan_listed_dirs: Vec<PathBuf> = Vec::new();
    let mut scan_checked_paths: Vec<PathBuf> = Vec::new();

    let mut scanned: FxHashMap<String, Scanned> = FxHashMap::default();
    let loads = meta.libs.iter().any(|lib| lib.load_order.is_some());
    let mut whole: FxHashSet<usize> = FxHashSet::default();
    loop {
        if frontier.is_empty() {
            // Lean can load the shared library of a library's Lean code, and with it those of all that its modules import: the
            // order takes the imports of all its modules, also of those that nothing in the plan imports.
            if loads {
                for lib in shared_libraries(&meta, &scanned, &mut find_ws_lib) {
                    if !whole.insert(lib) { continue; }
                    for (name, _) in meta.libs[lib].load_order.iter().flat_map(|facts| &facts.modules) {
                        if find_ws_lib(name) == Some(lib) {
                            enqueue(name.clone(), file_of(name, ModRef::Lib(lib)), &mut discovered, &mut frontier);
                        }
                    }
                }
            }
            if frontier.is_empty() { break; }
        }
        let batch = std::mem::take(&mut frontier);
        for (_, file) in &batch {
            read_files.push(clean_lexical_path(cwd, file));
        }
        let results: Vec<(String, PathBuf, super::plan_cache::CapturedRead, Scanned)> = super::par::map(&batch, |(name, file)| {
            let abs = clean_lexical_path(cwd, file);
            let s1 = super::plan_cache::stamp(&abs);
            let bytes_res = std::fs::read(&abs);
            let s2 = super::plan_cache::stamp(&abs);
            let cap_stamp = if s1 == s2 { s1 } else { None };
            let (content, res) = match bytes_res {
                Err(e) => (
                    super::plan_cache::Content::Kind(super::plan_cache::path_kind(&abs)),
                    Scanned::Err(format!("{}: {e}", file.display())),
                ),
                Ok(bytes) => {
                    let parsed = std::str::from_utf8(&bytes).map(lake_imports);
                    let content = super::plan_cache::Content::Header(format!("{parsed:?}"));
                    let scanned = match parsed {
                        Err(e) => Scanned::Err(format!("{}: {e}", file.display())),
                        Ok(Err((pos, msg))) => {
                            let text = std::str::from_utf8(&bytes).expect("valid utf8");
                            let (line, col) = line_col(text, pos);
                            Scanned::Err(format!("{}:{line}:{col}: {msg}", file.display()))
                        }
                        Ok(Ok((is_module, imports))) => Scanned::Ok { file: abs.clone(), is_module, imports },
                    };
                    (content, scanned)
                }
            };
            let res = by_build(name, &abs).unwrap_or(res);
            (name.clone(), abs, super::plan_cache::CapturedRead { stamp: cap_stamp, content }, res)
        });
        for (name, abs, cap, res) in results {
            captured.read.insert(abs, cap);
            if let Scanned::Ok { ref imports, .. } = res {
                let (m_lib, m_precompile_imports, plugins) = match seed_idx.get(name.as_str()) {
                    Some(&i) => {
                        let s = &meta.seed_modules[i];
                        let li = meta.libs.iter().position(|l| l.pkg_key_name == s.pkg_key_name && l.name == s.lib_name);
                        (li, s.precompile || s.precompile_imports, &s.plugins[..])
                    }
                    None => match find_ws_lib(&name) {
                        Some(i) => {
                            let l = &meta.libs[i];
                            (Some(i), l.precompile || l.precompile_imports, &l.plugins[..])
                        }
                        None => (None, false, &[][..]),
                    },
                };
                let plugins: Vec<&String> = plugins.iter().filter_map(|p| plugin_module(p, &meta, cwd, &seed_idx, &mut find_ws_lib).ok()).collect();
                for module in imports.iter().map(|i| &i.module).chain(plugins) {
                    if !discovered.contains(module)
                        && let Some(lib_i) = find_ws_lib(module)
                    {
                        let file = file_of(module, ModRef::Lib(lib_i));
                        enqueue(module.clone(), file, &mut discovered, &mut frontier);
                    }
                }
                if any_lib_should_precompile || m_precompile_imports || !expanded_shared_libs.is_empty() {
                    if let Some(li) = m_lib && !expanded_shared_libs.contains(&li) {
                        mods_by_lib.entry(li).or_default().push(name.clone());
                    }
                    let in_expanded = m_lib.is_some_and(|li| expanded_shared_libs.contains(&li));
                    for imp in imports {
                        let Some(imp_li) = find_ws_lib(&imp.module) else { continue };
                        if Some(imp_li) != m_lib
                            && (precompile_lib_infos[imp_li].should_precompile || m_precompile_imports || in_expanded)
                            && expanded_shared_libs.insert(imp_li)
                        {
                            pending_shared_libs.push(imp_li);
                        }
                    }
                }
            }
            scanned.insert(name, res);
        }
        // Discover local modules (`LeanLib.recCollectLocalModules`) and plugin roots of every library
        // needed as a shared dependency (`imp.lib:shared`). Each library is expanded at most once.
        while let Some(li) = pending_shared_libs.pop() {
            if let Some(already) = mods_by_lib.remove(&li) {
                for m in already {
                    if let Some(Scanned::Ok { imports, .. }) = scanned.get(&m) {
                        for imp in imports {
                            if let Some(imp_li) = find_ws_lib(&imp.module)
                                && imp_li != li
                                && expanded_shared_libs.insert(imp_li)
                            {
                                pending_shared_libs.push(imp_li);
                            }
                        }
                    }
                }
            }
            let lib = &meta.libs[li];
            let mut mods = collect_lib_modules(
                lib,
                cwd,
                true,
                &mut scan_listed_dirs,
                &mut captured,
                &mut scan_checked_paths,
            )
            .unwrap_or_else(|| lib.roots.clone());
            expanded_lib_modules.insert(li, mods.clone());
            if let Some(root) = precompile_lib_infos[li].root
                && find_ws_lib(root) == Some(li)
                && !mods.iter().any(|m| m == root)
            {
                mods.push(root.to_owned());
            }
            for m in mods {
                if discovered.contains(&m) {
                    continue;
                }
                let file = file_of(&m, ModRef::Lib(li));
                let abs = clean_lexical_path(cwd, &file);
                if abs.is_file() || by_build(&m, &abs).is_some() {
                    enqueue(m, file, &mut discovered, &mut frontier);
                } else {
                    // Record absence so creating the library module later invalidates the plan cache.
                    captured.read.entry(abs.clone()).or_insert_with(|| super::plan_cache::CapturedRead {
                        stamp: super::plan_cache::stamp(&abs),
                        content: super::plan_cache::Content::Kind(super::plan_cache::path_kind(&abs)),
                    });
                }
            }
        }
    }
    if !read_files.is_empty() {
        let refs: Vec<&PathBuf> = read_files.iter().collect();
        let reals = super::plan_cache::canonicalize_paths(&refs);
        for (abs, real) in read_files.iter().zip(reals) {
            captured.real.entry(abs.clone()).or_insert(real);
        }
    }

    // `rootImports`: external modules transitively imported by any root module (ignoring header errors).
    let mut imported: FxHashSet<String> = FxHashSet::default();
    if !kept_names.is_empty() {
        let mut seen: FxHashSet<String> = FxHashSet::default();
        let mut stack: Vec<(String, bool)> = meta.root_modules.iter().rev().map(|m| (m.clone(), true)).collect();
        while let Some((name, is_seed)) = stack.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let pkg_base = if is_seed && let Some(&si) = seed_idx.get(name.as_str()) {
                meta.seed_modules[si].pkg_base_name.as_str()
            } else if let Some(li) = find_ws_lib(&name) {
                meta.libs[li].pkg_base_name.as_str()
            } else {
                continue;
            };
            if pkg_base != meta.root_base_name {
                imported.insert(name.clone());
            }
            if let Some(Scanned::Ok { imports, .. }) = scanned.get(&name) {
                for imp in imports {
                    if !seen.contains(&imp.module) && find_ws_lib(&imp.module).is_some() {
                        stack.push((imp.module.clone(), false));
                    }
                }
            }
        }
    }

    // Deterministic DFS matching `LakeOptions.visit`: post-order emit, cycle check, Lake warnings.
    let mut done: FxHashSet<String> = FxHashSet::default();
    let mut rows: Vec<Module> = Vec::new();
    let mut row_natives: Vec<Option<(String, String)>> = Vec::new();

    let mut precompile_resolver = PrecompileResolver::new(&precompile_lib_infos);

    #[allow(clippy::too_many_arguments)]
    fn visit(
        name: &str,
        is_seed: bool,
        meta: &WorkspaceMeta,
        parsed_libs: &[ParsedLib<'_>],
        precompile_resolver: &mut PrecompileResolver<'_>,
        expanded_lib_modules: &FxHashMap<usize, Vec<String>>,
        cwd: &Path,
        seed_idx: &FxHashMap<&str, usize>,
        find_ws_lib: &mut dyn FnMut(&str) -> Option<usize>,
        scanned: &FxHashMap<String, Scanned>,
        visiting: &mut FxHashSet<String>,
        done: &mut FxHashSet<String>,
        rows: &mut Vec<Module>,
        row_natives: &mut Vec<Option<(String, String)>>,
    ) -> Result<(), String> {
        if done.contains(name) {
            return Ok(());
        }
        if visiting.contains(name) {
            return Err(format!("import cycle at {name}"));
        }
        let mref = if is_seed {
            seed_idx.get(name).map(|&i| ModRef::Seed(i))
                .or_else(|| find_ws_lib(name).map(ModRef::Lib))
        } else {
            find_ws_lib(name).map(ModRef::Lib)
        }.ok_or_else(|| format!("unknown module {name}"))?;

        let (file, is_module, imports) = match scanned.get(name) {
            Some(Scanned::Ok { file, is_module, imports }) => (file.clone(), *is_module, imports.clone()),
            Some(Scanned::Err(e)) => return Err(e.clone()),
            None => return Err(format!("missing header scan for {name}")),
        };

        let (pkg_id, pkg_key_name, lib_name, rel_file, settings, lean_args, weak_lean_args, server_options, precompile, precompile_imports, allow_non_modules, native, plugins) = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                let server_options = s.server_options.as_ref().filter(|so| so.get() != s.settings.get()).cloned();
                (
                    s.pkg_id.clone(),
                    s.pkg_key_name.as_str(),
                    s.lib_name.as_str(),
                    s.rel_file.clone(),
                    s.settings.clone(),
                    s.lean_args.clone(),
                    s.weak_lean_args.clone(),
                    server_options,
                    s.precompile,
                    s.precompile_imports,
                    s.allow_non_modules,
                    s.native.clone(),
                    &s.plugins,
                )
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                let lean_file = mod_to_file_path(&lib.src_dir, name, "lean");
                let rel_file = rel_path_from(&lib.pkg_dir, &lean_file);
                let server_options = lib.server_options.as_ref().filter(|so| so.get() != lib.settings.get()).cloned();
                (
                    lib.pkg_id.clone(),
                    lib.pkg_key_name.as_str(),
                    lib.name.as_str(),
                    rel_file,
                    lib.settings.clone(),
                    lib.lean_args.clone(),
                    lib.weak_lean_args.clone(),
                    server_options,
                    lib.precompile,
                    lib.precompile_imports,
                    lib.allow_non_modules,
                    lib.native.clone(),
                    &lib.plugins,
                )
            }
        };

        let by_src_owner = if let Some((owner_li, owner_parts)) = find_ws_lib_by_src(&file, parsed_libs, cwd) {
            let name_parts = split_lean_name(name);
            let owner_refs: Vec<&str> = owner_parts.iter().map(String::as_str).collect();
            if owner_refs == name_parts && find_ws_lib(name) == Some(owner_li) {
                match mref {
                    ModRef::Lib(li) => li == owner_li,
                    ModRef::Seed(si) => {
                        let s = &meta.seed_modules[si];
                        let lib = &meta.libs[owner_li];
                        s.pkg_base_name == lib.pkg_base_name
                            && s.lib_name == lib.name
                            && s.settings.get() == lib.settings.get()
                            && s.lean_args == lib.lean_args
                            && s.weak_lean_args == lib.weak_lean_args
                            && s.precompile == lib.precompile
                            && s.allow_non_modules == lib.allow_non_modules
                            && s.has_natives == lib.has_natives
                            && s.server_options.as_ref().map(|v| v.get())
                                == lib.server_options.as_ref().map(|v| v.get())
                    }
                }
            } else {
                false
            }
        } else {
            false
        };

        visiting.insert(name.to_owned());
        let mut warnings = Vec::new();
        for imp in &imports {
            if let Some(dep_li) = find_ws_lib(&imp.module) {
                let dep_lib = &meta.libs[dep_li];
                if !is_module && !allow_non_modules && dep_lib.requires_module_system {
                    let msg = if pkg_key_name == dep_lib.pkg_key_name {
                        format!("warning: {rel_file}: missing `module` header as required by the `requiresModuleSystem` option")
                    } else {
                        format!(
                            "warning: {rel_file}: imports `{}` from package `{}`, which is designed for use with the module system; consider adding `module` to the start of this file",
                            imp.module, dep_lib.pkg_pretty_name
                        )
                    };
                    warnings.push(msg);
                }
                visit(&imp.module, false, meta, parsed_libs, precompile_resolver, expanded_lib_modules, cwd, seed_idx, find_ws_lib, scanned, visiting, done, rows, row_natives)?;
            }
        }
        let mut loaded = Vec::new();
        for p in plugins {
            match plugin_module(p, meta, cwd, seed_idx, find_ws_lib) {
                Ok(module) => loaded.push(module.clone()),
                Err(why) => {
                    let library = match mref { ModRef::Seed(i) => &meta.seed_modules[i].lib_name, ModRef::Lib(i) => &meta.libs[i].name };
                    let warning = format!("warning: {library}: leap can't load the plugin `{}`, {why}; the library is built without it", p.name);
                    // Once for the library, at the first of its modules.
                    if !rows.iter().any(|m| m.warnings.contains(&warning)) { warnings.push(warning); }
                }
            }
        }
        let direct: Vec<&str> = imports.iter().map(|i| i.module.as_str()).collect();
        let imp_plugins = precompile_resolver.plugins_for(
            Some((pkg_key_name, lib_name)),
            precompile,
            precompile_imports,
            &direct,
            find_ws_lib,
            &mut |m| match scanned.get(m) {
                Some(Scanned::Ok { imports, .. }) => imports.iter().map(|i| i.module.clone()).collect(),
                _ => Vec::new(),
            },
            &mut |li| expanded_lib_modules.get(&li).cloned().unwrap_or_else(|| meta.libs[li].roots.clone()),
            &mut |_, root| scanned.contains_key(root),
        );
        for p in imp_plugins {
            if !loaded.contains(&p) {
                loaded.push(p);
            }
        }
        let plugins = loaded;
        for root in &plugins {
            visit(root, false, meta, parsed_libs, precompile_resolver, expanded_lib_modules, cwd, seed_idx, find_ws_lib, scanned, visiting, done, rows, row_natives)?;
        }
        visiting.remove(name);
        done.insert(name.to_owned());
        let native_owner = match mref {
            ModRef::Seed(i) => {
                let s = &meta.seed_modules[i];
                if let Some(lib) = meta.libs.iter().find(|l| l.pkg_base_name == s.pkg_base_name && l.name == s.lib_name) {
                    lib.has_natives.then(|| (lib.pkg_base_name.clone(), lib.name.clone()))
                } else if s.exe_inputs {
                    Some((s.pkg_base_name.clone(), s.lib_name.clone()))
                } else {
                    // An executable's root that a library of its package has too: another package's may have one of the name.
                    let parts = split_lean_name(name);
                    parsed_libs.iter().find(|l| l.lib.pkg_base_name == s.pkg_base_name && l.is_buildable_module(&parts))
                        .and_then(|l| l.lib.has_natives.then(|| (l.lib.pkg_base_name.clone(), l.lib.name.clone())))
                }
            }
            ModRef::Lib(i) => {
                let lib = &meta.libs[i];
                lib.has_natives.then(|| (lib.pkg_base_name.clone(), lib.name.clone()))
            }
        };
        row_natives.push(native_owner);
        rows.push(Module {
            name: name.to_owned(),
            file,
            package: pkg_id,
            module: is_module,
            imports,
            plugins,
            settings,
            precompile,
            warnings,
            olean: None,
            lean_args,
            weak_lean_args,
            server_options,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner,
            given_imports: false,
            given_module: false,
            native,
        });
        Ok(())
    }

    let mut visiting: FxHashSet<String> = FxHashSet::default();
    for t in &meta.targets {
        for name in &t.modules {
            visit(name, true, &meta, &parsed_libs, &mut precompile_resolver, &expanded_lib_modules, cwd, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows, &mut row_natives)?;
        }
    }
    for name in &kept_names {
        let Some(li) = find_ws_lib(name) else { continue };
        if meta.libs[li].pkg_base_name == meta.root_base_name || !imported.contains(name) {
            continue;
        }
        let prev_len = rows.len();
        visiting.clear();
        if visit(name, false, &meta, &parsed_libs, &mut precompile_resolver, &expanded_lib_modules, cwd, &seed_idx, &mut find_ws_lib, &scanned, &mut visiting, &mut done, &mut rows, &mut row_natives).is_err() {
            for dropped in rows.drain(prev_len..) {
                done.remove(&dropped.name);
            }
            row_natives.drain(prev_len..);
        }
    }

    // What the planned modules' libraries need first.
    let needs: FxHashMap<(&str, &str), &NeedsMeta> = meta.needs.iter().map(|n| ((n.package.as_str(), n.library.as_str()), n)).collect();
    let mut waiting: Vec<(&NeedsMeta, Vec<String>)> = Vec::new();
    for row in rows.iter().filter(|_| !needs.is_empty()) {
        let owner = match seed_idx.get(row.name.as_str()) {
            Some(&i) => (meta.seed_modules[i].pkg_base_name.as_str(), meta.seed_modules[i].lib_name.as_str()),
            None => {
                let i = find_ws_lib(&row.name).expect("a planned module's library");
                (meta.libs[i].pkg_base_name.as_str(), meta.libs[i].name.as_str())
            }
        };
        let Some(&n) = needs.get(&owner) else { continue };
        match waiting.iter_mut().find(|(m, _)| std::ptr::eq(*m, n)) {
            Some((_, waiting)) => waiting.push(row.name.clone()),
            None => waiting.push((n, vec![row.name.clone()])),
        }
    }
    let planned_needs = waiting.into_iter().map(|(n, waiting)| {
        let mut builds: Vec<(Vec<String>, Vec<&str>)> = Vec::new();
        for (target, root) in &n.targets {
            let root = root.as_deref();
            let i = builds.iter().position(|(_, roots)| root.is_none_or(|root| !roots.contains(&root))).unwrap_or_else(|| {
                builds.push(Default::default());
                builds.len() - 1
            });
            builds[i].0.push(target.clone());
            builds[i].1.extend(root);
        }
        Needs { waiting, builds: builds.into_iter().map(|(targets, _)| targets).collect() }
    }).collect();

    // Group planned modules whose library has native inputs (`hasNatives`).
    let standalone_by_pkg: FxHashMap<&str, StandaloneNativePkg> = meta
        .packages
        .iter()
        .filter_map(|p| p.standalone.as_ref().map(|s| (p.base_name.as_str(), s.clone())))
        .collect();
    let mut natives: Vec<Natives> = Vec::new();
    for (row, owner) in rows.iter().zip(row_natives.into_iter()) {
        let Some((package, library)) = owner else { continue };
        if let Some(entry) = natives.iter_mut().find(|n| n.package == package && n.library == library) {
            entry.modules.push(row.name.clone());
        } else {
            let standalone = standalone_by_pkg.get(package.as_str()).cloned();
            natives.push(Natives {
                package,
                library,
                modules: vec![row.name.clone()],
                links: false,
                standalone,
            });
        }
    }

    let resolved_lib_plugins: Vec<Vec<String>> = meta
        .libs
        .iter()
        .map(|l| l.plugins.iter().filter_map(|p| plugin_module(p, &meta, cwd, &seed_idx, &mut find_ws_lib).ok().cloned()).collect())
        .collect();
    let resolved_exe_plugins: Vec<Vec<String>> = meta
        .exes
        .iter()
        .map(|e| e.root.plugins.iter().filter_map(|p| plugin_module(p, &meta, cwd, &seed_idx, &mut find_ws_lib).ok().cloned()).collect())
        .collect();
    let root_plugins: Vec<String> = meta
        .root_plugins
        .iter()
        .filter_map(|p| plugin_module(p, &meta, cwd, &seed_idx, &mut find_ws_lib).ok().cloned())
        .collect();

    let workspace = WorkspaceLayout::from_parts(
        &meta.packages,
        &meta.libs,
        &meta.exes,
        &meta.root_plugins,
        Some((&resolved_lib_plugins, &resolved_exe_plugins, root_plugins)),
    );
    let load_tables = loads.then(|| load_tables(&meta, &rows, &scanned, &seed_idx, &mut find_ws_lib));
    let planned: FxHashSet<&str> = rows.iter().map(|row| row.name.as_str()).collect();
    link_natives(&mut natives, load_tables.as_ref(), &planned);

    let plan = Plan {
        package_of: Default::default(),
        load_tables,
        root: meta.root,
        targets: meta.targets,
        modules: rows,
        env: meta.env,
        natives,
        leap_only: false,
        olean_only: false,
        custom_targets: meta.custom_targets,
        elab_only_targets: meta.elab_only_targets,
        needs: planned_needs,
        native_files: None,
        root_lean_options: meta.root_lean_options.filter(|o| o.get() != "[]"),
        root_lean_args: meta.root_lean_args,
        more_global_server_args: meta.more_global_server_args,
        root_server_options: meta.root_server_options.filter(|so| so.get() != "[]"),
        git_checkouts: meta.git_checkouts,
        lean_version: lean_rt::patches::active().version.to_owned(),
        workspace,
        source_hash: None,
    };
    Ok((
        plan,
        ScannedHeaders {
            taken: scan_started,
            files: read_files,
            listed_dirs: scan_listed_dirs,
            checked_paths: scan_checked_paths,
            captured,
        },
    ))
}

/// Outcome of resolving CLI targets directly from a cached [`WorkspaceCatalog`].
pub enum CatalogResolve {
    Resolved {
        plan: Plan,
        plan_bytes: Vec<u8>,
        scanned: ScannedHeaders,
        listed_dirs: Vec<PathBuf>,
        checked_paths: Vec<PathBuf>,
        real_paths: Vec<PathBuf>,
    },
    UnknownTarget,
    Failed(String),
    Fallback,
}

/// Whether `s` is a plain ASCII Lean identifier component that `Lean.Name.toString` never wraps in `«...»`.
fn is_plain_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else { return false };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
}

/// Whether `s` is a plain dot-separated Lean module name (`A.B.C`) requiring no guillemet escaping.
fn is_plain_name(s: &str) -> bool {
    !s.is_empty() && s.split('.').all(is_plain_ident)
}

/// Join `path` onto `base` matching `Lake.joinRelative` without collapsing `.`, `..`, `//`, or trailing `/`.
/// Returns `None` if `base` or `path` contains `.` (other than `path == "."`), `..`, `//`, or a trailing `/`
/// so the caller falls back to `LakeOptions`, preserving exact Linux / `LakeOptions.resolveFileModule?` parity.
fn join_clean_path(base: &Path, path: &Path) -> Option<PathBuf> {
    let is_clean = |s: &str| {
        !s.is_empty()
            && !s.contains("//")
            && (s == "/" || !s.ends_with('/'))
            && !s.split('/').any(|seg| seg == "." || seg == "..")
    };
    let p = path.to_str()?;
    if path.is_absolute() {
        return is_clean(p).then(|| PathBuf::from(p));
    }
    let b = base.to_str()?;
    if !is_clean(b) {
        return None;
    }
    if p == "." {
        return Some(PathBuf::from(b));
    }
    if !is_clean(p) {
        return None;
    }
    if b == "/" {
        Some(PathBuf::from(format!("/{p}")))
    } else {
        Some(PathBuf::from(format!("{b}/{p}")))
    }
}

/// Walk `dir` matching `Lean.forEachModuleInDir`, appending discovered module names prefixed by `prefix` into `out`
/// and recording every directory listed in `listed_dirs` and every child stat in `checked_paths`.
/// Returns `Ok(true)` on success, `Ok(false)` if any filename component needs full Lean name escaping (caller should
/// fall back to `LakeOptions`), or `Err(())` if `dir` could not be read.
fn kind_of_metadata(m: &std::io::Result<std::fs::Metadata>) -> super::plan_cache::Kind {
    match m {
        Ok(m) if m.file_type().is_symlink() => super::plan_cache::Kind::Symlink,
        Ok(m) if m.is_file() => super::plan_cache::Kind::File,
        Ok(m) if m.is_dir() => super::plan_cache::Kind::Dir,
        Ok(_) => super::plan_cache::Kind::Other,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => super::plan_cache::Kind::Missing,
        Err(_) => super::plan_cache::Kind::Other,
    }
}

fn walk_modules_in_dir(
    dir: &Path,
    prefix: &str,
    out: &mut Vec<String>,
    listed_dirs: &mut Vec<PathBuf>,
    captured: &mut super::plan_cache::CapturedObs,
    checked_paths: &mut Vec<PathBuf>,
) -> Result<bool, ()> {
    let rd = std::fs::read_dir(dir).map_err(|_| ())?;
    listed_dirs.push(dir.to_path_buf());
    let mut raw_names: Vec<std::ffi::OsString> = Vec::new();
    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    for entry in rd {
        let entry = entry.map_err(|_| ())?;
        let raw = entry.file_name();
        let Some(name) = raw.to_str().map(str::to_owned) else { return Ok(false) };
        raw_names.push(raw);
        entries.push((name, entry.path()));
    }
    captured
        .listed
        .entry(dir.to_path_buf())
        .or_insert_with(|| Some(super::plan_cache::hash_dir_entries(&mut raw_names)));
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (name, path) in entries {
        checked_paths.push(path.clone());
        let meta_res = std::fs::metadata(&path);
        let lmeta_res = std::fs::symlink_metadata(&path);
        captured.stat.entry(path.clone()).or_insert_with(|| kind_of_metadata(&meta_res));
        captured.lstat.entry(path.clone()).or_insert_with(|| kind_of_metadata(&lmeta_res));
        let Ok(meta) = meta_res else { continue };
        if meta.is_dir() {
            if !is_plain_ident(&name) {
                return Ok(false);
            }
            let next_prefix = if prefix.is_empty() { name } else { format!("{prefix}.{name}") };
            if !walk_modules_in_dir(&path, &next_prefix, out, listed_dirs, captured, checked_paths)? {
                return Ok(false);
            }
        } else if let Some(stem) = name.strip_suffix(".lean") {
            if !is_plain_ident(stem) {
                return Ok(false);
            }
            let full = if prefix.is_empty() { stem.to_owned() } else { format!("{prefix}.{stem}") };
            out.push(full);
        }
    }
    Ok(true)
}

/// Expand `globs` under `src_dir` matching `Lake.LeanLib.getModuleArray`. When `ignore_missing_dir` is true (as in
/// `LakeOptions.rootModules`), unreadable glob directories are skipped (after recording their stat in `checked_paths`);
/// otherwise they trigger `None` so the caller falls back to `LakeOptions`.
fn collect_glob_modules(
    src_dir: &Path,
    globs: &[GlobMeta],
    cwd: &Path,
    ignore_missing_dir: bool,
    listed_dirs: &mut Vec<PathBuf>,
    captured: &mut super::plan_cache::CapturedObs,
    checked_paths: &mut Vec<PathBuf>,
) -> Option<Vec<String>> {
    let src_dir = join_clean_path(cwd, src_dir)?;
    let mut mods = Vec::new();
    for g in globs {
        match g.kind.as_str() {
            "one" => mods.push(g.name.clone()),
            "submodules" | "andSubmodules" => {
                if g.kind == "andSubmodules" {
                    mods.push(g.name.clone());
                }
                let parts = split_lean_name(&g.name);
                let mut dir = src_dir.clone();
                for part in &parts {
                    dir.push(part);
                }
                checked_paths.push(dir.clone());
                captured.stat.entry(dir.clone()).or_insert_with(|| kind_of_metadata(&std::fs::metadata(&dir)));
                captured.lstat.entry(dir.clone()).or_insert_with(|| kind_of_metadata(&std::fs::symlink_metadata(&dir)));
                match walk_modules_in_dir(&dir, &g.name, &mut mods, listed_dirs, captured, checked_paths) {
                    Ok(true) => {}
                    Ok(false) => return None,
                    Err(()) if ignore_missing_dir => {
                        listed_dirs.push(dir.clone());
                        captured.listed.entry(dir).or_insert(None);
                    }
                    Err(()) => return None,
                }
            }
            _ => return None,
        }
    }
    Some(mods)
}

fn collect_lib_modules(
    lib: &LibMeta,
    cwd: &Path,
    ignore_missing_dir: bool,
    listed_dirs: &mut Vec<PathBuf>,
    captured: &mut super::plan_cache::CapturedObs,
    checked_paths: &mut Vec<PathBuf>,
) -> Option<Vec<String>> {
    collect_glob_modules(&lib.src_dir, &lib.globs, cwd, ignore_missing_dir, listed_dirs, captured, checked_paths)
}

/// Synthesize the exact `SeedModuleMeta` for `mod_name` belonging to library `lib`, matching `LakeOptions.seedModJ`.
/// The modules of the targets at `elab_only` (which build no IR) that no other target builds IR for.
fn elab_only_modules(targets: &[Target], elab_only: &[usize]) -> Vec<String> {
    let ir: rustc_hash::FxHashSet<&str> = targets
        .iter()
        .enumerate()
        .filter(|(i, _)| !elab_only.contains(i))
        .flat_map(|(_, t)| t.modules.iter().map(String::as_str))
        .collect();
    elab_only.iter().flat_map(|&i| &targets[i].modules).filter(|m| !ir.contains(m.as_str())).cloned().collect()
}

fn seed_from_lib(lib: &LibMeta, mod_name: &str) -> SeedModuleMeta {
    let file = mod_to_file_path(&lib.src_dir, mod_name, "lean");
    let rel_file = rel_path_from(&lib.pkg_dir, &file);
    SeedModuleMeta {
        name: mod_name.to_owned(),
        file,
        rel_file,
        pkg_id: lib.pkg_id.clone(),
        pkg_base_name: lib.pkg_base_name.clone(),
        pkg_key_name: lib.pkg_key_name.clone(),
        pkg_pretty_name: lib.pkg_pretty_name.clone(),
        lib_name: lib.name.clone(),
        settings: lib.settings.clone(),
        lean_args: lib.lean_args.clone(),
        weak_lean_args: lib.weak_lean_args.clone(),
        server_options: lib.server_options.clone(),
        precompile: lib.precompile,
        precompile_imports: lib.precompile_imports,
        allow_non_modules: lib.allow_non_modules,
        requires_module_system: lib.requires_module_system,
        has_natives: lib.has_natives,
        plugins: lib.plugins.clone(),
        exe_inputs: false,
        native: lib.native.clone(),
    }
}

/// Match `Lake.Workspace.findModuleBySrc?` against `catalog`, returning `(mod_name, exact_seed)` for the matched
/// library or executable. Returns `Some(None)` if `path` is definitely outside every library/exe, `Some(Some(...))`
/// on a clean match, or `None` if an unusual component requires falling back to `LakeOptions`.
fn find_module_by_src<'a>(
    catalog: &'a WorkspaceCatalog,
    parsed_libs: &[ParsedLib<'a>],
    path: &Path,
    cwd: &Path,
) -> Option<Option<(String, SeedModuleMeta)>> {
    let path_clean = join_clean_path(cwd, path)?;
    let path_stem = path_clean.with_extension("");
    for pkg in &catalog.packages {
        // `Package.findModuleBySrc?`: `leanLibs.findSomeRev?` (already stored reversed in `catalog.libs`) then `leanExes.findSomeRev?`.
        for plib in parsed_libs.iter().filter(|l| l.lib.pkg_base_name == pkg.base_name) {
            let src_dir = join_clean_path(cwd, &plib.lib.src_dir)?;
            if let Ok(rel) = path_clean.strip_prefix(&src_dir) {
                let Some(rel_str) = rel.to_str() else { return None };
                let Some(without_ext) = rel_str.strip_suffix(".lean") else { continue };
                let parts: Vec<&str> = without_ext.split('/').filter(|s| !s.is_empty()).collect();
                if parts.is_empty() {
                    continue;
                }
                if !parts.iter().all(|c| is_plain_ident(c)) {
                    return None;
                }
                if plib.is_buildable_module(&parts) {
                    let mod_name = parts.join(".");
                    let seed = seed_from_lib(plib.lib, &mod_name);
                    return Some(Some((mod_name, seed)));
                }
            }
        }
        for exe in catalog.exes.iter().filter(|e| e.pkg_base_name == pkg.base_name) {
            let exe_stem = join_clean_path(cwd, &exe.root_src_stem)?;
            if path_stem == exe_stem {
                return Some(Some((exe.root.name.clone(), exe.root.clone())));
            }
        }
    }
    Some(None)
}

/// Resolve `LakeOptions.options` rows directly from `catalog` for `modules`, returning `None` if any
/// module is not found in `catalog` (so callers fall back to `LakeOptions`).
pub(crate) fn lake_options_from_catalog(
    catalog: &WorkspaceCatalog,
    modules: &[&str],
) -> Option<serde_json::Map<String, serde_json::Value>> {
    let parsed_libs: Vec<ParsedLib<'_>> = catalog.libs.iter().map(ParsedLib::new).collect();
    let mut rows = serde_json::Map::with_capacity(modules.len());
    for &mod_name in modules {
        let (_, seed) = find_target_module(catalog, &parsed_libs, mod_name)?;
        let settings: serde_json::Value = serde_json::from_str(seed.settings.get()).ok()?;
        let mut obj = serde_json::Map::new();
        obj.insert(String::from("settings"), settings);
        obj.insert(
            String::from("package"),
            match seed.pkg_id {
                Some(id) => serde_json::Value::String(id),
                None => serde_json::Value::Null,
            },
        );
        obj.insert(String::from("precompile"), serde_json::Value::Bool(seed.precompile));
        if !seed.lean_args.is_empty() {
            obj.insert(
                String::from("leanArgs"),
                serde_json::Value::Array(seed.lean_args.into_iter().map(serde_json::Value::String).collect()),
            );
        }
        if !seed.weak_lean_args.is_empty() {
            obj.insert(
                String::from("weakLeanArgs"),
                serde_json::Value::Array(seed.weak_lean_args.into_iter().map(serde_json::Value::String).collect()),
            );
        }
        rows.insert(mod_name.to_owned(), serde_json::Value::Object(obj));
    }
    Some(rows)
}

/// Match `Lake.Workspace.findTargetModule?` against `catalog`: per package in order, `leanExes` reversed then `leanLibs` reversed.
fn find_target_module<'a>(
    catalog: &'a WorkspaceCatalog,
    parsed_libs: &[ParsedLib<'a>],
    mod_name: &str,
) -> Option<(String, SeedModuleMeta)> {
    let parts = split_lean_name(mod_name);
    for pkg in &catalog.packages {
        if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == pkg.base_name && e.root.name == mod_name) {
            return Some((exe.root.name.clone(), exe.root.clone()));
        }
        if let Some(plib) = parsed_libs.iter().find(|l| l.lib.pkg_base_name == pkg.base_name && l.is_buildable_module(&parts)) {
            return Some((mod_name.to_owned(), seed_from_lib(plib.lib, mod_name)));
        }
    }
    None
}

/// The module `mod_name` of the package `package`, its assigned name (`Lake.Workspace.findPackageByName?`), as [`find_target_module`] has it, when nothing else of the workspace may have one of the name:
/// no other package, nor two libraries or executables of this one, of which a target of the package may have built either's.
fn only_target_module<'a>(
    catalog: &'a WorkspaceCatalog,
    parsed_libs: &[ParsedLib<'a>],
    package: &str,
    mod_name: &str,
) -> Option<(String, SeedModuleMeta)> {
    let parts = split_lean_name(mod_name);
    let mut of = parsed_libs.iter().filter(|l| l.is_buildable_module(&parts)).map(|l| &l.lib.pkg_base_name)
        .chain(catalog.exes.iter().filter(|e| e.root.name == mod_name).map(|e| &e.pkg_base_name));
    let (Some(owner), None) = (of.next(), of.next()) else { return None };
    let mut packages = catalog.packages.iter().filter(|pkg| pkg.base_name == *owner);
    let pkg = packages.next().filter(|pkg| pkg.base_name == package);
    if pkg.is_none() || packages.next().is_some() { return None; }
    find_target_module(catalog, parsed_libs, mod_name)
}

/// Resolve `targets` directly from a validated [`WorkspaceCatalog`] in pure Rust, returning `Fallback` for any
/// target syntax (facets `:`, `@pkg` but for `@pkg/+Mod`, `pkg/target`, custom targets, non-ASCII escaped names, unknown bare names)
/// that should be handled authoritatively by `LakeOptions meta`.
pub fn resolve_targets_from_catalog(
    catalog: &WorkspaceCatalog,
    targets: &[String],
    kept_path: &Path,
    cwd: &Path,
) -> CatalogResolve {
    if catalog.packages.is_empty() {
        return CatalogResolve::Fallback;
    }
    let parsed_libs: Vec<ParsedLib<'_>> = catalog.libs.iter().map(ParsedLib::new).collect();
    let mut resolved_targets: Vec<Target> = Vec::new();
    let mut names_packages = false;
    // The library targets whose default facets build no IR (`elabArts` alone).
    let mut elab_only_libs: Vec<usize> = Vec::new();
    let mut seed_modules: Vec<SeedModuleMeta> = Vec::new();
    let mut seen_seeds: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
    let resolve_started = super::plan_cache::now();
    let (kept_names, kept_abs, kept_cap, kept_stat) = read_kept_captured(kept_path);
    let mut listed_dirs: Vec<PathBuf> = Vec::new();
    let mut captured = super::plan_cache::CapturedObs::default();
    let mut checked_paths: Vec<PathBuf> = Vec::new();
    let mut real_paths: Vec<PathBuf> = Vec::new();
    let push_seed = |seed: &SeedModuleMeta, seed_modules: &mut Vec<SeedModuleMeta>, seen_seeds: &mut rustc_hash::FxHashSet<String>| {
        if seen_seeds.insert(seed.name.clone()) {
            seed_modules.push(seed.clone());
        }
    };

    let is_no_targets = targets.len() == 1 && targets[0] == "--no-targets";
    if is_no_targets {
        // Empty targets & root_modules, matching `LakeOptions.workspaceMeta` for `--no-targets`.
    } else if targets.is_empty() {
        let Some(root_pkg) = catalog.packages.iter().find(|p| p.base_name == catalog.root_base_name) else {
            return CatalogResolve::Fallback;
        };
        for name in &root_pkg.default_targets {
            if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == root_pkg.base_name && e.name == *name) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target {
                    target: exe.name.clone(),
                    modules: vec![exe.root.name.clone()],
                    exe: Some(Exe {
                        root: exe.root.name.clone(),
                        file: exe.file.clone(),
                        link: exe.link.clone(),
                    }),
                });
            } else if let Some(lib) = catalog.libs.iter().find(|l| l.pkg_base_name == root_pkg.base_name && l.name == *name) {
                let Some(mods) = collect_lib_modules(lib, cwd, false, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                    return CatalogResolve::Fallback;
                };
                for m in &mods {
                    push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
                }
                if lib.elab_only_default {
                    elab_only_libs.push(resolved_targets.len());
                }
                resolved_targets.push(Target { target: lib.name.clone(), modules: mods, exe: None });
            } else if root_pkg.custom_targets.iter().any(|c| c == name) {
                return CatalogResolve::Fallback;
            } else if let Some(exe) = catalog.exes.iter().find(|e| e.pkg_base_name == root_pkg.base_name && e.root.name == *name) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: name.clone(), modules: vec![exe.root.name.clone()], exe: None });
            } else if let Some(plib) = parsed_libs.iter().find(|l| l.lib.pkg_base_name == root_pkg.base_name && l.is_buildable_module(&split_lean_name(name))) {
                push_seed(&seed_from_lib(plib.lib, name), &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: name.clone(), modules: vec![name.clone()], exe: None });
            } else {
                return CatalogResolve::Fallback;
            }
        }
    } else {
        let Some(cwd_clean) = join_clean_path(cwd, Path::new(".")) else {
            return CatalogResolve::Fallback;
        };
        for spec in targets {
            if spec.is_empty() {
                return CatalogResolve::Fallback;
            }
            if let Some(rest) = spec.strip_prefix('@') {
                // A module of a package, when no other may have one of its name: two of a name are Lake's to tell apart.
                let of_package = rest.split_once("/+").filter(|(_, module)| !module.contains(':') && is_plain_name(module))
                    .and_then(|(package, module)| only_target_module(catalog, &parsed_libs, package, module));
                let Some((mod_name, seed)) = of_package else { return CatalogResolve::Fallback };
                push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                names_packages = true;
                continue;
            }
            if let Some(rest) = spec.strip_prefix('+') {
                if rest.contains(':') || !is_plain_name(rest) {
                    return CatalogResolve::Fallback;
                }
                if let Some((mod_name, seed)) = find_target_module(catalog, &parsed_libs, rest) {
                    push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                    resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                    continue;
                }
                return CatalogResolve::UnknownTarget;
            }
            if spec == "." {
                return CatalogResolve::Fallback;
            }
            // Existing file path check, matching `LakeOptions.resolveSpec`: never collapse `.`, `..`, `//`, or
            // trailing `/` lexically before `stat`; fall back to `LakeOptions` so Linux/Lean semantics decide.
            let Some(lex_path) = join_clean_path(cwd, Path::new(spec)) else {
                return CatalogResolve::Fallback;
            };
            checked_paths.push(lex_path.clone());
            let lex_meta = std::fs::metadata(&lex_path);
            let lex_lmeta = std::fs::symlink_metadata(&lex_path);
            captured.stat.entry(lex_path.clone()).or_insert_with(|| kind_of_metadata(&lex_meta));
            captured.lstat.entry(lex_path.clone()).or_insert_with(|| kind_of_metadata(&lex_lmeta));
            if let Ok(meta) = lex_meta && !meta.is_dir() {
                match find_module_by_src(catalog, &parsed_libs, &lex_path, cwd) {
                    None => return CatalogResolve::Fallback,
                    Some(Some((mod_name, seed))) => {
                        push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                        resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                        continue;
                    }
                    Some(None) => {
                        if !lex_path.starts_with(&cwd_clean)
                            && let Ok(canon) = std::fs::canonicalize(&lex_path)
                            && !canon.is_dir()
                        {
                            real_paths.push(lex_path.clone());
                            captured.real.entry(lex_path.clone()).or_insert_with(|| Some(canon.clone()));
                            checked_paths.push(canon.clone());
                            captured.stat.entry(canon.clone()).or_insert_with(|| kind_of_metadata(&std::fs::metadata(&canon)));
                            captured.lstat.entry(canon.clone()).or_insert_with(|| kind_of_metadata(&std::fs::symlink_metadata(&canon)));
                            match find_module_by_src(catalog, &parsed_libs, &canon, cwd) {
                                None => return CatalogResolve::Fallback,
                                Some(Some((mod_name, seed))) => {
                                    push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                                    resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                                    continue;
                                }
                                Some(None) => {}
                            }
                        }
                        // File exists but is not part of any library/exe; if it has multiple path separators
                        // (e.g. an absolute scratch file path passed by `leap lean`), Lake also rejects it as
                        // `unknown target`, so return `UnknownTarget` without spawning `LakeOptions`.
                        if spec.matches('/').count() >= 2 && !spec.contains(':') {
                            return CatalogResolve::UnknownTarget;
                        }
                        return CatalogResolve::Fallback;
                    }
                }
            }
            if spec.contains('/') || spec.contains(':') || !is_plain_name(spec) {
                return CatalogResolve::Fallback;
            }
            // Bare target name in exact `resolveTargetInWs` precedence order:
            // exe -> lib -> custom target -> package -> module.
            if let Some(exe) = catalog.exes.iter().find(|e| e.name == *spec) {
                push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target {
                    target: exe.name.clone(),
                    modules: vec![exe.root.name.clone()],
                    exe: Some(Exe {
                        root: exe.root.name.clone(),
                        file: exe.file.clone(),
                        link: exe.link.clone(),
                    }),
                });
                continue;
            }
            if let Some(lib) = catalog.libs.iter().find(|l| l.name == *spec) {
                let Some(mods) = collect_lib_modules(lib, cwd, false, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                    return CatalogResolve::Fallback;
                };
                for m in &mods {
                    push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
                }
                if lib.elab_only_default {
                    elab_only_libs.push(resolved_targets.len());
                }
                resolved_targets.push(Target { target: lib.name.clone(), modules: mods, exe: None });
                continue;
            }
            if catalog.packages.iter().any(|p| p.custom_targets.iter().any(|c| c == spec)) {
                return CatalogResolve::Fallback;
            }
            if catalog.packages.iter().any(|p| p.base_name == *spec || p.key_name == *spec) {
                return CatalogResolve::Fallback;
            }
            if let Some((mod_name, seed)) = find_target_module(catalog, &parsed_libs, spec) {
                push_seed(&seed, &mut seed_modules, &mut seen_seeds);
                resolved_targets.push(Target { target: mod_name.clone(), modules: vec![mod_name], exe: None });
                continue;
            }
            return CatalogResolve::Fallback;
        }
    }

    // Match `LakeOptions.workspaceMeta`: compute `rootModules` when `kept` (`dependencies.txt`) is non-empty.
    // Both `catalog.exes` and `catalog.libs` store per-package entries reversed (`findModule?` order); iterate
    // `.rev()` to match `LakeOptions.rootModules` (`ws.root.leanExes` forward, then `ws.root.leanLibs` forward).
    let mut root_modules: Vec<String> = Vec::new();
    let has_kept = !is_no_targets && kept_names.iter().any(|l| !l.is_empty());
    if has_kept {
        for exe in catalog.exes.iter().filter(|e| e.pkg_base_name == catalog.root_base_name).rev() {
            push_seed(&exe.root, &mut seed_modules, &mut seen_seeds);
            root_modules.push(exe.root.name.clone());
        }
        for lib in catalog.libs.iter().filter(|l| l.pkg_base_name == catalog.root_base_name).rev() {
            let Some(mods) = collect_lib_modules(lib, cwd, true, &mut listed_dirs, &mut captured, &mut checked_paths) else {
                return CatalogResolve::Fallback;
            };
            for m in &mods {
                push_seed(&seed_from_lib(lib, m), &mut seed_modules, &mut seen_seeds);
            }
            root_modules.extend(mods);
        }
    }

    let meta = WorkspaceMeta {
        elab_only_targets: elab_only_modules(&resolved_targets, &elab_only_libs),
        root: catalog.root.clone(),
        root_base_name: catalog.root_base_name.clone(),
        targets: resolved_targets,
        seed_modules,
        root_modules,
        libs: catalog.libs.clone(),
        exes: catalog.exes.clone(),
        packages: catalog.packages.clone(),
        needs: catalog.needs.clone(),
        env: catalog.env.clone(),
        custom_targets: Vec::new(),
        root_lean_options: catalog.root_lean_options.clone(),
        root_lean_args: catalog.root_lean_args.clone(),
        root_plugins: catalog.root_plugins.clone(),
        more_global_server_args: catalog.more_global_server_args.clone(),
        root_server_options: catalog.root_server_options.clone(),
        git_checkouts: catalog.git_checkouts.clone(),
        pkg_configs: Vec::new(),
        kept_checked: false,
        kept_text: None,
        headers: catalog.headers,
    };
    match resolve_from_meta_with_kept(meta, kept_path, cwd, Some((resolve_started, kept_names, kept_abs, kept_cap, kept_stat)), captured) {
        Ok((plan, scanned)) => {
            // Of a plan for modules that are named with their packages, each module of a dependency is its package's alone too: an
            // import names no package, and the plan has one file and one package of a name.
            let sole = |m: &Module| m.package == catalog.root
                || m.package.as_deref().is_some_and(|package| only_target_module(catalog, &parsed_libs, package, &m.name).is_some());
            if names_packages && !plan.modules.iter().all(sole) { return CatalogResolve::Fallback; }
            listed_dirs.extend(scanned.listed_dirs.iter().cloned());
            checked_paths.extend(scanned.checked_paths.iter().cloned());
            let plan_bytes = serde_json::to_vec(&plan).expect("serialize build plan");
            CatalogResolve::Resolved { plan, plan_bytes, scanned, listed_dirs, checked_paths, real_paths }
        }
        Err(msg) => CatalogResolve::Failed(msg),
    }
}

/// Dependency modules `deps` in their canonical order ([`dependency_order`]).
fn canonical(deps: Vec<&Module>) -> Vec<&Module> { dependency_order(&deps).into_iter().map(|k| deps[k]).collect() }

/// The canonical order of the dependency modules `deps`, by their indices: the same whatever order they come in. First come the modules of the
/// package that has the most of them (the first by name of several) and what these are built over, then the others, each part in topological
/// order ([`crate::artifact::canonical_order`]) of what is built before each ([`Module::dependencies`]). So the dependencies of a workspace that
/// takes a small package beside Mathlib start with those of one that takes Mathlib alone, and what was derived from these serves it.
pub(crate) fn dependency_order(deps: &[&Module]) -> Vec<usize> {
    let index: rustc_hash::FxHashMap<&str, usize> = deps.iter().enumerate().map(|(k, m)| (m.name.as_str(), k)).collect();
    let imports = |k: usize| -> Vec<usize> { deps[k].dependencies().filter_map(|m| index.get(m).copied()).collect() };
    let mut sizes: std::collections::BTreeMap<Option<&str>, usize> = Default::default();
    for m in deps { *sizes.entry(m.package.as_deref()).or_default() += 1; }
    let largest = sizes.into_iter().max_by_key(|&(package, n)| (n, std::cmp::Reverse(package))).map(|(package, _)| package);
    let mut is_first = vec![false; deps.len()];
    let mut todo: Vec<usize> = (0..deps.len()).filter(|&k| Some(deps[k].package.as_deref()) == largest).collect();
    while let Some(k) = todo.pop() {
        if !std::mem::replace(&mut is_first[k], true) { todo.extend(imports(k)); }
    }
    let part = |first: bool| {
        let ids: Vec<usize> = (0..deps.len()).filter(|&k| is_first[k] == first).collect();
        crate::artifact::canonical_order(&ids, &imports, &|k| deps[k].name.clone())
    };
    let mut order = part(true);
    order.extend(part(false));
    order
}

#[cfg(test)]
mod tests {
    use super::{lake_imports, line_col, only_imports, parse_imports};

    fn imports(input: &str) -> (bool, Vec<(String, &'static str)>) {
        let (module, is) = parse_imports(input).unwrap_or_else(|e| panic!("{e:?}"));
        (module, is.iter().map(|i| (i.module.clone(), i.flags())).collect())
    }

    #[test]
    fn a_file_of_imports_and_comments_only_imports() {
        for text in ["import A", "-- one\nimport A.B\nimport «C d».E -- two\n", "/- a /- nested -/ comment -/ module\npublic import A\npublic meta import all B\n\n"] {
            assert!(only_imports(text), "{text}");
        }
        for text in ["", "-- nothing\n", "import A\n#eval 1", "import A\n/-! A page. -/", "import A\n/-- doc -/", "import A\nopen A", "import", "public", "import A /- open", "import 1"] {
            assert!(!only_imports(text), "{text}");
        }
    }

    /// A build whose trace names no source is of the source there is only in a pinned checkout, and when it is newer.
    #[test]
    fn a_build_without_a_recorded_source() {
        let dir = std::env::temp_dir().join(format!("leap-built-from-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let at = |seconds: u64| std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_700_000_000 + seconds);
        let write = |path: &std::path::Path, text: &str, seconds: u64| {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
            std::fs::File::options().write(true).open(path).unwrap().set_modified(at(seconds)).unwrap();
        };
        let checkouts = [("dep".to_owned(), std::path::PathBuf::from(".lake/packages/dep"))];
        let built = |package: &str, source: u64, build: u64, trace: &str| {
            let (file, olean) = (dir.join(package).join("Lib.lean"), dir.join(package).join(".lake/build/lib/lean/Lib.olean"));
            write(&file, "def a := 1\n", source);
            write(&olean, "", build);
            write(&olean.with_extension("trace"), trace, build);
            super::built_from("Lib", &file, &olean, &super::pinned_dirs(&checkouts, &dir))
        };
        let (pinned, fetched) = (".lake/packages/dep", r#"{"inputs": [], "synthetic": true}"#);
        assert!(built(pinned, 1, 2, fetched));
        assert!(!built(pinned, 2, 1, fetched), "a build from before the pin moved");
        assert!(!built(pinned, 1, 1, fetched), "times that tell nothing");
        assert!(!built("", 1, 2, fetched), "a package that is not pinned");
        // Nor does a path into the checkout that leads out of it, by itself or by a link.
        assert!(!built(".lake/packages/dep/../../../Mine", 1, 2, fetched));
        std::os::unix::fs::symlink(dir.join("Mine"), dir.join(pinned).join("out")).unwrap();
        assert!(!built(".lake/packages/dep/out", 1, 2, fetched));
        // The packages may be behind a link, and modules named by their real files.
        std::fs::create_dir_all(dir.join("linked/.lake")).unwrap();
        std::os::unix::fs::symlink(dir.join(".lake/packages"), dir.join("linked/.lake/packages")).unwrap();
        assert_eq!(super::pinned_dirs(&checkouts, &dir.join("linked")), super::pinned_dirs(&checkouts, &dir));
        // A recorded source decides alone.
        let traced = |hash: u64| format!(r#"{{"inputs": [["Lib.lean", "{hash:016x}"]]}}"#);
        let hash = lean_rt::verified::lake_hash(b"def a := 1\n");
        assert!(built("", 2, 1, &traced(hash)));
        assert!(!built(pinned, 1, 2, &traced(hash ^ 1)));
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn headers() {
        let init = || vec![("Init".to_owned(), "p"), ("Init".to_owned(), "pm")];
        let with = |more: &[(&str, &'static str)]| init().into_iter().chain(more.iter().map(|&(m, f)| (m.to_string(), f))).collect::<Vec<_>>();
        assert_eq!(imports("import Lean\nimport Lake.DSL\n\ndef x := 1"), (false, with(&[("Lean", "p"), ("Lake.DSL", "p")])));
        assert_eq!(imports("prelude\nimport Init.Core"), (false, vec![("Init.Core".into(), "p")]));
        assert_eq!(imports("module\n\npublic import A\nmeta import B.«c d»\nimport all C\npublic meta import «D»"),
            (true, with(&[("A", "p"), ("B.«c d»", "m"), ("C", "a"), ("D", "pm")])));
        assert_eq!(imports("/- a /- nested -/ comment -/ -- line\nimport A /-- doc -/ def f := 1"), (false, with(&[("A", "p")])));
        assert_eq!(imports("import A.«B.C».D\nimport A.«B.C».α\nimport A.«B.C».3"),
            (false, with(&[("A.«B.C».D", "p"), ("A.«B.C».α", "p"), ("A.«B.C»", "p")])));
        assert_eq!(imports("/-/-/ import A"), (false, with(&[("A", "p")])));
        assert_eq!(imports("/-! A module doc. -/\nimport A"), (false, init()));
        // A tab after `import` fails inside `atomic`, back where the import began: no import, the header ends there.
        assert_eq!(imports("import\tA"), (false, init()));
    }

    #[test]
    fn header_errors() {
        assert_eq!(parse_imports("public import A").unwrap_err().1, "cannot use 'public', 'meta', or 'all' without 'module'");
        assert_eq!(parse_imports("/- open").unwrap_err().1, "unterminated comment");
        assert_eq!(parse_imports("\timport A").unwrap_err().1, "tabs are not allowed; please configure your editor to expand them");
        assert_eq!(parse_imports("import").unwrap_err(), (6, "unexpected end of input; expected identifier".into()));
        assert_eq!(lake_imports("import").unwrap_err(), (6, "unexpected end of input"));
        assert_eq!(lake_imports("import Init /-").unwrap_err(), (15, "unterminated comment"));
        assert_eq!(line_col("import Init /-", 15), (1, 1));
        assert_eq!(parse_imports("/-").unwrap_err(), (3, "unterminated comment".into()));
        assert_eq!(parse_imports("import 1").unwrap_err().1, "expected identifier");
    }

    #[test]
    fn lean_name_and_globs() {
        use super::{GlobKind, glob_matches, mod_to_file_path, rel_path_from, split_lean_name};
        use std::path::Path;
        assert_eq!(split_lean_name("Mathlib.Data.Nat"), vec!["Mathlib", "Data", "Nat"]);
        assert_eq!(split_lean_name("B.«c.d».E"), vec!["B", "c.d", "E"]);
        assert_eq!(split_lean_name("[anonymous]"), Vec::<&str>::new());
        assert!(glob_matches(GlobKind::One, &["A", "B"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::One, &["A"], &["A", "B"]));
        assert!(!glob_matches(GlobKind::Submodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::Submodules, &["A"], &["A", "B"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A"]));
        assert!(glob_matches(GlobKind::AndSubmodules, &["A"], &["A", "B"]));
        assert_eq!(
            mod_to_file_path(Path::new("/src"), "A.«b.c»", "lean"),
            Path::new("/src/A/b.c.lean")
        );
        assert_eq!(rel_path_from("/pkg", Path::new("/pkg/A/B.lean")), "A/B.lean");
    }

    #[test]
    fn resolve_meta_dfs_warnings_cycles_and_natives() {
        use super::{WorkspaceMeta, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("dep/Dep")).unwrap();
        std::fs::create_dir_all(root.join("app/App")).unwrap();
        std::fs::write(root.join("dep/Dep/Base.lean"), "module\nprelude\ndef base := 1\n").unwrap();
        std::fs::write(root.join("app/App/Main.lean"), "import Dep.Base\ndef main := 0\n").unwrap();

        let meta_json = serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [{
                "name": "App.Main",
                "file": root.join("app/App/Main.lean"),
                "relFile": "App/Main.lean",
                "pkgId": "app",
                "pkgBaseName": "app",
                "pkgKeyName": "app",
                "pkgPrettyName": "app",
                "libName": "App",
                "settings": [],
                "precompile": false,
                "precompileImports": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app",
                    "pkgBaseName": "app",
                    "pkgKeyName": "app",
                    "pkgPrettyName": "app",
                    "pkgDir": root.join("app"),
                    "name": "App",
                    "srcDir": root.join("app"),
                    "roots": ["App"],
                    "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": false,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"),
                    "name": "Dep",
                    "srcDir": root.join("dep"),
                    "roots": ["Dep"],
                    "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": true,
                    "precompileImports": true,
                    "allowNonModules": false,
                    "requiresModuleSystem": true,
                    "hasNatives": true, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                }
            ],
            "env": [],
            "customTargets": []
        });
        let meta: WorkspaceMeta = serde_json::from_value(meta_json).unwrap();
        let (plan, scanned) = resolve_from_meta(meta, &root.join("missing.txt"), &root).unwrap();
        let read_files = scanned.files;
        let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
        assert_eq!(names, vec!["Dep.Base", "App.Main"]);
        assert!(plan.modules[0].precompile);
        assert!(plan.modules[0].module);
        assert!(!plan.modules[1].module);
        assert_eq!(plan.modules[1].warnings.len(), 1);
        assert!(plan.modules[1].warnings[0].contains("imports `Dep.Base` from package `dep`"));
        assert_eq!(plan.natives.len(), 1);
        assert_eq!(plan.natives[0].package, "dep");
        assert_eq!(plan.natives[0].modules, vec!["Dep.Base"]);
        assert_eq!(read_files.len(), 2);

        // Cycle check.
        std::fs::write(root.join("dep/Dep/Base.lean"), "import App.Main\n").unwrap();
        let meta_cycle: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [{"target": "App", "modules": ["App.Main"], "exe": null}],
            "seedModules": [],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "app", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app",
                    "pkgDir": root.join("app"), "name": "App", "srcDir": root.join("app"),
                    "roots": ["App"], "globs": [{"kind": "andSubmodules", "name": "App"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                },
                {
                    "pkgId": "dep", "pkgBaseName": "dep", "pkgKeyName": "dep", "pkgPrettyName": "dep",
                    "pkgDir": root.join("dep"), "name": "Dep", "srcDir": root.join("dep"),
                    "roots": ["Dep"], "globs": [{"kind": "andSubmodules", "name": "Dep"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();
        let err = resolve_from_meta(meta_cycle, &root.join("missing.txt"), &root).err().unwrap();
        assert_eq!(err, "import cycle at App.Main");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Individual symlinked `.lean` files and symlinked subdirectories keep Lake's lexical `mod.leanFile` path
    /// (never canonicalizing to the symlink target), so `fileName` and relative `include_str` match Lake.
    #[test]
    fn resolve_meta_preserves_file_and_subdir_symlinks() {
        use super::{WorkspaceMeta, resolve_from_meta};
        let root = std::env::temp_dir().join(format!("leap-resolve-meta-sym-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let shared = root.join("shared");
        let shared_sub = root.join("shared-sub");
        std::fs::create_dir_all(ws.join("Pkg")).unwrap();
        std::fs::create_dir_all(&shared).unwrap();
        std::fs::create_dir_all(&shared_sub).unwrap();
        std::fs::write(ws.join("lakefile.toml"), "name = \"ws\"\n").unwrap();
        std::fs::write(shared.join("Main.lean"), "import Sub.Helper\ndef main := helper\n").unwrap();
        std::fs::write(shared_sub.join("Helper.lean"), "def helper : Nat := 1\n").unwrap();
        std::os::unix::fs::symlink(shared.join("Main.lean"), ws.join("Pkg/Main.lean")).unwrap();
        std::os::unix::fs::symlink(&shared_sub, ws.join("Sub")).unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [{"target": "Pkg", "modules": ["Pkg.Main"], "exe": null}],
            "seedModules": [{
                "name": "Pkg.Main",
                "file": ws.join("./Pkg/Main.lean"),
                "relFile": "Pkg/Main.lean",
                "pkgId": "ws",
                "pkgBaseName": "ws",
                "pkgKeyName": "ws",
                "pkgPrettyName": "ws",
                "libName": "Pkg",
                "settings": [],
                "precompile": false,
                "precompileImports": false,
                "allowNonModules": false,
                "requiresModuleSystem": false,
                "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
            }],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Pkg", "srcDir": &ws,
                    "roots": ["Pkg"], "globs": [{"kind": "andSubmodules", "name": "Pkg"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                },
                {
                    "pkgId": "ws", "pkgBaseName": "ws", "pkgKeyName": "ws", "pkgPrettyName": "ws",
                    "pkgDir": &ws, "name": "Sub", "srcDir": &ws,
                    "roots": ["Sub"], "globs": [{"kind": "andSubmodules", "name": "Sub"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": false, "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                }
            ],
            "env": [],
            "customTargets": []
        })).unwrap();

        let (plan, scanned) = resolve_from_meta(meta, &ws.join("missing.txt"), &ws).unwrap();
        let read_files = scanned.files;
        let by_name: std::collections::HashMap<&str, &std::path::Path> =
            plan.modules.iter().map(|m| (m.name.as_str(), m.file.as_path())).collect();
        assert_eq!(by_name["Pkg.Main"], ws.join("Pkg/Main.lean"));
        assert_eq!(by_name["Sub.Helper"], ws.join("Sub/Helper.lean"));
        assert!(read_files.contains(&ws.join("Pkg/Main.lean")));
        assert!(read_files.contains(&ws.join("Sub/Helper.lean")));
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_files_olean_only_and_stale_rejection() {
        use super::{Import, Module, NativeFile, NativeInput, Natives, Plan, ResolvedNatives};
        use crate::build::load_order::{Library, Load, Tables};
        let linked = |natives: &ResolvedNatives, module: &str| -> Vec<std::path::PathBuf> {
            natives.loads.as_ref().expect("the lists").of(module).expect("a module").iter().filter_map(Load::file).cloned().collect()
        };
        let root = std::env::temp_dir().join(format!("leap-plan-natives-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let plan_path = root.join("plan.json");
        let obj = root.join("add.o");
        let so = root.join("lib.so");
        std::fs::write(&obj, b"obj-v1").unwrap();
        std::fs::write(&so, b"so-v1").unwrap();
        let st = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len, modified, dev, ino) = st.parts();
        let raw = serde_json::value::RawValue::from_string("[]".to_string()).unwrap();

        let mk_mod = |name: &str, imports: Vec<&str>, precompile: bool| Module {
            name: name.into(),
            file: root.join(format!("{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports
                .into_iter()
                .map(|m| Import { module: m.into(), import_all: false, is_exported: true, is_meta: false })
                .collect(),
            settings: raw.clone(),
            precompile,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false, given_imports: false, given_module: false,
            plugins: Vec::new(),
            native: None,
        };

        // 1. olean_only with no natives.json must not panic, returns empty files, marks unverified,
        // and only assigns fingerprints to modules reaching NatLib (not NatPure).
        let mut plan = Plan {
            package_of: Default::default(),
            load_tables: Some(Tables {
                libraries: [("NatLib", true, vec![0, 1]), ("NatUse", false, vec![2]), ("NatPure", false, vec![3])].map(|(name, precompile, modules)| Library {
                    package: "r".into(), name: name.into(), shared: name.into(), precompile, precompile_modules: precompile, precompile_imports: precompile,
                    natives: precompile, modules, ..Default::default()
                }).into(),
                modules: [("NatLib.Basic", 0, vec![]), ("NatLib", 0, vec![0]), ("NatUse", 1, vec![1]), ("NatPure", 2, vec![])]
                    .map(|(name, library, imports)| crate::build::load_order::Module { name: name.into(), shared: name.into(), library, imports }).into(),
            }),
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("NatLib.Basic", vec![], true),
                mk_mod("NatLib", vec!["NatLib.Basic"], true),
                mk_mod("NatUse", vec!["NatLib"], false),
                mk_mod("NatPure", vec![], false),
            ],
            env: Vec::new(),
            natives: vec![Natives {
                package: "r".into(),
                library: "NatLib".into(),
                modules: vec!["NatLib.Basic".into(), "NatLib".into()],
                links: true,
                standalone: None,
            }],
            leap_only: false,
            olean_only: true,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };
        let r_unv = plan.resolve_natives_for_run(&plan_path);
        assert!(linked(&r_unv, "NatUse").is_empty());
        assert!(r_unv.unverified_modules.contains("NatLib.Basic"));
        assert!(r_unv.fingerprints.contains_key("NatUse"));
        assert!(!r_unv.fingerprints.contains_key("NatPure"), "pure module must keep base key");

        // 2. Normal mode with missing embedded native_files must fail closed (panic), never silently drop natives.
        plan.olean_only = false;
        plan.native_files = Some(Vec::new());
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());

        // 3. Unverified legacy row (missing package/library or missing hash/inputs) is rejected.
        let legacy_row = NativeFile {
            package: String::new(),
            library: String::new(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            foreign: Default::default(),
            hash: String::new(),
            inputs: Vec::new(),
            trace: None,
        };
        plan.olean_only = true;
        plan.native_files = Some(vec![legacy_row]);
        assert!(linked(&plan.resolve_natives_for_run(&plan_path), "NatUse").is_empty());

        // 4. Matching fresh row uses current plan.natives modules (not stale row.modules) and changes fingerprints with hash.
        let fresh_row = NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.StaleOnly".into()],
            file: Some(so.clone()),
            foreign: Default::default(),
            hash: "aaaa1111".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino, copied: true }],
            trace: None,
        };
        let other_row = NativeFile {
            package: "other".into(),
            library: "OtherLib".into(),
            modules: vec!["Other".into()],
            file: Some(so.clone()),
            foreign: Default::default(),
            hash: "bbbb2222".into(),
            inputs: vec![NativeInput { path: obj.clone(), len, modified, dev, ino, copied: true }],
            trace: None,
        };
        plan.olean_only = false;
        plan.native_files = Some(vec![other_row, fresh_row.clone()]);
        let r1 = plan.resolve_natives_for_run(&plan_path);
        assert_eq!(linked(&r1, "NatUse"), [so.clone()], "the unrelated library is not loaded");
        assert!(linked(&r1, "NatLib").is_empty(), "a library's own modules come before its shared library");
        assert!(linked(&r1, "NatPure").is_empty());
        assert!(r1.unverified_modules.is_empty());
        assert_ne!(r1.fingerprints.get("NatUse"), r_unv.fingerprints.get("NatUse"));
        assert!(!r1.fingerprints.contains_key("NatPure"));

        let mut fresh_row_v2 = fresh_row.clone();
        fresh_row_v2.hash = "cccc3333".into();
        plan.native_files = Some(vec![fresh_row_v2]);
        let r2 = plan.resolve_natives_for_run(&plan_path);
        assert_ne!(r1.fingerprints.get("NatUse"), r2.fingerprints.get("NatUse"), "native hash change must change importer key");

        // 5. Modifying input object invalidates the mapping: normal mode fails closed, olean_only rejects without panic.
        std::fs::write(&obj, b"obj-v2-changed-len").unwrap();
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            plan.resolve_natives_for_run(&plan_path)
        })).is_err());
        plan.olean_only = true;
        let r_stale = plan.resolve_natives_for_run(&plan_path);
        assert!(linked(&r_stale, "NatUse").is_empty());
        assert!(r_stale.unverified_modules.contains("NatLib.Basic"));

        // 6. Deleting linked .so invalidates the mapping.
        let st2 = crate::build::plan_cache::stamp(&obj).unwrap();
        let (len2, modified2, dev2, ino2) = st2.parts();
        plan.native_files = Some(vec![NativeFile {
            package: "r".into(),
            library: "NatLib".into(),
            modules: vec!["NatLib.Basic".into()],
            file: Some(so.clone()),
            foreign: Default::default(),
            hash: "dddd4444".into(),
            inputs: vec![NativeInput { path: obj.clone(), len: len2, modified: modified2, dev: dev2, ino: ino2, copied: true }],
            trace: None,
        }]);
        assert_eq!(linked(&plan.resolve_natives_for_run(&plan_path), "NatUse"), [so.clone()]);
        std::fs::remove_file(&so).unwrap();
        assert!(linked(&plan.resolve_natives_for_run(&plan_path), "NatUse").is_empty(), "deleted .so must invalidate mapping");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn native_fingerprints_transitive_diamond_pure_and_linear_scale() {
        use super::*;
        let mk_mod = |name: &str, imports: &[&str]| Module {
            name: name.into(),
            file: PathBuf::from(format!("/tmp/{name}.lean")),
            package: Some("r".into()),
            module: false,
            imports: imports.iter().map(|i| Import {
                module: (*i).into(),
                is_exported: true,
                import_all: false,
                is_meta: false,
            }).collect(),
            settings: serde_json::value::RawValue::from_string("[]".into()).unwrap(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false, given_imports: false, given_module: false,
            plugins: Vec::new(),
            native: None,
        };
        let mk_row = |lib: &str, hash: &str| NativeFile {
            package: "r".into(),
            library: lib.into(),
            modules: vec![lib.into()],
            file: Some(PathBuf::from(format!("/tmp/{lib}.so"))),
            foreign: Default::default(),
            hash: hash.into(),
            inputs: Vec::new(),
            trace: None,
        };

        // Diamond: Top -> {Left, Right} -> Base, with Base + Left + Right owning native libs, plus an isolated pure branch.
        // Deliberately placed out of topological order to verify order-independence.
        let plan = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                mk_mod("Top", &["Left", "Right", "PureTop"]),
                mk_mod("Left", &["Base"]),
                mk_mod("Right", &["Base"]),
                mk_mod("Base", &[]),
                mk_mod("PureTop", &["PureLeaf"]),
                mk_mod("PureLeaf", &[]),
            ],
            env: Vec::new(),
            natives: vec![
                Natives { package: "r".into(), library: "Right".into(), modules: vec!["Right".into()], links: true, standalone: None },
                Natives { package: "r".into(), library: "Base".into(), modules: vec!["Base".into()], links: true, standalone: None },
                Natives { package: "r".into(), library: "Left".into(), modules: vec!["Left".into()], links: true, standalone: None },
            ],
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };
        let rows = vec![mk_row("Base", "h_base_1"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let mut verified: rustc_hash::FxHashSet<(String, String)> = Default::default();
        verified.insert(("r".into(), "Base".into()));
        verified.insert(("r".into(), "Left".into()));
        // Leave Right unverified: Base & Left stay verified ("v:"), Right & Top become unverified ("u:").
        let fp_partial = plan.native_fingerprints(&rows, &verified);
        assert!(!fp_partial.contains_key("PureLeaf"), "pure leaf must be excluded");
        assert!(!fp_partial.contains_key("PureTop"), "pure branch must be excluded");
        assert!(fp_partial["Base"].key.starts_with("v:"));
        assert!(fp_partial["Left"].key.starts_with("v:"));
        assert!(fp_partial["Right"].is_unverified());
        assert!(fp_partial["Top"].is_unverified());
        assert_ne!(fp_partial["Left"], fp_partial["Base"]);
        assert_ne!(fp_partial["Top"], fp_partial["Right"]);

        // Verifying Right transitions both Right and Top to "v:" without changing Base/Left.
        verified.insert(("r".into(), "Right".into()));
        let fp_all = plan.native_fingerprints(&rows, &verified);
        assert_eq!(fp_all["Base"], fp_partial["Base"]);
        assert_eq!(fp_all["Left"], fp_partial["Left"]);
        assert!(fp_all["Right"].key.starts_with("v:"));
        assert!(fp_all["Top"].key.starts_with("v:"));

        // Changing Base's hash invalidates Base, Left, Right, and Top, while Pure stays absent.
        let rows_v2 = vec![mk_row("Base", "h_base_2"), mk_row("Left", "h_left_1"), mk_row("Right", "h_right_1")];
        let fp_v2 = plan.native_fingerprints(&rows_v2, &verified);
        for m in ["Base", "Left", "Right", "Top"] {
            assert_ne!(fp_v2[m], fp_all[m], "{m} must change when transitive native Base changes");
        }

        // Scale check: 2,000-module linear chain over 1 FFI library + 1,000-module pure chain must stay fast (non-quadratic).
        let mut big_mods = Vec::with_capacity(3000);
        big_mods.push(mk_mod("N0", &[]));
        for i in 1..2000 {
            let prev = format!("N{}", i - 1);
            big_mods.push(mk_mod(&format!("N{i}"), &[&prev]));
        }
        big_mods.push(mk_mod("P0", &[]));
        for i in 1..1000 {
            let prev = format!("P{}", i - 1);
            big_mods.push(mk_mod(&format!("P{i}"), &[&prev]));
        }
        let big_plan = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("r".into()),
            targets: Vec::new(),
            modules: big_mods,
            env: Vec::new(),
            natives: vec![Natives { package: "r".into(), library: "N0".into(), modules: vec!["N0".into()], links: true, standalone: None }],
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            leap_only: false,
            olean_only: false,
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };
        let mut big_ver = rustc_hash::FxHashSet::default();
        big_ver.insert(("r".into(), "N0".into()));
        let big_rows = vec![mk_row("N0", "h_n0")];
        let t0 = std::time::Instant::now();
        let big_fp = big_plan.native_fingerprints(&big_rows, &big_ver);
        assert!(t0.elapsed() < std::time::Duration::from_secs(2), "native_fingerprints must be linear, took {:?}", t0.elapsed());
        assert_eq!(big_fp.len(), 2000);
        assert_eq!(big_fp["N0"], big_fp["N1999"]);
        assert!(!big_fp.contains_key("P0"));
        assert!(!big_fp.contains_key("P999"));
    }

    #[test]
    fn extract_lean_arg_defines_and_plan_settings_precedence() {
        use super::*;
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();

        // Attached, split, clustered, non-D arg-taking flags, `--` stop, and `=` inside values.
        assert_eq!(
            extract_lean_arg_defines(
                &s(&[
                    "-j1",
                    "-R", "-Dignored=1",
                    "--root", "-DalsoIgnored=2",
                    "--root=-DstillIgnored=3",
                    "-DmaxHeartbeats=20000",
                    "-D", "weak.foo=a=b",
                    "-qDbar=true",
                    "-qD", "baz=",
                    "--",
                    "-DafterDashDash=99",
                ]),
                true,
            ),
            Ok(vec![
                ("maxHeartbeats".into(), "20000".into()),
                ("weak.foo".into(), "a=b".into()),
                ("bar".into(), "true".into()),
                ("baz".into(), "".into()),
            ]),
        );

        // Missing `=` and trailing `-D` errors match stock build/lean vs serve.
        assert_eq!(
            extract_lean_arg_defines(&s(&["-Dfoo"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), true),
            Err("invalid -D parameter, argument must contain '='".into()),
        );
        assert_eq!(
            extract_lean_arg_defines(&s(&["-D"]), false),
            Err("argument missing for option '-D'".into()),
        );
        assert_eq!(extract_lean_arg_defines(&s(&["-j1", "-q", "--profile"]), true), Ok(vec![]));

        // Plan::settings(), Plan::server_settings(), and strip_target_weak_lean_args() scoping.
        let empty = RawValue::from_string("[]".into()).unwrap();
        let server_opts = RawValue::from_string(
            r#"[{"name":"pp.explicit","value":true,"frontend":true}]"#.into(),
        )
        .unwrap();
        let mut plan = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("r".into()),
            targets: Vec::new(),
            modules: vec![
                Module {
                    name: "Dep".into(),
                    file: PathBuf::from("/tmp/Dep.lean"),
                    package: Some("dep".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-DmaxHeartbeats=88888"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=11111"]),
                    server_options: None,
                    skip_stock_olean: false,
                    olean_as_is: None,
                    untraced_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false, given_imports: false, given_module: false,
                    plugins: Vec::new(),
                    native: None,
                },
                Module {
                    name: "Root".into(),
                    file: PathBuf::from("/tmp/Root.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty.clone(),
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-D", "maxHeartbeats=44444"]),
                    weak_lean_args: s(&["-DmaxHeartbeats=33333"]),
                    server_options: Some(server_opts.clone()),
                    skip_stock_olean: false,
                    olean_as_is: None,
                    untraced_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false, given_imports: false, given_module: false,
                    plugins: Vec::new(),
                    native: None,
                },
                Module {
                    name: "Plain".into(),
                    file: PathBuf::from("/tmp/Plain.lean"),
                    package: Some("r".into()),
                    module: false,
                    imports: Vec::new(),
                    settings: empty,
                    precompile: false,
                    warnings: Vec::new(),
                    olean: None,
                    lean_args: s(&["-j1"]),
                    weak_lean_args: Vec::new(),
                    server_options: None,
                    skip_stock_olean: false,
                    olean_as_is: None,
                    untraced_olean: false,
                    cli_defines: Vec::new(),
                    raw_lean: false,
                    by_src_owner: false, given_imports: false, given_module: false,
                    plugins: Vec::new(),
                    native: None,
                },
            ],
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: None,
            root_lean_options: Some(RawValue::from_string(
                r#"[{"name":"pp.proofs","value":true,"frontend":true}]"#.into(),
            ).unwrap()),
            root_lean_args: s(&["-DmaxHeartbeats=33333"]),
            more_global_server_args: s(&["-DmaxHeartbeats=15000"]),
            root_server_options: Some(server_opts),
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };

        let settings = plan.settings();
        let dep_v: serde_json::Value = serde_json::from_str(settings["Dep"].get()).unwrap();
        assert_eq!(
            dep_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );
        let root_v: serde_json::Value = serde_json::from_str(settings["Root"].get()).unwrap();
        assert_eq!(
            root_v["cliDefines"],
            serde_json::json!([["maxHeartbeats", "33333"], ["maxHeartbeats", "44444"]]),
        );
        // Non-`-D` flags produce byte-for-byte identical settings (no cliDefines key).
        let plain_v: serde_json::Value = serde_json::from_str(settings["Plain"].get()).unwrap();
        assert!(plain_v.get("cliDefines").is_none() && plain_v.get("cliDefineError").is_none());

        // Editor uses serverOptions + moreGlobalServerArgs, NOT leanArgs/weakLeanArgs.
        let srv_v: serde_json::Value = serde_json::from_str(plan.server_settings("Root").unwrap().get()).unwrap();
        assert_eq!(srv_v["cliDefines"], serde_json::json!([["maxHeartbeats", "15000"]]));
        assert_eq!(srv_v["settings"][0]["name"], "pp.explicit");

        // `leap lean` strips weak_lean_args only on the target module and marks skip_stock_olean.
        assert!(plan.strip_target_weak_lean_args("Root"));
        assert!(!plan.strip_target_weak_lean_args("Plain"));
        assert!(plan.modules[1].skip_stock_olean);
        assert!(!plan.modules[0].skip_stock_olean);
        let settings_after = plan.settings();
        let root_after: serde_json::Value = serde_json::from_str(settings_after["Root"].get()).unwrap();
        assert_eq!(root_after["cliDefines"], serde_json::json!([["maxHeartbeats", "44444"]]));
        let dep_after: serde_json::Value = serde_json::from_str(settings_after["Dep"].get()).unwrap();
        assert_eq!(
            dep_after["cliDefines"],
            serde_json::json!([["maxHeartbeats", "11111"], ["maxHeartbeats", "88888"]]),
        );

        // Explicit CLI `-D` appends after Lake's `lean_args` in `cliDefines`.
        apply_cli_defines(&mut plan.modules[1], &[("maxHeartbeats".into(), "99999".into())]);
        let settings_cli = plan.settings();
        let root_cli: serde_json::Value = serde_json::from_str(settings_cli["Root"].get()).unwrap();
        assert_eq!(
            root_cli["cliDefines"],
            serde_json::json!([["maxHeartbeats", "44444"], ["maxHeartbeats", "99999"]]),
        );

        // `resolve_from_meta` carries `rootLeanOptions` / `rootLeanArgs` and omits empty `"[]"`.
        let tmp = std::env::temp_dir().join(format!("leap-root-opts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [],
            "seedModules": [],
            "rootModules": [],
            "libs": [],
            "env": [],
            "customTargets": [],
            "rootLeanOptions": [{"name": "maxHeartbeats", "value": 20000, "frontend": true}],
            "rootLeanArgs": ["-Dpp.all=true"],
            "moreGlobalServerArgs": ["-Dpp.notation=false"],
            "rootServerOptions": []
        }))
        .unwrap();
        let (ws_plan, _) = resolve_from_meta(meta, &tmp.join("missing.txt"), &tmp).unwrap();
        let root_opts_v: serde_json::Value =
            serde_json::from_str(ws_plan.root_lean_options.as_deref().unwrap().get()).unwrap();
        assert_eq!(root_opts_v[0]["name"], "maxHeartbeats");
        assert_eq!(root_opts_v[0]["value"], 20000);
        assert_eq!(ws_plan.root_lean_args, vec!["-Dpp.all=true"]);
        assert!(ws_plan.root_server_options.is_none(), "empty [] rootServerOptions must normalize to None");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn resolve_from_meta_marks_by_src_owner_only_when_matching_find_module_by_src() {
        use super::*;
        let tmp = std::env::temp_dir().join(format!("leap-by-src-owner-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        std::fs::write(tmp.join("LibOnly.lean"), "def a := 1\n").unwrap();
        std::fs::write(tmp.join("Shared.lean"), "def s := 1\n").unwrap();
        std::fs::write(tmp.join("ExeOnly.lean"), "def e := 1\n").unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "targets": [
                {"target": "LibOnly", "modules": ["LibOnly"], "exe": null},
                {"target": "sharedexe", "modules": ["Shared"], "exe": {"root": "Shared", "file": tmp.join("sharedexe"), "link": null}},
                {"target": "exeonly", "modules": ["ExeOnly"], "exe": {"root": "ExeOnly", "file": tmp.join("exeonly"), "link": null}}
            ],
            "seedModules": [
                {
                    "name": "LibOnly",
                    "file": tmp.join("LibOnly.lean"),
                    "relFile": "LibOnly.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "MainLib",
                    "settings": [{"name": "pp.all", "value": false, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                },
                {
                    "name": "Shared",
                    "file": tmp.join("Shared.lean"),
                    "relFile": "Shared.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "sharedexe",
                    "settings": [{"name": "pp.all", "value": true, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                },
                {
                    "name": "ExeOnly",
                    "file": tmp.join("ExeOnly.lean"),
                    "relFile": "ExeOnly.lean",
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "libName": "exeonly",
                    "settings": [],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                }
            ],
            "rootModules": [],
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp,
                    "name": "MainLib",
                    "srcDir": tmp,
                    "roots": ["LibOnly", "Shared"],
                    "globs": [{"kind": "one", "name": "LibOnly"}, {"kind": "one", "name": "Shared"}],
                    "settings": [{"name": "pp.all", "value": false, "frontend": true}],
                    "leanArgs": [],
                    "weakLeanArgs": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
                }
            ],
            "env": [],
            "customTargets": []
        }))
        .unwrap();

        let (plan, _) = resolve_from_meta(meta, &tmp.join("missing.txt"), &tmp).unwrap();
        let by_name: std::collections::HashMap<&str, &Module> = plan.modules.iter().map(|m| (m.name.as_str(), m)).collect();
        assert!(by_name["LibOnly"].by_src_owner, "normal library module matches findModuleBySrc?");
        assert!(!by_name["Shared"].by_src_owner, "exe seed sharing a file with a library must NOT match findModuleBySrc?");
        assert!(!by_name["ExeOnly"].by_src_owner, "exe-only seed without owning library must NOT match cross-target reuse");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn workspace_catalog_resolves_siblings_targets_kept_and_falls_back_cleanly() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        let tmp = std::env::temp_dir().join(format!("leap-catalog-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("src/App")).unwrap();
        std::fs::create_dir_all(tmp.join("dep/Dep")).unwrap();
        std::fs::write(tmp.join("dep/Dep/Base.lean"), "def depBase := 1\n").unwrap();
        std::fs::write(tmp.join("src/App/Common.lean"), "import Dep.Base\ndef c := depBase\n").unwrap();
        std::fs::write(tmp.join("src/App/ModA.lean"), "import App.Common\ndef a := c\n").unwrap();
        std::fs::write(tmp.join("src/App/ModB.lean"), "import App.Common\ndef b := c\n").unwrap();
        std::fs::write(tmp.join("src/Main.lean"), "import App.ModA\ndef main : IO Unit := pure ()\n").unwrap();
        std::fs::write(tmp.join("Scratch.lean"), "def s := 1\n").unwrap();

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "App",
                    "srcDir": tmp.join("src").display().to_string(),
                    "roots": ["App"],
                    "globs": [{"kind": "submodules", "name": "App"}],
                    "settings": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": true, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep",
                    "pkgPrettyName": "dep",
                    "pkgDir": tmp.join("dep").display().to_string(),
                    "name": "Dep",
                    "srcDir": tmp.join("dep").display().to_string(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                }
            ],
            "exes": [
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws",
                    "name": "app_cli",
                    "file": tmp.join(".lake/build/bin/app-cli").display().to_string(),
                    "rootSrcStem": tmp.join("src/Main").display().to_string(),
                    "root": {
                        "name": "Main",
                        "file": tmp.join("src/Main.lean").display().to_string(),
                        "relFile": "src/Main.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws",
                        "pkgPrettyName": "ws",
                        "libName": "app_cli",
                        "settings": [],
                        "precompile": false,
                        "precompileImports": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                    }
                }
            ],
            "packages": [
                {"baseName": "ws", "keyName": "ws", "dir": tmp.to_str().unwrap(), "leanLibDir": tmp.join(".lake/build/lib/lean").to_str().unwrap(), "irDir": tmp.join(".lake/build/ir").to_str().unwrap(), "defaultTargets": ["App"], "customTargets": ["auditModules"]},
                {"baseName": "dep", "keyName": "dep", "dir": tmp.join("dep").to_str().unwrap(), "leanLibDir": tmp.join("dep/.lake/build/lib/lean").to_str().unwrap(), "irDir": tmp.join("dep/.lake/build/ir").to_str().unwrap(), "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();

        let kept = tmp.join("dependencies.txt");
        std::fs::write(&kept, "Dep.Base\n").unwrap();

        // 1. Sibling file path resolves directly with preserved natives and kept external deps.
        match resolve_targets_from_catalog(&catalog, &[tmp.join("src/App/ModB.lean").display().to_string()], &kept, &tmp) {
            CatalogResolve::Resolved { plan, listed_dirs, .. } => {
                assert_eq!(plan.targets.len(), 1);
                assert_eq!(plan.targets[0].modules, vec!["App.ModB"]);
                let names: Vec<&str> = plan.modules.iter().map(|m| m.name.as_str()).collect();
                assert_eq!(names, vec!["Dep.Base", "App.Common", "App.ModB"]);
                assert_eq!(plan.natives.len(), 1);
                assert_eq!(plan.natives[0].library, "App");
                assert!(!listed_dirs.is_empty(), "root_modules glob dir must be tracked for invalidation");
            }
            _ => panic!("expected sibling file resolution"),
        }

        // 2. Named module target resolves directly.
        match resolve_targets_from_catalog(&catalog, &[String::from("App.ModA")], &kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert_eq!(plan.targets[0].modules, vec!["App.ModA"]);
            }
            _ => panic!("expected named module resolution"),
        }

        // 3. Executable target resolves with exe metadata.
        match resolve_targets_from_catalog(&catalog, &[String::from("app_cli")], &kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert_eq!(plan.targets[0].exe.as_ref().unwrap().root, "Main");
            }
            _ => panic!("expected exe resolution"),
        }

        // 4. Scratch file outside declared libs returns UnknownTarget (matching Lake) without spawning resolver.
        assert!(matches!(
            resolve_targets_from_catalog(&catalog, &[tmp.join("Scratch.lean").display().to_string()], &kept, &tmp),
            CatalogResolve::UnknownTarget
        ));

        // 5. Facets (`:`), `@pkg`, custom targets, and unknown bare specs fall back cleanly to `LakeOptions`.
        for spec in ["App.ModA:olean", "+App.ModA:olean", "@ws/App", "auditModules", "app-cli", "NoSuchTarget"] {
            assert!(
                matches!(resolve_targets_from_catalog(&catalog, &[spec.to_owned()], &kept, &tmp), CatalogResolve::Fallback),
                "expected Fallback for `{spec}`"
            );
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn workspace_catalog_preserves_exact_library_seed_and_root_exe_order_on_overlap() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        let tmp = std::env::temp_dir().join(format!("leap-catalog-overlap-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(tmp.join("srcA/Foo")).unwrap();
        std::fs::create_dir_all(tmp.join("srcB/Foo")).unwrap();
        std::fs::create_dir_all(tmp.join("exe1")).unwrap();
        std::fs::create_dir_all(tmp.join("exe2")).unwrap();
        std::fs::create_dir_all(tmp.join("dep/Dep")).unwrap();

        std::fs::write(tmp.join("dep/Dep/Base.lean"), "def base := 0\n").unwrap();
        std::fs::write(tmp.join("srcA/Foo/Sibling.lean"), "def sibling := 0\n").unwrap();
        std::fs::write(tmp.join("srcA/Foo/Bar.lean"), "def fromA := 1\n").unwrap();
        std::fs::write(tmp.join("srcB/Foo/Bar.lean"), "import Dep.Base\ndef fromB := 2\n").unwrap();
        std::fs::write(tmp.join("exe1/SharedMain.lean"), "import Dep.Base\ndef main1 := 1\n").unwrap();
        std::fs::write(tmp.join("exe2/SharedMain.lean"), "def main2 := 2\n").unwrap();

        // In `lakefile.lean`: LibB declared first (lower priority), LibA declared second (higher priority);
        // exeFirst declared first, exeSecond declared second. `catalog.libs` and `catalog.exes` store each
        // package's entries reversed (matching `LakeOptions.workspaceMeta`).
        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "ws",
            "rootBaseName": "ws",
            "libs": [
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws.0",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "LibA",
                    "srcDir": tmp.join("srcA").display().to_string(),
                    "roots": ["Foo"],
                    "globs": [{"kind": "submodules", "name": "Foo"}],
                    "settings": [["autoImplicit", true]],
                    "leanArgs": ["-DA=1"],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "ws",
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws.0",
                    "pkgPrettyName": "ws",
                    "pkgDir": tmp.display().to_string(),
                    "name": "LibB",
                    "srcDir": tmp.join("srcB").display().to_string(),
                    "roots": ["Foo"],
                    "globs": [{"kind": "submodules", "name": "Foo"}],
                    "settings": [["autoImplicit", false]],
                    "leanArgs": ["-DB=1"],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": true, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                },
                {
                    "pkgId": "dep",
                    "pkgBaseName": "dep",
                    "pkgKeyName": "dep.1",
                    "pkgPrettyName": "dep",
                    "pkgDir": tmp.join("dep").display().to_string(),
                    "name": "Dep",
                    "srcDir": tmp.join("dep").display().to_string(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [],
                    "precompile": false,
                    "precompileImports": false,
                    "allowNonModules": true,
                    "requiresModuleSystem": false,
                    "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                }
            ],
            "exes": [
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws.0",
                    "name": "exeSecond",
                    "file": tmp.join(".lake/build/bin/exeSecond").display().to_string(),
                    "rootSrcStem": tmp.join("exe2/SharedMain").display().to_string(),
                    "root": {
                        "name": "SharedMain",
                        "file": tmp.join("exe2/SharedMain.lean").display().to_string(),
                        "relFile": "exe2/SharedMain.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws.0",
                        "pkgPrettyName": "ws",
                        "libName": "exeSecond",
                        "settings": [["autoImplicit", true]],
                        "leanArgs": ["-DEXE=2"],
                        "precompile": false,
                        "precompileImports": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                    }
                },
                {
                    "pkgBaseName": "ws",
                    "pkgKeyName": "ws.0",
                    "name": "exeFirst",
                    "file": tmp.join(".lake/build/bin/exeFirst").display().to_string(),
                    "rootSrcStem": tmp.join("exe1/SharedMain").display().to_string(),
                    "root": {
                        "name": "SharedMain",
                        "file": tmp.join("exe1/SharedMain.lean").display().to_string(),
                        "relFile": "exe1/SharedMain.lean",
                        "pkgId": "ws",
                        "pkgBaseName": "ws",
                        "pkgKeyName": "ws.0",
                        "pkgPrettyName": "ws",
                        "libName": "exeFirst",
                        "settings": [["autoImplicit", false]],
                        "leanArgs": ["-DEXE=1"],
                        "precompile": false,
                        "precompileImports": false,
                        "allowNonModules": true,
                        "requiresModuleSystem": false,
                        "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                    }
                }
            ],
            "packages": [
                {"baseName": "ws", "keyName": "ws.0", "dir": tmp.to_str().unwrap(), "leanLibDir": tmp.join(".lake/build/lib/lean").to_str().unwrap(), "irDir": tmp.join(".lake/build/ir").to_str().unwrap(), "defaultTargets": ["LibB"], "customTargets": []},
                {"baseName": "dep", "keyName": "dep.1", "dir": tmp.join("dep").to_str().unwrap(), "leanLibDir": tmp.join("dep/.lake/build/lib/lean").to_str().unwrap(), "irDir": tmp.join("dep/.lake/build/ir").to_str().unwrap(), "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();

        let no_kept = tmp.join("no-dependencies.txt");
        let with_kept = tmp.join("dependencies.txt");
        std::fs::write(&with_kept, "Dep.Base\n").unwrap();

        for kept in [&no_kept, &with_kept] {
            // 1. Explicit lower-priority source file (`srcB/Foo/Bar.lean`) must pick `srcB/Foo/Bar.lean`,
            // LibB's options/args, and LibB's natives — never LibA!
            match resolve_targets_from_catalog(&catalog, &[tmp.join("srcB/Foo/Bar.lean").display().to_string()], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                    assert_eq!(bar.lean_args, vec!["-DB=1"]);
                    assert!(plan.modules.iter().any(|m| m.name == "Dep.Base"), "srcB/Foo/Bar imports Dep.Base");
                    assert_eq!(plan.natives.len(), 1);
                    assert_eq!(plan.natives[0].library, "LibB");
                }
                _ => panic!("expected srcB/Foo/Bar.lean resolution"),
            }

            // 2. Explicit lower-priority library target (`LibB`) must pick `srcB/Foo/Bar.lean`, LibB options/args & natives.
            match resolve_targets_from_catalog(&catalog, &[String::from("LibB")], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                    assert_eq!(bar.lean_args, vec!["-DB=1"]);
                    assert_eq!(plan.natives.len(), 1);
                    assert_eq!(plan.natives[0].library, "LibB");
                }
                _ => panic!("expected LibB resolution"),
            }

            // 3. Explicit higher-priority library target (`LibA`) must pick `srcA/Foo/Bar.lean`, LibA options/args & NO natives,
            // even with `dependencies.txt` where LibB comes earlier in `rootModules`.
            match resolve_targets_from_catalog(&catalog, &[String::from("LibA")], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcA/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",true]]"#);
                    assert_eq!(bar.lean_args, vec!["-DA=1"]);
                    assert!(plan.natives.is_empty());
                }
                _ => panic!("expected LibA resolution"),
            }

            // 4. Plain / `+` ambiguous module name (`Foo.Bar` / `+Foo.Bar`) picks highest-priority LibA (matching Lake).
            for spec in ["Foo.Bar", "+Foo.Bar"] {
                match resolve_targets_from_catalog(&catalog, &[spec.to_owned()], kept, &tmp) {
                    CatalogResolve::Resolved { plan, .. } => {
                        let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                        assert_eq!(bar.file, tmp.join("srcA/Foo/Bar.lean"));
                        assert_eq!(bar.settings.get(), r#"[["autoImplicit",true]]"#);
                        assert_eq!(bar.lean_args, vec!["-DA=1"]);
                    }
                    _ => panic!("expected {spec} resolution"),
                }
            }

            // 5. Default targets (`LibB`) must also seed LibB.
            match resolve_targets_from_catalog(&catalog, &[], kept, &tmp) {
                CatalogResolve::Resolved { plan, .. } => {
                    let bar = plan.modules.iter().find(|m| m.name == "Foo.Bar").expect("Foo.Bar");
                    assert_eq!(bar.file, tmp.join("srcB/Foo/Bar.lean"));
                    assert_eq!(bar.settings.get(), r#"[["autoImplicit",false]]"#);
                }
                _ => panic!("expected default target LibB resolution"),
            }
        }

        // 6. Root exe seed order with `dependencies.txt`: `exeFirst` (declared first in `ws.root.leanExes`,
        // imports `Dep.Base`) must be seeded before `exeSecond` (declared second, does NOT import `Dep.Base`).
        // A module named with its package resolves here when nothing else has one of the name, and no import of its plan's either.
        let of = |catalog: &WorkspaceCatalog, spec: &str| match resolve_targets_from_catalog(catalog, &[spec.to_owned()], &no_kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => Some(plan.modules.iter().map(|m| (m.name.clone(), m.package.clone().unwrap())).collect::<Vec<_>>()),
            CatalogResolve::Fallback => None,
            _ => panic!("{spec}: neither resolved nor Lake's"),
        };
        let base = ("Dep.Base".to_string(), "dep".to_string());
        assert_eq!(of(&catalog, "@dep/+Dep.Base").unwrap(), std::slice::from_ref(&base));
        // Two libraries of `ws` have Foo.Bar: its default target builds the one's, and the name alone means the other's.
        for spec in ["@ws/+Foo.Bar", "@ws/+Dep.Base", "@dep/+Foo.Bar", "@dep/+Dep.Base:olean", "@none/+Dep.Base", "@dep.1/+Dep.Base", "@dep", "@ws/+SharedMain"] {
            assert!(of(&catalog, spec).is_none(), "expected Fallback for `{spec}`");
        }
        // `dep` has an executable of a root that the workspace's library has a module of, and a module that imports it.
        std::fs::write(tmp.join("dep/Dep/Uses.lean"), "import Foo.Sibling\n").unwrap();
        let mut two = catalog.clone();
        two.root = Some("other".into());
        two.libs.remove(1);
        assert_eq!(of(&two, "@ws/+Foo.Bar").unwrap(), [("Foo.Bar".to_string(), "ws".to_string())]);
        assert!(of(&two, "@dep/+Dep.Uses").unwrap().contains(&("Foo.Sibling".to_string(), "ws".to_string())));
        let mut exe = two.exes[0].clone();
        (exe.pkg_base_name, exe.pkg_key_name, exe.root.name) = ("dep".into(), "dep.1".into(), "Foo.Sibling".into());
        (exe.root.pkg_id, exe.root.pkg_base_name, exe.root.pkg_key_name) = (Some("dep".into()), "dep".into(), "dep.1".into());
        two.exes.push(exe);
        assert!(of(&two, "@dep/+Foo.Sibling").is_none() && of(&two, "@ws/+Foo.Sibling").is_none());
        assert_eq!(of(&two, "@dep/+Dep.Base").unwrap(), [base]);
        // Its executable takes nothing of that library's native code.
        two.exes[2].name = "depexe".into();
        two.libs[0].has_natives = true;
        match resolve_targets_from_catalog(&two, &["depexe".to_string()], &no_kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => assert!(plan.modules.iter().any(|m| m.name == "Foo.Sibling" && m.package.as_deref() == Some("dep")) && plan.natives.is_empty()),
            _ => panic!("expected depexe resolution"),
        }
        assert!(of(&two, "@dep/+Dep.Uses").is_none(), "an import that two packages have");
        // Of the workspace's own modules none enters the cache: a dependency's import of one is no reason to ask Lake.
        two.root = Some("ws".into());
        assert!(of(&two, "@dep/+Dep.Uses").is_some());

        // Remove `srcB/Foo/Bar.lean`'s import of `Dep.Base` so `Dep.Base` is kept ONLY if `exeFirst` seeds `SharedMain`.
        std::fs::write(tmp.join("srcB/Foo/Bar.lean"), "def fromB := 2\n").unwrap();
        match resolve_targets_from_catalog(&catalog, &[tmp.join("srcA/Foo/Sibling.lean").display().to_string()], &with_kept, &tmp) {
            CatalogResolve::Resolved { plan, .. } => {
                assert!(
                    plan.modules.iter().any(|m| m.name == "Dep.Base"),
                    "exeFirst must seed SharedMain before exeSecond in rootModules so Dep.Base stays kept"
                );
            }
            _ => panic!("expected sibling resolution with root exe kept check"),
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn catalog_preserves_path_and_symlink_parity() {
        use super::*;
        let tmp = std::env::temp_dir().join(format!("leap-catalog-parity-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let tmp = std::fs::canonicalize(&tmp).unwrap();
        let ws = tmp.join("ws");
        std::fs::create_dir_all(ws.join("Lib")).unwrap();
        std::fs::create_dir_all(ws.join("real/deep")).unwrap();
        std::fs::create_dir_all(tmp.join("outside")).unwrap();
        std::fs::write(ws.join("Lib/Foo.lean"), "def foo := 1\n").unwrap();
        std::fs::write(tmp.join("outside/Target.lean"), "def sym := 2\n").unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(ws.join("real/deep"), ws.join("link_dir")).unwrap();
            std::os::unix::fs::symlink(tmp.join("outside/Target.lean"), ws.join("Lib/Sym.lean")).unwrap();
            std::os::unix::fs::symlink(ws.join("Lib/Foo.lean"), ws.join("stray_link.lean")).unwrap();
            std::os::unix::fs::symlink(&ws, tmp.join("ws_link")).unwrap();
        }

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "pkg",
            "rootBaseName": "pkg",
            "libs": [{
                "pkgId": "pkg",
                "pkgBaseName": "pkg",
                "pkgKeyName": "pkg",
                "pkgPrettyName": "pkg",
                "pkgDir": ws.display().to_string(),
                "name": "Lib",
                "srcDir": ws.display().to_string(),
                "roots": ["Lib"],
                "globs": [{ "kind": "submodules", "name": "Lib" }],
                "settings": [],
                "leanArgs": [],
                "precompile": false,
                "precompileImports": false,
                "allowNonModules": true,
                "requiresModuleSystem": false,
                "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
            }],
            "exes": [],
            "packages": [{ "baseName": "pkg", "keyName": "pkg", "dir": ws.to_str().unwrap(), "leanLibDir": ws.join(".lake/build/lib/lean").to_str().unwrap(), "irDir": ws.join(".lake/build/ir").to_str().unwrap(), "defaultTargets": ["Lib"], "customTargets": [] }],
            "env": [],
            "rootLeanOptions": [],
            "rootLeanArgs": [],
            "moreGlobalServerArgs": [],
            "rootServerOptions": []
        }))
        .unwrap();
        let no_kept = ws.join("no-dependencies.txt");

        // Clean relative path resolves through the catalog.
        assert!(matches!(
            resolve_targets_from_catalog(&catalog, &[String::from("Lib/Foo.lean")], &no_kept, &ws),
            CatalogResolve::Resolved { .. }
        ));

        // `.`, `..`, `//`, and trailing `/` must fall back to LakeOptions (matching Linux `FilePath.normalize`).
        for spec in [
            "./Lib/Foo.lean",
            "Lib/./Foo.lean",
            "Lib//Foo.lean",
            "Lib/Foo.lean/",
            "missing/../Lib/Foo.lean",
            "link_dir/../Lib/Foo.lean",
        ] {
            assert!(
                matches!(
                    resolve_targets_from_catalog(&catalog, &[String::from(spec)], &no_kept, &ws),
                    CatalogResolve::Fallback
                ),
                "expected Fallback for {spec}"
            );
        }

        #[cfg(unix)]
        {
            // Symlinked file inside library resolves lexically to `Lib.Sym`, not its outside target.
            match resolve_targets_from_catalog(&catalog, &[String::from("Lib/Sym.lean")], &no_kept, &ws) {
                CatalogResolve::Resolved { plan, .. } => {
                    assert_eq!(plan.targets[0].target, "Lib.Sym");
                    assert_eq!(plan.modules[0].file, ws.join("Lib/Sym.lean"));
                }
                _ => panic!("expected Lib/Sym.lean to resolve lexically to Lib.Sym"),
            }
            // Symlink inside workspace root outside every library must NOT canonicalize to `Lib.Foo`.
            assert!(matches!(
                resolve_targets_from_catalog(&catalog, &[String::from("stray_link.lean")], &no_kept, &ws),
                CatalogResolve::Fallback
            ));
            // Path through an external symlinked workspace root resolves via `canonicalize` and records `real_paths`.
            let ext_spec = tmp.join("ws_link/Lib/Foo.lean");
            match resolve_targets_from_catalog(&catalog, &[ext_spec.display().to_string()], &no_kept, &ws) {
                CatalogResolve::Resolved { plan, real_paths, .. } => {
                    assert_eq!(plan.targets[0].target, "Lib.Foo");
                    assert!(real_paths.contains(&ext_spec));
                }
                _ => panic!("expected external symlinked workspace path to resolve"),
            }
        }

        // A library whose `srcDir` contains `..` or `.` segments must also fall back.
        let mut dotdot_catalog = catalog.clone();
        dotdot_catalog.libs[0].src_dir = ws.join("real/../Lib");
        assert!(matches!(
            resolve_targets_from_catalog(&dotdot_catalog, &[String::from("Lib/Foo.lean")], &no_kept, &ws),
            CatalogResolve::Fallback
        ));

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn dependencies_order_is_canonical_across_input_orders() {
        use super::Plan;
        let mk_mod = |name: &str, pkg: &str, imps: &[&str]| {
            serde_json::json!({
                "name": name,
                "file": format!("{name}.lean"),
                "package": pkg,
                "module": false,
                "imports": imps.iter().map(|&m| serde_json::json!({
                    "module": m,
                    "isExported": false,
                    "importAll": false,
                    "isMeta": false,
                })).collect::<Vec<_>>(),
                "settings": [],
                "precompile": false,
                "precompileImports": false,
            })
        };
        let make_plan = |mods: Vec<serde_json::Value>| -> Plan {
            serde_json::from_value(serde_json::json!({
                "root": "root",
                "targets": [],
                "modules": mods,
                "env": [],
                "natives": [],
                "leanVersion": lean_rt::patches::base().version,
            }))
            .expect("valid test plan")
        };
        let p1 = make_plan(vec![
            mk_mod("Dep.Z", "dep", &[]),
            mk_mod("Dep.A", "dep", &[]),
            mk_mod("Dep.M", "dep", &["Dep.Z"]),
            mk_mod("Root.One", "root", &["Dep.M", "Dep.A"]),
        ]);
        let p2 = make_plan(vec![
            mk_mod("Dep.A", "dep", &[]),
            mk_mod("Dep.Z", "dep", &[]),
            mk_mod("Dep.M", "dep", &["Dep.Z"]),
            mk_mod("Root.Two", "root", &["Dep.A", "Dep.M"]),
        ]);
        let d1: Vec<&str> = p1.dependencies().into_iter().map(|m| m.name.as_str()).collect();
        let d2: Vec<&str> = p2.dependencies().into_iter().map(|m| m.name.as_str()).collect();
        assert_eq!(d1, vec!["Dep.A", "Dep.Z", "Dep.M"]);
        assert_eq!(d1, d2);
        // A package of fewer modules comes after the largest one and what that one is built over, wherever its modules' names stand.
        let p3 = make_plan(vec![
            mk_mod("A.More", "more", &["Base"]),
            mk_mod("Base", "base", &[]),
            mk_mod("Dep.A", "dep", &["Base"]),
            mk_mod("Dep.M", "dep", &["Dep.Z"]),
            mk_mod("Dep.Z", "dep", &[]),
            mk_mod("Base.Other", "base", &[]),
            mk_mod("Root.Three", "root", &["A.More", "Dep.M"]),
        ]);
        let d3: Vec<&str> = p3.dependencies().into_iter().map(|m| m.name.as_str()).collect();
        assert_eq!(d3, vec!["Base", "Dep.A", "Dep.Z", "Dep.M", "A.More", "Base.Other"]);

        // Verify compact binary Plan round-trip preserves JSON equivalence, including NativeFiles
        // with empty hash/inputs (which serde `skip_serializing_if` would omit under positional bincode).
        let mut p1_with_natives = p1.clone();
        p1_with_natives.native_files = Some(vec![super::NativeFile {
            package: "pkg".into(),
            library: "lib".into(),
            modules: vec!["Dep.A".into()],
            file: None,
            foreign: Default::default(),
            hash: String::new(),
            inputs: Vec::new(),
            trace: None,
        }]);
        // The CLI reloads the run plan to pack dependencies after a streamed build.
        let module = &mut p1_with_natives.modules[2];
        module.module = true;
        module.precompile = true;
        module.olean = Some("Dep/M.olean".into());
        module.warnings = vec!["module warning".into()];
        module.lean_args = vec!["-Dpp.universes=true".into()];
        module.weak_lean_args = vec!["-Dpp.all=true".into()];
        module.server_options = Some(serde_json::from_str(r#"[["pp.all", true]]"#).unwrap());
        module.skip_stock_olean = true;
        module.cli_defines = vec![("pp.proofs".into(), "false".into())];
        module.raw_lean = true;
        module.by_src_owner = true;
        let bin = p1_with_natives.to_bin();
        let rt = Plan::from_bin(&bin).expect("decode binary plan with empty native file fields");
        assert_eq!(
            serde_json::to_vec(&p1_with_natives).unwrap(),
            serde_json::to_vec(&rt).unwrap(),
            "binary plan round-trip must preserve all fields"
        );
    }

    #[test]
    fn resolve_targets_from_catalog_captures_headers_dirs_and_kept_for_snapshot_invalidation() {
        use super::{CatalogResolve, WorkspaceCatalog, resolve_targets_from_catalog};
        use crate::build::plan_cache;
        use lean_rt::prims::io::Observed;
        use std::collections::HashSet;

        let root = std::env::temp_dir().join(format!(
            "leap-plan-capture-test-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("App")).unwrap();
        std::fs::create_dir_all(root.join("dep/Dep")).unwrap();
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\n").unwrap();
        std::fs::write(root.join("dep/Dep/A.lean"), "def a := 1\n").unwrap();
        std::fs::write(root.join("dep/Dep/B.lean"), "def b := 2\n").unwrap();
        std::fs::write(root.join("lakefile.toml"), "name = \"app\"\n").unwrap();

        let catalog: WorkspaceCatalog = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "libs": [
                {
                    "name": "App", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app", "pkgId": "app",
                    "pkgDir": root.to_str().unwrap(), "srcDir": root.to_str().unwrap(),
                    "roots": ["App"],
                    "globs": [{"kind": "submodules", "name": "App"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": true,
                    "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                },
                {
                    "name": "Dep", "pkgBaseName": "dep", "pkgKeyName": "dep", "pkgPrettyName": "dep", "pkgId": "dep",
                    "pkgDir": root.join("dep").to_str().unwrap(), "srcDir": root.join("dep").to_str().unwrap(),
                    "roots": ["Dep"],
                    "globs": [{"kind": "submodules", "name": "Dep"}],
                    "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": true,
                    "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false
                }
            ],
            "exes": [],
            "packages": [
                {"keyName": "app", "baseName": "app", "dir": root.to_str().unwrap(), "leanLibDir": root.join(".lake/build/lib/lean").to_str().unwrap(), "irDir": root.join(".lake/build/ir").to_str().unwrap(), "defaultTargets": ["App"], "customTargets": []},
                {"keyName": "dep", "baseName": "dep", "dir": root.join("dep").to_str().unwrap(), "leanLibDir": root.join("dep/.lake/build/lib/lean").to_str().unwrap(), "irDir": root.join("dep/.lake/build/ir").to_str().unwrap(), "defaultTargets": ["Dep"], "customTargets": []}
            ],
            "env": []
        }))
        .unwrap();

        let mut base_obs = Observed::default();
        base_obs.read.insert(root.join("lakefile.toml"));
        let base_snap = plan_cache::snapshot_value(&base_obs, &[]).unwrap();

        let kept = root.join(".lake/leap/dependencies.txt");
        std::fs::create_dir_all(kept.parent().unwrap()).unwrap();
        let CatalogResolve::Resolved {
            plan,
            plan_bytes,
            mut scanned,
            listed_dirs,
            checked_paths,
            real_paths,
        } = resolve_targets_from_catalog(&catalog, &[], &kept, &root)
        else {
            panic!("expected CatalogResolve::Resolved");
        };

        // Simulate concurrent edits after resolution and before snapshot persistence:
        // 1) App/Main.lean adds import Dep.B
        // 2) App/New.lean is added to the globbed App/ directory
        // 3) lakefile.toml changes
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\nimport Dep.B\n").unwrap();
        std::fs::write(root.join("App/New.lean"), "def n := 3\n").unwrap();
        std::fs::write(root.join("lakefile.toml"), "name = \"app2\"\n").unwrap();

        let mut obs = base_obs.clone();
        obs.read.insert(kept.clone());
        obs.stat.insert(kept.clone());
        for f in &scanned.files {
            obs.read.insert(f.clone());
            obs.real.insert(f.clone());
        }
        for d in listed_dirs {
            obs.listed.insert(d);
        }
        for p in checked_paths {
            obs.stat.insert(p.clone());
            obs.lstat.insert(p);
        }
        for p in real_paths {
            obs.real.insert(p);
        }
        let source_set: HashSet<&std::path::Path> = plan
            .modules
            .iter()
            .map(|m| m.file.as_path())
            .chain(scanned.files.iter().map(std::path::PathBuf::as_path))
            .collect();
        let snap = plan_cache::snapshot_captured(
            &obs,
            &source_set,
            Some(scanned.taken),
            &mut scanned.captured,
            Some((&base_obs, &base_snap)),
            &[],
        )
        .unwrap();
        let entry = root.join(".lake/leap/plans/test-entry");
        let plan_hash = *blake3::hash(&plan_bytes).as_bytes();
        assert!(plan_cache::store_snapshot_in_context(&entry, None, &plan_bytes, &obs, &snap));

        // Writing dependencies.txt and refreshing must NOT absorb any of the 3 concurrent edits.
        std::fs::write(&kept, b"Dep.A\n").unwrap();
        plan_cache::refresh_file(&entry, &kept, b"Dep.A\n", Some(&plan_hash));
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "concurrent edits must invalidate");

        // Revert all 3 edits one by one: lookup stays None until all 3 match.
        std::fs::write(root.join("App/Main.lean"), "import Dep.A\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "App/New.lean and lakefile.toml still differ");
        std::fs::remove_file(root.join("App/New.lean")).unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "lakefile.toml still differs");
        std::fs::write(root.join("lakefile.toml"), "name = \"app\"\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_some(), "clean state with refreshed dependencies.txt must hit");

        // Changing dependencies.txt content afterwards must invalidate.
        std::fs::write(&kept, b"Dep.A\nDep.B\n").unwrap();
        assert!(plan_cache::lookup(&entry, &[]).is_none(), "dependencies.txt content change must invalidate");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn resolve_from_meta_uses_kept_text_without_absorbing_concurrent_dependencies_file() {
        use super::{WorkspaceMeta, resolve_from_meta};
        use crate::build::plan_cache;
        use lean_rt::prims::io::Observed;
        use std::collections::HashSet;

        let root = std::env::temp_dir().join(format!(
            "leap-meta-kept-race-{}",
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("App")).unwrap();
        std::fs::create_dir_all(root.join(".lake/leap")).unwrap();
        std::fs::write(root.join("App/Main.lean"), "def mainVal := 1\n").unwrap();
        let kept = root.join(".lake/leap/dependencies.txt");

        // LakeOptions saw dependencies.txt as missing (keptChecked = true, keptText = null) and emitted no rootModules.
        // Before Rust runs resolve_from_meta, a concurrent build creates dependencies.txt on disk!
        std::fs::write(&kept, b"SomeDep\n").unwrap();

        let meta: WorkspaceMeta = serde_json::from_value(serde_json::json!({
            "root": "app",
            "rootBaseName": "app",
            "targets": [],
            "seedModules": [{
                "name": "App.Main",
                "file": root.join("App/Main.lean").to_str().unwrap(),
                "relFile": "App/Main.lean",
                "pkgId": "app",
                "pkgBaseName": "app",
                "pkgKeyName": "app",
                "pkgPrettyName": "app",
                "libName": "App",
                "settings": [],
                "precompile": false,
                "precompileImports": false,
                "allowNonModules": true,
                "requiresModuleSystem": false,
                "hasNatives": false, "plugins": [], "exeInputs": false,
                "elabOnlyDefault": false,
                "native": null
            }],
            "rootModules": [],
            "libs": [{
                "name": "App", "pkgBaseName": "app", "pkgKeyName": "app", "pkgPrettyName": "app", "pkgId": "app",
                "pkgDir": root.to_str().unwrap(), "srcDir": root.to_str().unwrap(),
                "roots": ["App"],
                "globs": [{"kind": "submodules", "name": "App"}],
                "settings": [], "precompile": false, "precompileImports": false, "allowNonModules": true,
                "requiresModuleSystem": false, "hasNatives": false, "plugins": [], "exeInputs": false, "elabOnlyDefault": false, "native": null
            }],
            "exes": [],
            "packages": [{"keyName": "app", "baseName": "app", "dir": root.to_str().unwrap(), "leanLibDir": root.join(".lake/build/lib/lean").to_str().unwrap(), "irDir": root.join(".lake/build/ir").to_str().unwrap(), "defaultTargets": ["App"], "customTargets": []}],
            "env": [],
            "keptChecked": true,
            "keptText": null
        }))
        .unwrap();

        let (plan, mut scanned) = resolve_from_meta(meta, &kept, &root).unwrap();
        let plan_bytes = serde_json::to_vec(&plan).unwrap();
        let mut obs = Observed::default();
        obs.read.insert(kept.clone());
        obs.stat.insert(kept.clone());
        for f in &scanned.files {
            obs.read.insert(f.clone());
            obs.real.insert(f.clone());
        }
        let sources: HashSet<&std::path::Path> = plan
            .modules
            .iter()
            .map(|m| m.file.as_path())
            .chain(scanned.files.iter().map(std::path::PathBuf::as_path))
            .collect();
        let snap = plan_cache::snapshot_captured(
            &obs,
            &sources,
            Some(scanned.taken),
            &mut scanned.captured,
            None,
            &[],
        )
        .unwrap();
        let entry = root.join(".lake/leap/plans/test-kept-race");
        assert!(plan_cache::store_snapshot_in_context(&entry, None, &plan_bytes, &obs, &snap));

        // Snapshot recorded Missing for dependencies.txt (matching LakeOptions), so lookup against the concurrent file must miss!
        assert!(
            plan_cache::lookup(&entry, &[]).is_none(),
            "concurrent dependencies.txt creation between LakeOptions and resolve_from_meta must invalidate"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn plan_bin_round_trips_standalone_natives() {
        use super::{Natives, Plan, StandaloneNativePkg};
        use std::path::PathBuf;
        let s_empty = StandaloneNativePkg {
            dir: PathBuf::from("/tmp/pkg-a"),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: Vec::new(),
        };
        let s_opts = StandaloneNativePkg {
            dir: PathBuf::from("/tmp/pkg-b"),
            rel_config_file: "lakefile.lean".into(),
            lake_opts: vec![("errorOnBuild".into(), "msg".into())],
        };
        let plan = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: Vec::new(),
            env: Vec::new(),
            natives: vec![
                Natives { package: "a".into(), library: "LA".into(), modules: vec!["A".into()], links: true, standalone: None },
                Natives { package: "b".into(), library: "LB".into(), modules: vec!["B".into()], links: true, standalone: Some(s_empty.clone()) },
                Natives { package: "c".into(), library: "LC".into(), modules: vec!["C".into()], links: true, standalone: Some(s_opts.clone()) },
            ],
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: vec![("a".into(), "/tmp/repo".into())],
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };
        let decoded = Plan::from_bin(&plan.to_bin()).expect("Plan::from_bin must round-trip standalone natives");
        assert_eq!(decoded.git_checkouts, plan.git_checkouts);
        assert_eq!(decoded.natives.len(), 3);
        assert_eq!(decoded.natives[0].standalone, None);
        assert_eq!(decoded.natives[1].standalone, Some(s_empty));
        assert_eq!(decoded.natives[2].standalone, Some(s_opts));
    }

    /// A dependency's module that a build takes for the workspace's own keeps its settings, and so its key, there and in the build's own process.
    #[test]
    fn a_module_taken_for_the_workspaces_own_keeps_the_settings_of_its_package() {
        let module = |package: &str| super::Module { package: Some(package.into()), raw_lean: false, ..crate::cli::file_module("Dep.A", std::path::Path::new("/tmp/dep/Dep/A.lean"), false, Vec::new()) };
        let plan = |package: &str, package_of: rustc_hash::FxHashMap<String, Option<String>>| super::Plan {
            load_tables: None,
            package_of,
            root: Some("app".into()), targets: Vec::new(), modules: vec![module(package)], env: Vec::new(), natives: Vec::new(), leap_only: false, olean_only: false,
            custom_targets: Vec::new(), elab_only_targets: Vec::new(), needs: Vec::new(), native_files: None, root_lean_options: None, root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(), root_server_options: None, git_checkouts: Vec::new(), lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(), source_hash: None,
        };
        let settings = |plan: &super::Plan| plan.settings()["Dep.A"].get().to_owned();
        let of_dep = settings(&plan("dep", Default::default()));
        let taken = plan("app", [("Dep.A".to_owned(), Some("dep".to_owned()))].into_iter().collect());
        assert_ne!(settings(&plan("app", Default::default())), of_dep);
        assert_eq!(settings(&taken), of_dep);
        assert_eq!(settings(&super::Plan::from_bin(&taken.to_bin()).expect("a plan")), of_dep);
        assert_eq!(settings(&super::Plan::from_run_bin(&taken.to_run_bin(None, &[])).expect("a run plan").0), of_dep);
    }

    #[test]
    fn run_plan_bin_preserves_precomputed_native_keys_and_settings_for_filters() {
        use super::{Import, Module, NativeFile, Natives, Plan};
        use serde_json::value::RawValue;
        use std::path::PathBuf;

        let raw = || RawValue::from_string("[]".into()).unwrap();
        let dep_mod = Module {
            name: "Dep.Native".into(),
            file: PathBuf::from("/tmp/Dep/Native.lean"),
            package: Some("dep".into()),
            module: false,
            imports: Vec::new(),
            settings: raw(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false, given_imports: false, given_module: false,
            plugins: Vec::new(),
            native: None,
        };
        let leaf_mod = Module {
            name: "Ws.Leaf".into(),
            file: PathBuf::from("/tmp/Ws/Leaf.lean"),
            package: Some("ws".into()),
            module: false,
            imports: vec![Import { module: "Dep.Native".into(), import_all: false, is_exported: true, is_meta: false }],
            settings: raw(),
            precompile: false,
            warnings: Vec::new(),
            olean: None,
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            skip_stock_olean: false,
            olean_as_is: None,
            untraced_olean: false,
            cli_defines: Vec::new(),
            raw_lean: false,
            by_src_owner: false, given_imports: false, given_module: false,
            plugins: Vec::new(),
            native: None,
        };
        let native_row = NativeFile {
            package: "dep".into(),
            library: "DepNative".into(),
            modules: vec!["Dep.Native".into()],
            file: None,
            foreign: Default::default(),
            hash: String::new(),
            inputs: Vec::new(),
            trace: None,
        };
        let full = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("ws".into()),
            targets: Vec::new(),
            modules: vec![dep_mod, leaf_mod.clone()],
            env: Vec::new(),
            natives: vec![Natives {
                package: "dep".into(),
                library: "DepNative".into(),
                modules: vec!["Dep.Native".into()],
                links: true,
                standalone: None,
            }],
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: Some(vec![native_row]),
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: super::WorkspaceLayout::default(),
            source_hash: None,
        };
        let full_resolved = full.resolve_natives_for_run(std::path::Path::new("/tmp/full.bin"));
        assert!(full_resolved.fingerprints.contains_key("Ws.Leaf"));

        // Trimmed run plan drops `Dep.Native` (already in build_base) but carries `Ws.Leaf`'s precomputed key
        // and preserves `Dep.Native` in `precompiled_deps` when precompiled.
        let mut dep_pre = full.modules[0].clone();
        dep_pre.precompile = true;
        let mut full_pre = full.clone();
        full_pre.modules[0] = dep_pre;
        let mut trimmed = full_pre.clone();
        trimmed.modules = vec![leaf_mod];
        let kept_keys: std::collections::HashMap<String, super::NativeKey> = full_resolved
            .fingerprints
            .iter()
            .filter(|(k, _)| k.as_str() == "Ws.Leaf")
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let precompiled_deps = vec!["Dep.Native".to_owned()];
        let bytes = trimmed.to_run_bin(Some(&kept_keys), &precompiled_deps);
        let (decoded, meta) = Plan::from_run_bin(&bytes).expect("decode run plan binary");
        assert_eq!(decoded.modules.len(), 1);
        assert_eq!(decoded.precompiled_modules(&meta.precompiled_deps), vec!["Dep.Native".to_owned()]);
        assert_eq!(full_pre.precompiled_modules(&[]), vec!["Dep.Native".to_owned()]);
        let resolved = decoded.resolve_natives_for_run_with(std::path::Path::new("/tmp/trimmed.bin"), meta.native_keys);
        assert_eq!(resolved.fingerprints.get("Ws.Leaf"), full_resolved.fingerprints.get("Ws.Leaf"));

        // `settings_for` includes only requested buildable modules, independent of `precompiled_modules`.
        let keep: rustc_hash::FxHashSet<&str> = ["Ws.Leaf"].into_iter().collect();
        let filtered = full_pre.settings_for(&keep);
        assert_eq!(filtered.len(), 1);
        assert!(filtered.contains_key("Ws.Leaf"));
        assert!(!filtered.contains_key("Dep.Native"));
    }

    #[test]
    fn find_ws_lib_by_src_fast_prefix_matches_fallback() {
        use super::{GlobMeta, LibMeta, ParsedLib, find_ws_lib_by_src};
        use serde_json::value::RawValue;
        use std::path::{Path, PathBuf};

        let make_lib = |name: &str, src_dir: &str, root: &str| LibMeta {
            pkg_id: None,
            pkg_base_name: name.into(),
            pkg_key_name: name.into(),
            pkg_pretty_name: name.into(),
            pkg_dir: "/ws".into(),
            name: name.into(),
            src_dir: PathBuf::from(src_dir),
            roots: vec![root.into()],
            globs: vec![GlobMeta { kind: "andSubmodules".into(), name: root.into() }],
            settings: RawValue::from_string("[]".into()).unwrap(),
            lean_args: Vec::new(),
            weak_lean_args: Vec::new(),
            server_options: None,
            precompile: false,
            precompile_imports: false,
            precompile_library: false,
            is_plugin: true,
            allow_non_modules: true,
            requires_module_system: false,
            has_natives: false,
            plugins: Vec::new(),
            elab_only_default: false,
            load_order: None,
            native: None,
        };
        let cwd = Path::new("/ws");
        let libs = vec![
            make_lib("pkg", "/ws/pkg", "Pkg"),
            make_lib("pkg2", "pkg2/./src", "Pkg2"),
            make_lib("rootlib", "/", "RootMod"),
        ];
        let fast: Vec<ParsedLib<'_>> = libs.iter().map(|l| ParsedLib::new_in(l, cwd)).collect();
        let slow: Vec<ParsedLib<'_>> = libs.iter().map(ParsedLib::new).collect();
        for p in [
            "/ws/pkg/Pkg.lean",
            "/ws/pkg/Pkg/Sub/Mod.lean",
            "/ws/pkg2/src/Pkg2/A.lean",
            "/ws/pkg2/Pkg.lean",
            "/ws/pkg/.lean",
            "/ws/pkg/Pkg/../Pkg/A.lean",
            "/ws/pkg//Pkg/A.lean",
            "/ws/pkg/./Pkg/A.lean",
            "/RootMod/Top.lean",
            "/ws/pkg/Other.lean",
            "/ws/pkg/Pkg.txt",
        ] {
            let path = Path::new(p);
            assert_eq!(find_ws_lib_by_src(path, &fast, cwd), find_ws_lib_by_src(path, &slow, cwd), "path={p}");
        }
    }

    #[test]
    fn workspace_libs_and_exe_roots_match_lake_lookup_and_roundtrip_plan_bin() {
        use super::{GlobMeta, Plan, WorkspaceExe, WorkspaceLayout, WorkspaceLib, WorkspaceModuleMatch, WorkspacePkg};
        use std::path::PathBuf;

        let plan = Plan {
            package_of: Default::default(),
            load_tables: None,
            root: Some("app".into()),
            targets: Vec::new(),
            modules: Vec::new(),
            env: Vec::new(),
            natives: Vec::new(),
            leap_only: false,
            olean_only: false,
            custom_targets: Vec::new(),
            elab_only_targets: Vec::new(),
            needs: Vec::new(),
            native_files: None,
            root_lean_options: None,
            root_lean_args: Vec::new(),
            more_global_server_args: Vec::new(),
            root_server_options: None,
            git_checkouts: Vec::new(),
            lean_version: lean_rt::patches::base().version.to_owned(),
            workspace: WorkspaceLayout {
                packages: vec![
                    WorkspacePkg {
                        key_name: "app".into(),
                        dir: PathBuf::from("/ws"),
                        lean_lib_dir: "/ws/.lake/build/lib/lean".into(),
                        ir_dir: "/ws/.lake/build/ir".into(),
                    },
                    WorkspacePkg {
                        key_name: "dep".into(),
                        dir: PathBuf::from("/ws/.lake/packages/dep"),
                        lean_lib_dir: "/ws/.lake/packages/dep/.lake/build/lib/lean".into(),
                        ir_dir: "/ws/.lake/packages/dep/.lake/build/ir".into(),
                    },
                ],
                libraries: vec![
                    WorkspaceLib {
                        pkg_key_name: "app".into(),
                        name: "App".into(),
                        src_dir: PathBuf::from("/ws"),
                        roots: vec!["App".into()],
                        globs: vec![GlobMeta { kind: "one".into(), name: "App".into() }],
                        precompile_modules: false,
                        should_precompile: false,
                        should_precompile_imports: false,
                        is_plugin: true,
                        plugins: Vec::new(),
                    },
                    WorkspaceLib {
                        pkg_key_name: "app".into(),
                        name: "Sub".into(),
                        src_dir: PathBuf::from("/ws"),
                        roots: vec!["Sub.A".into()],
                        globs: vec![GlobMeta { kind: "one".into(), name: "Sub.A".into() }],
                        precompile_modules: false,
                        should_precompile: false,
                        should_precompile_imports: true,
                        is_plugin: false,
                        plugins: Vec::new(),
                    },
                    WorkspaceLib {
                        pkg_key_name: "dep".into(),
                        name: "Dep".into(),
                        src_dir: PathBuf::from("/ws/.lake/packages/dep"),
                        roots: vec!["Dep".into()],
                        globs: vec![GlobMeta { kind: "andSubmodules".into(), name: "Dep".into() }],
                        precompile_modules: false,
                        should_precompile: false,
                        should_precompile_imports: false,
                        is_plugin: true,
                        plugins: Vec::new(),
                    },
                ],
                exe_roots: vec![WorkspaceExe {
                    pkg_key_name: "app".into(),
                    name: "Tool".into(),
                    root: "Tool".into(),
                    src_file: PathBuf::from("/ws/Tool.lean"),
                    precompile_modules: false,
                    should_precompile_imports: false,
                    plugins: Vec::new(),
                }],
                root_plugins: Vec::new(),
            },
            source_hash: None,
        };

        let decoded = Plan::from_bin(&plan.to_bin()).expect("Plan::from_bin must round-trip workspace layout");
        assert_eq!(decoded.workspace, plan.workspace);
        assert_eq!(decoded.workspace.find_buildable_libs("App.Missing").len(), 1);
        assert_eq!(decoded.workspace.find_buildable_libs("Sub.Missing").len(), 0);
        assert_eq!(decoded.workspace.find_buildable_libs("Tool.Missing").len(), 0);
        assert_eq!(decoded.workspace.module_lean_lib_dir("Tool"), Some("/ws/.lake/build/lib/lean"));
        assert_eq!(decoded.workspace.module_lean_lib_dir("Sub.A"), Some("/ws/.lake/build/lib/lean"));
        assert_eq!(decoded.workspace.module_lean_lib_dir("Dep.Foo"), Some("/ws/.lake/packages/dep/.lake/build/lib/lean"));
        assert_eq!(
            decoded.workspace.find_module_by_src(std::path::Path::new("/ws/App/Check.lean"), std::path::Path::new("/ws")),
            Some(WorkspaceModuleMatch {
                module: "App.Check".into(),
                rel_file: "App/Check.lean".into(),
                pkg_key_name: "app".into(),
                lib_name: "App".into(),
                precompile_modules: false,
                should_precompile_imports: false,
                library: Some(0),
                explicit_plugins: Vec::new(),
            })
        );
        assert_eq!(
            decoded.workspace.find_module_by_src(std::path::Path::new("/ws/Tool.lean"), std::path::Path::new("/ws")),
            Some(WorkspaceModuleMatch {
                module: "Tool".into(),
                rel_file: "Tool.lean".into(),
                pkg_key_name: "app".into(),
                lib_name: "Tool".into(),
                precompile_modules: false,
                should_precompile_imports: false,
                library: None,
                explicit_plugins: Vec::new(),
            })
        );
    }

    #[test]
    fn precompiled_import_plugins_matches_lake_rules() {
        use super::{PrecompileLibInfo, PrecompileResolver};

        // 0: LibA (precompileModules=true, isPlugin=true, root=LibA)
        // 1: LibB (precompileModules=false, isPlugin=true, root=LibB)
        // 2: LibC (precompileImports=true, isPlugin=true, root=LibC)
        // 3: LibMulti (precompileModules=true, isPlugin=false, roots=[LibMulti.R1, LibMulti.R2])
        // 4: LibLibOnly (precompileLibrary=true, precompileModules=false, isPlugin=true, root=LibLibOnly)
        // 5: LibMid (precompileModules=false, isPlugin=true, root=LibMid)
        // 6: LibP (precompileModules=false, isPlugin=true, root=LibP; imported only by LibMulti.R2)
        let libs = vec![
            PrecompileLibInfo { pkg_key_name: "p", name: "LibA", should_precompile: true, is_plugin: true, root: Some("LibA") },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibB", should_precompile: false, is_plugin: true, root: Some("LibB") },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibC", should_precompile: false, is_plugin: true, root: Some("LibC") },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibMulti", should_precompile: true, is_plugin: false, root: None },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibLibOnly", should_precompile: true, is_plugin: true, root: Some("LibLibOnly") },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibMid", should_precompile: false, is_plugin: true, root: Some("LibMid") },
            PrecompileLibInfo { pkg_key_name: "p", name: "LibP", should_precompile: false, is_plugin: true, root: Some("LibP") },
        ];
        let mut find_lib = |m: &str| -> Option<usize> {
            if m.starts_with("LibA") { Some(0) }
            else if m.starts_with("LibB") { Some(1) }
            else if m.starts_with("LibC") { Some(2) }
            else if m.starts_with("LibMulti") { Some(3) }
            else if m.starts_with("LibLibOnly") { Some(4) }
            else if m.starts_with("LibMid") { Some(5) }
            else if m.starts_with("LibP") { Some(6) }
            else { None }
        };
        let mut imports_of = |m: &str| -> Vec<String> {
            match m {
                "LibA.Use" => vec!["LibA.Attr".into()],
                "LibA" => vec!["LibA.Use".into()],
                "LibB" => vec!["LibB.Attr".into(), "LibA.Attr".into()],
                "LibMulti.R2" => vec!["LibMulti.R1".into(), "LibP".into()],
                "LibLibOnly" => vec!["LibLibOnly.Attr".into()],
                "LibMid" => vec!["LibA.Attr".into()],
                _ => Vec::new(),
            }
        };
        let mut lib_modules = |li: usize| -> Vec<String> {
            match li {
                0 => vec!["LibA".into()],
                1 => vec!["LibB".into()],
                2 => vec!["LibC".into()],
                3 => vec!["LibMulti.R1".into(), "LibMulti.R2".into()],
                4 => vec!["LibLibOnly".into()],
                5 => vec!["LibMid".into()],
                6 => vec!["LibP".into()],
                _ => Vec::new(),
            }
        };
        let mut has_root = |_: usize, _: &str| true;
        let mut resolver = PrecompileResolver::new(&libs);

        // Same-library precompileModules=true: module dynlib plugin.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibA")), true, true, &["LibA.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibA.Attr"]
        );
        // Same-library precompileModules=false: none.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibB")), false, false, &["LibB.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            Vec::<String>::new()
        );
        // Cross-library importing precompiled single-root lib: loads LibA root.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibB")), false, false, &["LibA.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibA"]
        );
        // Cross-library with precompileImports=true loads LibA before LibB (mkLoadOrder).
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibC")), false, true, &["LibB.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibA", "LibB"]
        );
        // Multi-root (isPlugin=false): same-lib gets module dynlib; cross-lib importing R1 gets LibP
        // because `LibMulti:shared` collects all local modules (R1 + R2) and R2 imports LibP.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibMulti")), true, true, &["LibMulti.R1"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibMulti.R1"]
        );
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibB")), false, false, &["LibMulti.R1"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibP"]
        );
        // precompileLibrary=true (precompileModules=false): same-lib gets none, cross-lib gets root.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibLibOnly")), false, false, &["LibLibOnly.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            Vec::<String>::new()
        );
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibB")), false, false, &["LibLibOnly.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibLibOnly"]
        );
        // Transitive import through non-precompiled LibMid still loads precompiled LibA.
        assert_eq!(
            resolver.plugins_for(Some(("p", "LibB")), false, false, &["LibMid"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibA"]
        );
        // External file (self_lib=None) loads precompiled cross-library root.
        assert_eq!(
            resolver.plugins_for(None, false, false, &["LibA.Attr"], &mut find_lib, &mut imports_of, &mut lib_modules, &mut has_root),
            vec!["LibA"]
        );
        // Ordinary workspace (no precompiled libs, no precompileImports): early exit does zero callbacks.
        let plain_libs = vec![
            PrecompileLibInfo { pkg_key_name: "p", name: "Plain", should_precompile: false, is_plugin: true, root: Some("Plain") },
        ];
        let mut plain_resolver = PrecompileResolver::new(&plain_libs);
        let calls = std::cell::Cell::new(0usize);
        let res = plain_resolver.plugins_for(
            None,
            false,
            false,
            &["Plain.A"],
            &mut |_| { calls.set(calls.get() + 1); Some(0) },
            &mut |_| { calls.set(calls.get() + 1); Vec::new() },
            &mut |_| { calls.set(calls.get() + 1); Vec::new() },
            &mut |_, _| { calls.set(calls.get() + 1); true },
        );
        assert!(res.is_empty());
        assert_eq!(calls.get(), 0, "ordinary projects must exit before any walk");
    }

    #[test]
    fn precompile_resolver_memoizes_large_dag_linearly() {
        use super::{PrecompileLibInfo, PrecompileResolver};

        // 2,000-module chain in a non-precompiled library plus 1 precompiled library at the root:
        // memoization visits each module's `imports_of` at most once across all 2,000 queries.
        const N: usize = 2_000;
        let libs = vec![
            PrecompileLibInfo { pkg_key_name: "p", name: "Pre", should_precompile: true, is_plugin: true, root: Some("Pre") },
            PrecompileLibInfo { pkg_key_name: "p", name: "Big", should_precompile: false, is_plugin: true, root: Some("Big") },
        ];
        let mut resolver = PrecompileResolver::new(&libs);
        let mut import_calls = 0usize;
        let mut find_lib = |m: &str| -> Option<usize> {
            if m.starts_with("Pre") { Some(0) } else if m.starts_with("Big") { Some(1) } else { None }
        };
        let mut imports_of = |m: &str| -> Vec<String> {
            import_calls += 1;
            if let Some(s) = m.strip_prefix("Big.M") {
                let k: usize = s.parse().unwrap();
                if k == 0 { vec!["Pre".into()] } else { vec![format!("Big.M{}", k - 1)] }
            } else {
                Vec::new()
            }
        };
        let mut lib_modules = |li: usize| -> Vec<String> {
            if li == 0 { vec!["Pre".into()] } else { vec!["Big".into()] }
        };
        let mut has_root = |_: usize, _: &str| true;
        for k in 0..N {
            let direct = if k == 0 { "Pre".to_owned() } else { format!("Big.M{}", k - 1) };
            let out = resolver.plugins_for(
                Some(("p", "Big")),
                false,
                false,
                &[direct.as_str()],
                &mut find_lib,
                &mut imports_of,
                &mut lib_modules,
                &mut has_root,
            );
            assert_eq!(out, vec!["Pre"]);
        }
        assert!(import_calls <= N + 2, "expected O(N) import lookups, got {import_calls}");
    }
}
