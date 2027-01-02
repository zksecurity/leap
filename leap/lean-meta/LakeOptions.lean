import Init
import Std
import Lean
import Lake.Load.Workspace
-- `Lake`, which a `lakefile.lean` imports: the program's images are the ones the lakefile's environment finds its
-- imports' entries in, and Lake's DSL elaborators are builtin (`builtin_command_elab`), linked and initialized here.
import Lake
import Lake.Build.Module
import Lake.Build.Common

open Lean Lake

namespace Leap.LakeOptions

/-- The configuration Lake loads the workspace in the current directory with, with the toolchain installed at
`installPath`. -/
unsafe def loadConfigHere (installPath : String) : IO LoadConfig := do
  let sysroot := System.FilePath.mk installPath
  initSearchPath (System.FilePath.mk ((← IO.getEnv "LEAN_SYSROOT").getD installPath))
  enableInitializersExecution
  let elan? ← findElanInstall?
  let install ← LeanInstall.get sysroot (collocated := true)
  let lean? ← if (← IO.getEnv "LAKE_OVERRIDE_LEAN").bind envToBool? |>.getD false then
    findLeanInstall?
  else
    pure (some install)
  let some lean := lean? | throw <| IO.userError "Lean installation not found"
  let lakeEnv ← (Lake.Env.compute (.ofLean install) lean elan?).toIO IO.userError
  if !lakeEnv.githashOverride.startsWith "leap-" then
    throw <| IO.userError s!"LakeOptions requires a Leap LEAN_GITHASH override (got '{lakeEnv.githashOverride}')"
  return { lakeEnv, wsDir := ← IO.currentDir }

/-- `x` with the workspace directory `wsDir` locked: Lake writes the manifest while it loads or updates the workspace,
which concurrent resolvers must not read half written. -/
def withWorkspaceLock (wsDir : System.FilePath) (x : IO α) : IO α := do
  let dir ← IO.FS.Handle.mk wsDir .read
  dir.lock
  try x finally dir.unlock

/-- A configuration olean omits the diagnostics of its elaboration. Keep configurations that
produced messages local to this workspace, including on later loads when Lake reuses them silently. -/
private def markConfigDiagnostics (config : LoadConfig) : IO Unit := do
  let dir := config.wsDir / defaultLakeDir / "leap" / "config"
  if ← dir.isDir then
    IO.FS.writeFile (dir / "has-messages") ""

/-- Stream the command's output as Lake does. Both loading and updating can elaborate lakefiles. -/
private def runConfigLogged (config : LoadConfig) (act : LoggerIO α) : IO α := do
  let logger ← ({} : LogConfig).getLogger (m := BaseIO)
  let reported ← IO.mkRef false
  let result ← act.run?' fun e => do
    if e.level ≥ .info then reported.set true
    @MonadLog.logEntry _ logger e
  if ← reported.get then markConfigDiagnostics config
  let some a := result | IO.Process.exit 1
  return a

private def runConfigCLI (config : LoadConfig) (act : LoggerIO α) : IO α :=
  withWorkspaceLock config.wsDir (runConfigLogged config act)

/-- The declaration `name` that Lake's module `mod` keeps to itself. -/
elab "lakeInternal% " mod:ident name:ident : term =>
  return .const (mkPrivateNameCore mod.getId name.getId) []

/-- Whether `runPostUpdateHooks` has something to run for `pkg`. -/
def hasPostUpdateHooks (pkg : Package) : BaseIO Bool := do
  if pkg.postUpdateHooks.isEmpty then return false
  return pkg.isRoot || pkg.baseName != `mathlib || (← IO.getEnv "MATHLIB_NO_CACHE_ON_UPDATE").isSome

/-- Lake's `Package.runPostUpdateHooks`, but for the hook of a dependency on Mathlib: it downloads the builds of stock's
Lean, and leap has a cache of its own. It runs when the user has set its switch, `MATHLIB_NO_CACHE_ON_UPDATE`. -/
def runPostUpdateHooks (pkg : Package) : LakeT LoggerIO PUnit := do
  if ← hasPostUpdateHooks pkg then (lakeInternal% Lake.Load.Resolve Lake.Package.runPostUpdateHooks) pkg

/-- Lake's update of the dependencies of the workspace of `config`, all or `toUpdate`: they are materialized, and the manifest is written,
unless `leaves` holds of the updated workspace. The packages' post-update hooks are left to run (`runPostUpdateHooks`). -/
def updateDependencies (config : LoadConfig) (toUpdate : NameSet) (leaves : Workspace → BaseIO Bool) : LoggerIO (Option Workspace) := do
  let (ws, entries) ← (lakeInternal% Lake.Load.Resolve Lake.Workspace.updateAndMaterializeCore)
    (← Lake.loadWorkspaceRoot config) toUpdate config.leanOpts config.updateToolchain
  if ← leaves ws then return none
  (lakeInternal% Lake.Load.Resolve Lake.Workspace.writeManifest) ws entries
  return ws

/-- The workspace in the current directory as Lake loads it, with the toolchain installed at `installPath`. -/
unsafe def loadWorkspaceHere (installPath : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  let (ws?, log) ← withWorkspaceLock config.wsDir do
    let (ws?, log) ← (Lake.loadWorkspace config).run?
    if log.maxLv ≥ .info then markConfigDiagnostics config
    return (ws?, log)
  let some ws := ws? | throw <| IO.userError s!"could not load Lake workspace {config.wsDir}: {log}"
  return ws

/-- Load a single leaf package (zero Lake dependencies) as a standalone 1-package workspace without
elaborating unrelated packages in the enclosing workspace. Its `.lake/config/0` cache stays isolated
under `wsDir/.lake/config` (redirected by `LEAP_LAKE_CONFIG_TO`). -/
unsafe def loadStandaloneWorkspace (installPath pkgDir relCfg optsJson : String) : IO Workspace := do
  let baseCfg ← loadConfigHere installPath
  let pairs : Array (String × String) ← match Json.parse optsJson >>= fromJson? with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"pkg-natives: invalid opts JSON: {e}"
  let lakeOpts : NameMap String := pairs.foldl (init := {}) fun m (k, v) => m.insert (stringToLegalOrSimpleName k) v
  let pkgPath := System.FilePath.mk pkgDir
  let relPath := System.FilePath.mk relCfg
  let cfg : LoadConfig := {
    baseCfg with
    pkgIdx := 0
    pkgName := .anonymous
    pkgDir := pkgPath
    relConfigFile := relPath
    configFile := pkgPath / relPath
    lakeOpts
    reconfigure := false
  }
  let (ws?, log) ← withWorkspaceLock cfg.wsDir do
    let (ws?, log) ← (Lake.loadWorkspaceRoot cfg).run?
    if log.maxLv ≥ .info then
      let dir := cfg.wsDir / defaultLakeDir / "config"
      if ← dir.isDir then
        IO.FS.writeFile (dir / "has-messages") ""
    return (ws?, log)
  let some ws := ws? | throw <| IO.userError s!"could not load standalone Lake package {pkgDir}: {log}"
  -- Match the enclosing non-bootstrap workspace root's `computeLakeCache` (`wsDir/.lake/cache` when `lakeCache?` is none).
  let lakeCache : Cache := ws.lakeEnv.lakeCache?.getD ⟨cfg.wsDir / defaultLakeDir / "cache"⟩
  return { ws with lakeCache }

/-- Load the workspace for a user-facing command, printing Lake's configuration diagnostics.
Internal queries such as `options` return only their machine-readable output. -/
unsafe def loadWorkspaceForCLI (installPath : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  runConfigCLI config (Lake.loadWorkspace config)

/-- Fetch a missing dependency under the caller's workspace lock. Lake's manifest
decoder, package URL mapping and Git operations are the ones used by loadWorkspace. -/
unsafe def fetchSource (installPath name : String) : IO Unit := do
  let config ← loadConfigHere installPath
  let manifest ← Manifest.load (config.wsDir / defaultManifestFile)
  let some dir := manifest.packagesDir? | return
  let some entry := manifest.packages.findRev? (·.name == .mkSimple name) | return
  let .git .. := entry.src | return
  if (← (config.wsDir / dir / entry.dirName).pathExists) then return
  let logger ← ({} : LogConfig).getLogger (m := BaseIO)
  let some _ ← (entry.materialize config.lakeEnv config.wsDir dir).run?' (@MonadLog.logEntry _ logger)
    | IO.Process.exit 1

/-- `ws` with its executables built by leap (`lake build PACKAGE/EXECUTABLE` in the workspace, `lake` that of the
workspace's Lean). Lake's own build of one compiles its modules with options of `lean` that leap's does not have. -/
def withLeapExecutables (ws : Workspace) : Workspace :=
  let build : LeanExeFacetConfig LeanExe.exeFacet := mkFacetJobConfig fun exe =>
    withRegisterJob s!"{exe.name}:exe" <| Job.async do
      let target := s!"{exe.pkg.baseName.toString (escape := false)}/{exe.name.toString (escape := false)}"
      let child ← IO.Process.spawn {
        cmd := ws.lakeEnv.lake.lake.toString, args := #["build", target], cwd := ws.root.dir
        -- What leap sets for this program, and not for the commands it starts.
        env := #[("LEAN_GITHASH", none), ("LEAP_BUILD_LANES", none)] }
      let code ← child.wait
      unless code == 0 do error s!"building {target} failed with exit code {code}"
      return exe.file
  ws.addFacetConfig build.toFacetConfig

/-- The installation of Lean in `sysroot` that Lake's builds use. With a C compiler of the system's, a link with Lean's
own flags names libraries the system need not have (`-lcadical`, `-luv`): the linker script before them has the directory of
leap's placeholders searched after all others (`link_placeholders`). -/
def nativesInstall (sysroot : System.FilePath) : BaseIO LeanInstall := do
  let install ← LeanInstall.get sysroot (collocated := true)
  let search := sysroot / "lib" / "placeholders" / "search.ld"
  if !install.customCc || !(← search.pathExists) then return install
  return { install with
    linkSharedFlags := #[search.toString] ++ install.linkSharedFlags
    ccLinkSharedFlags := #[search.toString] ++ install.ccLinkSharedFlags }

/-- The configuration under which the packages' post-update hooks run: they build with `nativesSysroot`, and without Lake's cache. -/
unsafe def loadConfigForHooks (installPath nativesSysroot : String) : IO LoadConfig := do
  let config ← loadConfigHere installPath
  let install ← nativesInstall (System.FilePath.mk nativesSysroot)
  return { config with lakeEnv := { config.lakeEnv with lean := install, lake := .ofLean install, noCache := true } }

/-- Run the post-update hooks of the packages of `ws`, which is unlocked: they can start `lake` in it. -/
def runAllPostUpdateHooks (config : LoadConfig) (ws : Workspace) : IO Unit :=
  runConfigLogged config do (withLeapExecutables ws).runLakeT do ws.packages.forM runPostUpdateHooks

/-- `lake update PACKAGE…` in the current directory, with the toolchain installed at `installPath` and Lake build
hooks using `nativesSysroot`: Lake's `updateManifest`, which resolves the root's dependencies (all, or `packages`
and what they require), materializes them, writes the manifest and runs the packages' post-update hooks, its log
printed as Lake prints it. Exits 1 when it fails. -/
unsafe def update (installPath nativesSysroot : String) (packages : List String) : IO Unit := do
  let config ← loadConfigForHooks installPath nativesSysroot
  let toUpdate := packages.foldl (·.insert <| stringToLegalOrSimpleName ·) {}
  let some ws ← runConfigCLI config (updateDependencies config toUpdate fun _ => pure false) | return
  runAllPostUpdateHooks config ws

/-- The update that `updateForPlan` left, with its hooks. What Lake says of the update has been printed, and is again only when it fails. -/
unsafe def finishUpdate (installPath nativesSysroot : String) : IO Unit := do
  let config ← loadConfigForHooks installPath nativesSysroot
  let (ws?, log) ← withWorkspaceLock config.wsDir (updateDependencies config {} fun _ => pure false).run?
  let some (some ws) := ws? | throw <| IO.userError s!"could not update the workspace {config.wsDir}: {log}"
  runAllPostUpdateHooks config ws

/-- Update the dependencies of the workspace in the current directory, which has no manifest, for the plan that this process makes of it next.
None when more than the updated workspace decides on that plan, and nothing has a manifest then: with post-update hooks, which can change
anything and start `lake`, and with overrides of packages, which Lake reads only with a manifest. The line that ends the output of the update
tells it from what is printed afterwards. -/
unsafe def updateForPlan (installPath : String) : IO (Option Workspace) := do
  let config ← loadConfigHere installPath
  let ws? ← runConfigCLI config <| updateDependencies config {} fun ws => do
    if !config.packageOverrides.isEmpty || (← ws.packageOverridesFile.pathExists) then return true
    ws.packages.anyM hasPostUpdateHooks
  (← IO.getStdout).flush
  IO.eprint "\x00updated\x00\n"
  return ws?

/-- Sorted JSON array of every Lean frontend option name registered in `getOptionDecls`. -/
def frontendOptionsJson (frontend : OptionDecls) : String :=
  let names := (frontend.toArray.map (·.1.toString)).qsort (· < ·)
  (toJson names).compress

/-- Write `frontendOptionsJson` atomically to `LEAP_FRONTEND_OPTIONS_OUT` when set by the driver. -/
def maybeWriteFrontendOptions (frontend : OptionDecls) : IO Unit := do
  if let some out ← IO.getEnv "LEAP_FRONTEND_OPTIONS_OUT" then
    if !out.isEmpty then
      let outPath := System.FilePath.mk out
      if let some parent := outPath.parent then
        IO.FS.createDirAll parent
      let pid ← IO.Process.getPID
      let nanos ← IO.monoNanosNow
      let tmp := System.FilePath.mk s!"{out}.tmp.{pid}.{nanos}"
      try
        IO.FS.writeFile tmp (frontendOptionsJson frontend)
        IO.FS.rename tmp outPath
      catch e =>
        try IO.FS.removeFile tmp catch _ => pure ()
        if !(← outPath.pathExists) then
          throw e

/-- Print all Lean frontend option names as a sorted JSON array (`bundle-programs`). -/
def frontendOptions : IO Unit := do
  IO.println (frontendOptionsJson (← getOptionDecls))

/-- Serialize a `LeanOptions` map, tagging each entry with whether the Lean frontend declares it. -/
def leanOptionsJ (frontend : OptionDecls) (opts : LeanOptions) : Json :=
  Json.arr <| opts.values.toArray.map fun (key, value) => Json.mkObj [
    ("name", key.toString), ("value", toJson value),
    ("frontend", frontend.contains (key.replacePrefix `weak .anonymous))]

/-- A module's effective options in the workspace Lake builds it in, each with whether the frontend declares it. -/
def settingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  leanOptionsJ frontend mod.leanOptions

/-- A module's effective language-server options (`leanOptions ++ moreServerOptions`). -/
def serverSettingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  leanOptionsJ frontend mod.serverOptions

/-- Each build target's effective options in the same workspace Lake uses to build it, and whether Lake precompiles
it: the modules listed in the file `targets`. -/
unsafe def options (ws : Workspace) (targets : String) : IO Unit := do
  let frontend ← getOptionDecls
  maybeWriteFrontendOptions frontend
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    let mut fields : List (String × Json) := [
      ("settings", settingsJ frontend mod),
      ("package", toJson mod.pkg.id?),
      -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
      ("precompile", toJson mod.shouldPrecompile)
    ]
    if !mod.leanArgs.isEmpty then
      fields := fields ++ [("leanArgs", toJson mod.leanArgs)]
    if !mod.weakLeanArgs.isEmpty then
      fields := fields ++ [("weakLeanArgs", toJson mod.weakLeanArgs)]
    rows := rows.push (name, Json.mkObj fields)
  IO.println (Json.mkObj rows.toList).compress

/-- Validate a module target and optional `:facet` against Lake's facet configs and Leap's module artifacts. -/
def resolveModuleFacet (ws : Workspace) (mod : Lake.Module) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findModuleFacetConfig? (Module.facetKind ++ facet) |
      throw <| IO.userError s!"unknown module facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{mod.pkg.baseName}/{mod.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `olean || facet == `leanArts || facet == `elabArts || facet == `irArts do
      throw <| IO.userError s!"unsupported module facet `{facet.toString false}` in leap (leap builds Lean module artifacts: olean, leanArts, elabArts, irArts)"
  -- `olean` and `elabArts` build the module's elaboration artifacts alone, without its IR (`irArts`).
  let elabOnly := facet == `olean || facet == `elabArts
  let row := (Json.mkObj [("target", mod.name.toString), ("modules", toJson #[mod.name]), ("exe", Json.null),
    ("elabOnly", toJson elabOnly)], #[mod])
  return (#[row], #[])

/-- Validate a library target and optional `:facet` against Lake's facet configs and Leap's library artifacts. -/
def resolveLibFacet (ws : Workspace) (lib : LeanLib) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findFacetConfig? (LeanLib.facetKind ++ facet) |
      throw <| IO.userError s!"unknown {LeanLib.facetKind} facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{lib.pkg.baseName}/{lib.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `default || facet == `leanArts || facet == `elabArts || facet == `irArts do
      throw <| IO.userError s!"unsupported {LeanLib.facetKind} facet `{facet.toString false}` in leap (leap builds Lean library artifacts: default, leanArts, elabArts, irArts)"
  let mods ← lib.getModuleArray
  -- `elabArts` builds the modules' elaboration artifacts alone, without their IR (`irArts`); so does `default` when
  -- the library's default facets are `elabArts` alone.
  let facets := if facet.isAnonymous || facet == `default then lib.defaultFacets else #[LeanLib.facetKind ++ facet]
  let elabOnly := facets.all (· == LeanLib.elabArtsFacet)
  let row := (Json.mkObj [("target", lib.name.toString), ("modules", toJson (mods.map (·.name))), ("exe", Json.null),
    ("elabOnly", toJson elabOnly)], mods)
  return (#[row], #[])

/-- First non-standard native facet of a library or executable root, if any. -/
def customNativeFacet? (facets : Array (ModuleFacet System.FilePath)) : Option String :=
  facets.findSome? fun facet =>
    if [Lake.Module.oFacet, Lake.Module.coFacet, Lake.Module.oExportFacet, Lake.Module.coExportFacet].contains facet.name then
      none
    else
      some facet.name.toString

/-- Native C-compilation specification of a library (shared by its modules and executable roots). -/
def libNativeSpecJ (lib : LeanLib) : Json :=
  Json.mkObj [
    ("weakLeancArgs", toJson lib.weakLeancArgs),
    ("leancArgs", toJson lib.leancArgs),
    ("backendLlvm", toJson (lib.backend == .llvm)),
    ("customNativeFacet", toJson (customNativeFacet? (lib.nativeFacets false))),
    ("hasLinkInputs", toJson (!lib.moreLinkObjs.isEmpty || !lib.moreLinkLibs.isEmpty)),
    ("pkgBootstrap", toJson lib.pkg.bootstrap)
  ]

/-- Whether `pkg` or any of its transitive dependency packages declares an `extern_lib`. -/
partial def pkgHasTransExternLibs (pkg : Package) : Bool :=
  go #[pkg] {}
where
  go (stack : Array Package) (seen : NameSet) : Bool :=
    match stack.back? with
    | none => false
    | some p =>
      let stack := stack.pop
      if seen.contains p.keyName then
        go stack seen
      else if !p.externLibs.isEmpty then
        true
      else
        go (stack ++ p.depPkgs) (seen.insert p.keyName)

/-- Native executable link specification matching `LakeOptions.executable` and `Module.recComputeModuleLinkInfo`. -/
def exeLinkSpecJ (exe : LeanExe) : Json :=
  Json.mkObj [
    ("supportInterpreter", toJson exe.supportInterpreter),
    ("sharedLean", toJson exe.sharedLean),
    ("exeOnlyLinkArgs", toJson exe.exeOnlyLinkArgs),
    ("weakLinkArgs", toJson exe.root.lib.weakLinkArgs),
    ("linkArgs", toJson exe.root.lib.linkArgs),
    ("hasExternLibs", toJson (pkgHasTransExternLibs exe.pkg)),
    ("rootNative", libNativeSpecJ exe.root.lib)
  ]

/-- Validate an executable target and optional `:facet` against Lake's facet configs. -/
def resolveExeFacet (ws : Workspace) (exe : LeanExe) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if !facet.isAnonymous then
    let some cfg := ws.findFacetConfig? (LeanExe.facetKind ++ facet) |
      throw <| IO.userError s!"unknown {LeanExe.facetKind} facet `{facet.toString false}`"
    unless cfg.buildable do
      throw <| IO.userError s!"'{exe.pkg.baseName}/{exe.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
    unless facet == `default || facet == `exe do
      throw <| IO.userError s!"unsupported {LeanExe.facetKind} facet `{facet.toString false}` in leap (supported: default, exe)"
  let row := (Json.mkObj [("target", exe.name.toString), ("modules", toJson #[exe.root.name]),
    ("exe", Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString),
      ("link", exeLinkSpecJ exe)])], #[exe.root])
  return (#[row], #[])

/-- Resolve one target name and optional `:facet` within package `pkg` (executable, library, custom target, or module). -/
def resolveTargetInPkg (ws : Workspace) (pkg : Package) (spec : String) (name facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if let some exe := pkg.findLeanExe? name then
    return (← resolveExeFacet ws exe facet)
  if let some lib := pkg.findLeanLib? name then
    return (← resolveLibFacet ws lib facet)
  if let some decl := pkg.findTargetDecl? name then
    if decl.kind.isAnonymous then
      if !facet.isAnonymous then
        throw <| IO.userError s!"invalid facet `{facet.toString false}`; target {decl.name.toString false} has no facets"
      let row := (Json.mkObj [("target", name.toString), ("modules", toJson (#[] : Array Name)), ("exe", Json.null)], #[])
      return (#[row], #[(pkg.baseName, decl.name)])
    if !facet.isAnonymous then
      let some cfg := ws.findFacetConfig? (decl.kind ++ facet) |
        throw <| IO.userError s!"unknown {decl.kind} facet `{facet.toString false}`"
      unless cfg.buildable do
        throw <| IO.userError s!"'{pkg.baseName}/{decl.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
      throw <| IO.userError s!"unsupported {decl.kind} facet `{facet.toString false}` in leap"
  if let some mod := pkg.findTargetModule? name then
    return (← resolveModuleFacet ws mod facet)
  throw <| IO.userError s!"unknown target `{spec}` in {pkg.dir}"

/-- Resolve a package's default targets. -/
def resolvePkgDefaults (ws : Workspace) (pkg : Package) : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let mut rows := #[]
  let mut custom := #[]
  for name in pkg.defaultTargets do
    let (r, c) ← resolveTargetInPkg ws pkg name.toString name .anonymous
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Resolve a package target with an optional `:facet`. -/
def resolvePkgTarget (ws : Workspace) (pkg : Package) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if facet.isAnonymous then
    return (← resolvePkgDefaults ws pkg)
  let some cfg := ws.findPackageFacetConfig? (Package.facetKind ++ facet) |
    throw <| IO.userError s!"unknown package facet `{facet.toString false}`"
  unless cfg.buildable do
    throw <| IO.userError s!"'{pkg.baseName}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
  throw <| IO.userError s!"unsupported package facet `{facet.toString false}` in leap"

/-- Resolve a package specifier (`""` means root package). -/
def resolvePkgSpec (ws : Workspace) (pkgSpec : String) : IO Package := do
  if pkgSpec.isEmpty then
    return ws.root
  let name := stringToLegalOrSimpleName pkgSpec
  if let some pkg := ws.findPackageByName? name then
    return pkg
  throw <| IO.userError s!"unknown package `{pkgSpec}` in {ws.dir}"

/-- Resolve a target name and optional `:facet` across the workspace (exe, lib, custom target, package, or module). -/
def resolveTargetInWs (ws : Workspace) (spec : String) (name facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if let some exe := ws.findLeanExe? name then
    return (← resolveExeFacet ws exe facet)
  if let some lib := ws.findLeanLib? name then
    return (← resolveLibFacet ws lib facet)
  if let some ⟨pkg, decl⟩ := ws.findTargetDecl? name then
    if decl.kind.isAnonymous then
      if !facet.isAnonymous then
        throw <| IO.userError s!"invalid facet `{facet.toString false}`; target {decl.name.toString false} has no facets"
      let row := (Json.mkObj [("target", name.toString), ("modules", toJson (#[] : Array Name)), ("exe", Json.null)], #[])
      return (#[row], #[(pkg.baseName, decl.name)])
    if !facet.isAnonymous then
      let some cfg := ws.findFacetConfig? (decl.kind ++ facet) |
        throw <| IO.userError s!"unknown {decl.kind} facet `{facet.toString false}`"
      unless cfg.buildable do
        throw <| IO.userError s!"'{pkg.baseName}/{decl.name}:{facet.toString false}' is not a build target (perhaps you meant 'lake query'?)"
      throw <| IO.userError s!"unsupported {decl.kind} facet `{facet.toString false}` in leap"
  if let some pkg := ws.findPackageByName? name then
    return (← resolvePkgTarget ws pkg facet)
  if let some mod := ws.findTargetModule? name then
    return (← resolveModuleFacet ws mod facet)
  throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- Try resolving `pathSpec` as an existing `.lean` source file belonging to a workspace module.
Tries the lexical path under `ws.dir` first so individual symlinked `.lean` files and symlinked
subdirectories resolve to their own library/module rather than being canonicalized away by `resolvePath?`. -/
def resolveFileModule? (ws : Workspace) (pathSpec : String) : IO (Option Lake.Module) := do
  if pathSpec.isEmpty then
    return none
  let rawPath := System.FilePath.mk pathSpec
  let lexPath := (if rawPath.isAbsolute then rawPath else ws.dir / rawPath).normalize
  if (← lexPath.pathExists) && !(← lexPath.isDir) then
    if let some mod := ws.findModuleBySrc? lexPath then
      return some mod
  -- Only fall back to canonical `resolvePath?` when the lexical path is outside `ws.dir` (e.g. via a symlinked
  -- workspace root), so a symlinked file inside `ws.dir` that belongs to no library is not hijacked to another module.
  if !lexPath.toString.startsWith (ws.dir.toString ++ "/") then
    if let some path ← resolvePath? pathSpec then
      if !(← path.isDir) then
        if let some mod := ws.findModuleBySrc? path then
          return some mod
  return none

/-- Whether `pathSpec` names an existing non-directory file (relative to `ws.dir` or absolute). -/
def isExistingFile (ws : Workspace) (pathSpec : String) : IO Bool := do
  if pathSpec.isEmpty then
    return false
  let rawPath := System.FilePath.mk pathSpec
  let lexPath := (if rawPath.isAbsolute then rawPath else ws.dir / rawPath).normalize
  if (← lexPath.pathExists) && !(← lexPath.isDir) then
    return true
  if !lexPath.toString.startsWith (ws.dir.toString ++ "/") then
    if let some path ← resolvePath? pathSpec then
      if !(← path.isDir) then
        return true
  return false

/-- Resolve the base target specifier `base` (after stripping any `:facet`) with `facet`. -/
def resolveTargetBaseSpec (ws : Workspace) (spec base : String) (facet : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if base.startsWith "+" then
    let modName := (base.drop 1).toString.toName
    if let some mod := ws.findTargetModule? modName then
      return (← resolveModuleFacet ws mod facet)
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  if base.startsWith "@" then
    let rest := (base.drop 1).toString
    match rest.splitOn "/" with
    | [pkgSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      return (← resolvePkgTarget ws pkg facet)
    | [pkgSpec, targetSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      if targetSpec.isEmpty then
        return (← resolvePkgTarget ws pkg facet)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return (← resolveModuleFacet ws mod facet)
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg ws pkg spec (stringToLegalOrSimpleName targetSpec) facet)
    | _ =>
      throw <| IO.userError s!"invalid target spec `{spec}`"
  if let some mod ← resolveFileModule? ws base then
    return (← resolveModuleFacet ws mod facet)
  -- `pkg/target` form when not a file path.
  match base.splitOn "/" with
  | [pkgSpec, targetSpec] =>
    if let some pkg := (if pkgSpec.isEmpty then some ws.root else ws.findPackageByName? (stringToLegalOrSimpleName pkgSpec)) then
      if targetSpec.isEmpty then
        return (← resolvePkgTarget ws pkg facet)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return (← resolveModuleFacet ws mod facet)
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg ws pkg spec (stringToLegalOrSimpleName targetSpec) facet)
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  | [single] =>
    if single.isEmpty then
      return (← resolvePkgTarget ws ws.root facet)
    return (← resolveTargetInWs ws spec (stringToLegalOrSimpleName single) facet)
  | _ =>
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- Resolve one CLI target spec following `Lake/CLI/Build.lean` (`+Mod`, `.lean` file paths including paths containing
`:`, `@pkg[/target]`, `pkg/target`, executables, libraries, custom targets, packages, or modules, each with optional
`:facet`). -/
def resolveSpec (ws : Workspace) (spec : String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  -- Check whole-spec file paths first so filenames/directories containing `:` resolve without splitting on `:`.
  if !spec.startsWith "+" && !spec.startsWith "@" then
    if let some mod ← resolveFileModule? ws spec then
      return (← resolveModuleFacet ws mod .anonymous)
    if spec.contains ':' && (← isExistingFile ws spec) then
      throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  match spec.splitOn ":" with
  | [base] =>
    return (← resolveTargetBaseSpec ws spec base .anonymous)
  | [base, facetStr] =>
    return (← resolveTargetBaseSpec ws spec base facetStr.toName)
  | parts =>
    -- Support `<path-with-colon>:<facet>` when the prefix before the last `:` names a workspace module file.
    let pathPrefix := String.intercalate ":" parts.dropLast
    let facetStr := parts.getLast!
    if !pathPrefix.startsWith "+" && !pathPrefix.startsWith "@" then
      if let some mod ← resolveFileModule? ws pathPrefix then
        return (← resolveModuleFacet ws mod facetStr.toName)
    throw <| IO.userError s!"invalid target specifier '{spec}' (too many ':')"

/-- The Lake targets `specs` (the root package's default targets when there are none), as `lake build` resolves a
target spec: an executable (its root module, and its file), a library (its modules: roots and globs), a custom Lake
`target`, a `.lean` source file path, or a module. -/
def resolveTargets (ws : Workspace) (specs : List String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if specs.isEmpty then
    return (← resolvePkgDefaults ws ws.root)
  let mut rows := #[]
  let mut custom := #[]
  for spec in specs do
    let (r, c) ← resolveSpec ws spec
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Whether library `lib` takes something that Lake hashes into the trace of each of its modules (`fetchModuleInputs`). -/
def hasModuleInputs (lib : LeanLib) : Bool :=
  !lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty || !lib.pkg.extraDepTargets.isEmpty ||
    !lib.dynlibs.isEmpty

/-- Whether building library `lib` takes more than its modules: targets it needs first (`needs`, `extraDepTargets`,
its package's), the libraries Lean loads for its modules (`dynlibs`) or what its modules' native code links (`moreLinkObjs`,
`moreLinkLibs`, its package's `extern_lib`s). -/
def hasNatives (lib : LeanLib) : Bool :=
  hasModuleInputs lib || !lib.moreLinkObjs.isEmpty || !lib.moreLinkLibs.isEmpty || !lib.pkg.externLibs.isEmpty

/-- The library (its `shared` facet) or module (its `dynlib` facet) of the workspace of whose Lean code the target `key` of a
library of `pkg` is the shared library. -/
def leanDynlib? (ws : Workspace) (pkg : Package) (key : PartialBuildKey) : Option (LeanLib ⊕ Lake.Module) :=
  let owner? (name : Name) := if name.isAnonymous then some pkg else
    ws.packages.find? fun p => p.keyName == name || p.baseName == name
  match (key : BuildKey) with
  | .facet (.packageTarget owner lib) `shared => do .inl <$> (← owner? owner).leanLibs.find? (·.name == lib)
  | .facet (.packageModule owner mod) `dynlib => do .inr <$> (← owner? owner).findTargetModule? mod
  | .facet (.module mod) `dynlib => .inr <$> ws.findModule? mod
  | _ => none

/-- The executable or library of the workspace whose Lean code the target `key` of a library or executable of `pkg` builds. -/
def leanTarget? (ws : Workspace) (pkg : Package) (key : PartialBuildKey) : Option (LeanExe ⊕ LeanLib) :=
  let find (owner name : Name) := do
    let p ← if owner.isAnonymous then some pkg else ws.packages.find? fun p => p.keyName == owner || p.baseName == owner
    (.inl <$> p.findLeanExe? name) <|> (.inr <$> p.findLeanLib? name)
  match (key : BuildKey) with
  | .packageTarget owner name => find owner name
  | .facet (.packageTarget owner name) facet =>
    if #[`default, `leanArts, `elabArts, `irArts, `exe].contains facet then find owner name else none
  | _ => none

/-- What library `lib` needs first (`needs`, `extraDepTargets`, its package's), as `LeanLib.extraDep` fetches it. That of an
executable is its root's (`LeanExe.toLeanLib`). -/
def neededTargets (lib : LeanLib) : Array PartialBuildKey :=
  let named (name : Name) : PartialBuildKey := .mk (.packageTarget .anonymous name)
  lib.pkg.extraDepTargets.map named ++ lib.extraDepTargets.map named ++ lib.config.needs

/-- The libraries and executables of the workspace among what library `lib` needs first, each as a target that `leap build` takes, an
executable with its root module. leap builds them before the modules of `lib`. None when it needs none. -/
def needsJ? (ws : Workspace) (lib : LeanLib) : Option Json := do
  let targets := (neededTargets lib).filterMap fun key => do
    let facet := match (key : BuildKey) with
      | .facet _ facet => if facet == `default then "" else s!":{facet.toString false}"
      | _ => ""
    match ← leanTarget? ws lib.pkg key with
    | .inl exe => return toJson (s!"@{exe.pkg.baseName.toString false}/{exe.name.toString false}{facet}", some exe.root.name.toString)
    | .inr lib => return toJson (s!"@{lib.pkg.baseName.toString false}/{lib.name.toString false}{facet}", (none : Option String))
  if targets.isEmpty then none
  return Json.mkObj [("package", toJson lib.pkg.baseName), ("library", toJson lib.name), ("targets", Json.arr targets)]

/-- Whether the shared library of `lib` has its module `name`: one of its globs' modules, or one that those import
(`LeanLib.recCollectLocalModules`). -/
def isLinked (ws : Workspace) (lib : LeanLib) (name : Name) : IO Bool := do
  let mut todo ← lib.getModuleArray
  let mut seen : NameSet := {}
  while let some mod := todo.back? do
    todo := todo.pop
    if seen.contains mod.name then continue
    if mod.name == name then return true
    seen := seen.insert mod.name
    -- A module that can't be read is an error of its own build.
    let some header ← (some <$> do parseImports' (← IO.FS.readFile mod.leanFile) mod.leanFile.toString) <|> pure none | continue
    todo := todo ++ (header.imports.filterMap (ws.findModule? ·.module)).filter (·.lib.name == lib.name)
  return false

/-- The module whose initializer Lean runs for the plugin `dynlib` (`Lean.loadPlugin`): the one that the name of the file
stands for, which is a library's `libName`. None when a library has no such module: the plugin doesn't load. -/
def pluginModule? (ws : Workspace) : LeanLib ⊕ Lake.Module → IO (Option Lake.Module)
  | .inr mod => return some mod
  | .inl lib => do
    let stem := (lib.libName.dropSuffix "_shared").toString
    -- The name that `stem` stands for, without the package's part, which any other stem of the package has too.
    let package := (mkModuleInitializationStem `a lib.pkg.id?).dropSuffix (Name.mangle `a "")
    let name := Name.demangle (stem.dropPrefix package).toString
    if mkModuleInitializationStem name lib.pkg.id? != stem then return none
    return if ← isLinked ws lib name then some {lib, name} else none

/-- The plugins `plugins` of package `pkg`, in the order in which Lean loads them: each with its name, whether it is Lean code of the
workspace and, when Lean loads that, the module whose initializer runs, with its file. -/
def pluginsOfJ (ws : Workspace) (pkg : Package) (plugins : TargetArray Lake.Dynlib) : IO Json :=
  Json.arr <$> plugins.mapM fun target => do
    let dynlib := leanDynlib? ws pkg target.key
    let module ← dynlib.bindM (pluginModule? ws)
    return Json.mkObj [
      ("name", toJson (toString target.key)),
      ("lean", toJson dynlib.isSome),
      ("module", toJson <| module.map fun mod =>
        Json.mkObj [("name", toJson mod.name.toString), ("file", toJson mod.leanFile.toString)])]

/-- The plugins of library `lib`, in the order in which Lean loads them. -/
def pluginsJ (ws : Workspace) (lib : LeanLib) : IO Json :=
  pluginsOfJ ws lib.pkg lib.plugins

/-- A job with the trace of what Lake's builds of the modules `mods` depend on, which builds no Lean code: for each of them and of the
modules that they import, its source and what `Module.recFetchPreSetup` hashes, with what its library needs first and loads. A plugin
that is Lean code of the workspace stands for its modules in turn. For the program `exe?`, with these modules linked, also what
`LeanExe.recBuildExe` takes. -/
def traceLeanCode (ws : Workspace) (mods : Array Lake.Module) (exe? : Option LeanExe) : FetchM (Job Unit) := ensureJob do
  let mut todo := mods
  let mut all : OrdModuleSet := .empty
  let mut libs : Array LeanLib := #[]
  let mut jobs : Array OpaqueJob := #[]
  while let some next := todo.back? do
    todo := todo.pop
    if all.toHashSet.contains next then continue
    let some imports ← (← next.transImports.fetch).waitUnlessCanceled?
      | error s!"bad imports (see the '{next.name.toString}' job for details)"
    for mod in imports.push next do
      all := all.insert mod
      let lib := mod.lib
      if libs.any fun l => l.pkg.baseName == lib.pkg.baseName && l.name == lib.name then continue
      libs := libs.push lib
      jobs := jobs.push (← lib.extraDep.fetch).toOpaque
      for target in lib.dynlibs ++ lib.plugins do
        match leanDynlib? ws lib.pkg target.key with
        | some (.inl lib) => todo := todo ++ (← lib.getModuleArray)
        | some (.inr mod) => todo := todo.push mod
        | none => jobs := jobs.push (← target.fetchIn lib.pkg).toOpaque
      if exe?.isSome then
        for target in lib.moreLinkObjs do jobs := jobs.push (← target.fetchIn lib.pkg).toOpaque
        for target in lib.moreLinkLibs do jobs := jobs.push (← target.fetchIn lib.pkg).toOpaque
  if let some exe := exe? then
    for pkg in (← (← exe.pkg.transDeps.fetch).await).push exe.pkg do
      for lib in pkg.externLibs do jobs := jobs.push (← lib.static.fetch).toOpaque
  let overrides ← getLeanOptOverrides
  (Job.mixArray jobs "needs").mapM fun _ => do
    if let some exe := exe? then
      addPureTrace (exe.exeOnlyLinkArgs ++ exe.root.linkArgs) "LeanExe.linkArgs"
    for mod in all.toArray do
      addTrace (← computeTrace (TextFilePath.mk mod.leanFile))
      let options := (mod.leanOptions ++ (overrides.find? mod.pkg.baseName |>.getD {})).values.foldl (init := #[]) fun options name value =>
        options.push s!"-D{name}={value.asCliFlagValue}"
      addPureTrace mod.name "Module.name"
      addPureTrace mod.pkg.id? "Package.id?"
      addPureTrace mod.platformIndependent "Module.platformIndependent"
      addPureTrace options "options"
      addPureTrace mod.leanArgs "Module.leanArgs"
      if exe?.isSome || mod.shouldPrecompile then addPureTrace mod.leancArgs "Module.leancArgs"

/-- `ws` in which a library or executable stands for its Lean code (`traceLeanCode`): fetching one builds none. leap builds the Lean code
that a library needs itself, before (`needsJ?`). -/
def withLeanSources (ws : Workspace) : Workspace :=
  let library := fun (lib : LeanLib) => do traceLeanCode ws (← lib.getModuleArray) none
  let elabArts : LibraryFacetConfig LeanLib.elabArtsFacet := mkFacetJobConfig library
  let irArts : LibraryFacetConfig LeanLib.irArtsFacet := mkFacetJobConfig library
  let exe : LeanExeFacetConfig LeanExe.exeFacet := mkFacetJobConfig fun (exe : LeanExe) => do
    (← traceLeanCode ws #[exe.root] (some exe)).mapM fun _ => do
      unless ← exe.file.pathExists do
        error s!"the executable {exe.name} is not built: a library or executable whose targets run it has to name it in `needs`"
      return exe.file
  ws.addFacetConfig elabArts.toFacetConfig |>.addFacetConfig irArts.toFacetConfig |>.addFacetConfig exe.toFacetConfig

/-- What library `lib` takes that Lake hashes into the trace of each of its modules, built (`Module.recFetchPreSetup`): the
hashes of the traces of its `extraDep` facet and its `dynlibs`. leap builds no shared libraries of the workspace's Lean code:
it runs a plugin's modules itself (`pluginsJ`), and has no use for one among the `dynlibs`. -/
def fetchModuleInputs (lib : LeanLib) : FetchM (Job String) := do
  let hash {α : Type} (job : Job α) : FetchM (Job String) :=
    job.mapM (sync := true) fun _ => return (← getTrace).hash.toString
  let ws ← getWorkspace
  let dynlibs : TargetArray Lake.Dynlib := lib.dynlibs.filter fun target => (leanDynlib? ws lib.pkg target.key).isNone
  let hashes := #[← hash (← lib.extraDep.fetch), ← hash (← dynlibs.fetchIn lib.pkg "module dynlibs")]
  return (Job.collectArray hashes "module inputs").map (sync := true) (" ".intercalate ·.toList)

/-- The library named `lib` of package `p`, and whether leap loads its native code for its modules: not that of an executable,
whose root module is of a library of the executable's own name and settings (`LeanExe.toLeanLib`). -/
def findNativeLib? (p : Package) (lib : String) : Option (LeanLib × Bool) :=
  ((p.leanLibs.find? (·.name.toString == lib)).map (·, true)) <|>
    ((p.leanExes.find? (·.name.toString == lib)).map (·.toLeanLib, false))

/-- The modules of the root package's libraries and its executables' roots: every module a target of it can take. -/
def rootModules (ws : Workspace) : IO (Array Lake.Module) := do
  let mut mods := ws.root.leanExes.map (·.root)
  for lib in ws.root.leanLibs do
    mods := mods ++ (← try lib.getModuleArray catch _ => pure #[])
  return mods

/-- A library's effective Lean options, matching `Module.leanOptions`. -/
def libSettingsJ (frontend : OptionDecls) (lib : LeanLib) : Json :=
  leanOptionsJ frontend lib.leanOptions

/-- A library's effective language-server options, matching `Module.serverOptions`. -/
def libServerSettingsJ (frontend : OptionDecls) (lib : LeanLib) : Json :=
  leanOptionsJ frontend lib.serverOptions

def nameMapStrJ (m : NameMap String) : Json :=
  let pairs := (m.toArray.map fun (k, v) => (k.toString, v)).qsort (fun a b => a.1 < b.1)
  Json.arr <| pairs.map fun (k, v) => Json.arr #[toJson k, toJson v]

def leanCfgJ (c : LeanConfig) : Json :=
  Json.mkObj [
    ("buildType", toJson c.buildType.toString),
    ("backend", toJson c.backend.toString),
    ("leanOptions", Json.arr <| c.leanOptions.map fun o => Json.arr #[toJson o.name.toString, toJson o.value]),
    ("moreServerOptions", Json.arr <| c.moreServerOptions.map fun o => Json.arr #[toJson o.name.toString, toJson o.value]),
    ("moreLeanArgs", toJson c.moreLeanArgs),
    ("weakLeanArgs", toJson c.weakLeanArgs),
    ("moreLeancArgs", toJson c.moreLeancArgs),
    ("weakLeancArgs", toJson c.weakLeancArgs),
    ("moreLinkArgs", toJson c.moreLinkArgs),
    ("weakLinkArgs", toJson c.weakLinkArgs),
    ("hasLinkObjsOrLibs", toJson (!c.moreLinkObjs.isEmpty || !c.moreLinkLibs.isEmpty)),
    ("hasLoadedLibs", toJson (!c.dynlibs.isEmpty || !c.plugins.isEmpty)),
    ("allowNonModules", toJson c.allowNonModules),
    ("requiresModuleSystem", toJson c.requiresModuleSystem)
  ]

def depSrcJ : Option DependencySrc → Json
  | none => Json.null
  | some (.path dir copy) => Json.mkObj [("kind", "path"), ("dir", toJson dir.toString), ("copy", toJson copy)]
  | some (.git url rev? subDir?) => Json.mkObj [
      ("kind", "git"), ("url", toJson url), ("rev", toJson rev?), ("subDir", toJson (subDir?.map (·.toString)))
    ]

def globJ : Lake.Glob → Json
  | .one n => Json.mkObj [("kind", "one"), ("name", n.toString)]
  | .submodules n => Json.mkObj [("kind", "submodules"), ("name", n.toString)]
  | .andSubmodules n => Json.mkObj [("kind", "andSubmodules"), ("name", n.toString)]

/-- What library `lib` needs first (`neededTargets`), of what can be Lean code of a workspace (`leanTarget?`): each target with its package
and its facet. One of the library's own package is without the package, whose key has its place in the workspace that is loaded now. -/
def neededTargetsJ (lib : LeanLib) : Json :=
  let target (owner name : Name) (facet? : Option Name) :=
    let owner? := if owner.isAnonymous || owner == lib.pkg.keyName then none else some owner.toString
    Json.mkObj [("package", toJson owner?), ("name", toJson name.toString), ("facet", toJson (facet?.map (·.toString)))]
  Json.arr <| (neededTargets lib).filterMap fun key => match (key : BuildKey) with
    | .packageTarget owner name => some (target owner name none)
    | .facet (.packageTarget owner name) facet => some (target owner name (some facet))
    | _ => none

def pkgConfigJ (pkg : Package) (lakeOpts : NameMap String) : Json :=
  let customDecls := pkg.targetDecls.filterMap fun d =>
    if d.kind.isAnonymous then some d.name.toString else none
  let libs := pkg.leanLibs.map fun lib => Json.mkObj [
    ("name", toJson lib.name.toString),
    ("srcDir", toJson lib.config.srcDir.toString),
    ("roots", toJson (lib.config.roots.map (·.toString))),
    ("globs", Json.arr (lib.config.globs.map globJ)),
    ("precompileModules", toJson lib.config.precompileModules),
    ("precompileImports", toJson lib.config.precompileImports),
    ("precompileLibrary", toJson lib.config.precompileLibrary),
    ("isPlugin", toJson lib.isPlugin),
    ("hasExtraDeps", toJson (!lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty)),
    ("needs", neededTargetsJ lib),
    ("elabOnlyDefault", toJson (lib.defaultFacets.all (· == LeanLib.elabArtsFacet))),
    ("customNativeFacet", toJson (customNativeFacet? (lib.nativeFacets false))),
    ("lean", leanCfgJ lib.config.toLeanConfig)
  ]
  let exes := pkg.leanExes.map fun exe => Json.mkObj [
    ("name", toJson exe.name.toString),
    ("srcDir", toJson exe.config.srcDir.toString),
    ("root", toJson exe.config.root.toString),
    ("exeName", toJson exe.config.exeName),
    ("hasExtraDeps", toJson (!exe.config.needs.isEmpty || !exe.config.extraDepTargets.isEmpty)),
    ("needs", neededTargetsJ exe.toLeanLib),
    ("supportInterpreter", toJson exe.supportInterpreter),
    ("sharedLean", toJson exe.sharedLean),
    ("exeOnlyLinkArgs", toJson exe.exeOnlyLinkArgs),
    ("customNativeFacet", toJson (customNativeFacet? (exe.root.nativeFacets false))),
    ("lean", leanCfgJ exe.config.toLeanConfig)
  ]
  let deps := pkg.depConfigs.map fun d => Json.mkObj [
    ("name", toJson d.name.toString),
    ("src", depSrcJ d.src?),
    ("opts", nameMapStrJ d.opts)
  ]
  Json.mkObj [
    ("pkgDir", toJson pkg.dir.toString),
    ("relConfigFile", toJson pkg.relConfigFile.toString),
    ("lakeOpts", nameMapStrJ lakeOpts),
    -- The package's place in the workspace, which its configuration can look at (`__name__`): the root's is the same in each.
    ("place", toJson <| match pkg.keyName with | .num _ 0 => "0" | name => name.toString),
    ("pkg", Json.mkObj [
      ("origName", toJson pkg.origName.toString),
      ("bootstrap", toJson pkg.bootstrap),
      ("srcDir", toJson pkg.config.srcDir.toString),
      ("buildDir", toJson pkg.config.buildDir.toString),
      ("leanLibDir", toJson pkg.config.leanLibDir.toString),
      ("irDir", toJson pkg.config.irDir.toString),
      ("nativeLibDir", toJson pkg.config.nativeLibDir.toString),
      ("binDir", toJson pkg.config.binDir.toString),
      ("packagesDir", toJson pkg.config.packagesDir.toString),
      ("precompileModules", toJson pkg.precompileModules),
      ("precompileImports", toJson pkg.precompileImports),
      ("moreGlobalServerArgs", toJson pkg.moreGlobalServerArgs),
      ("hasExtraDepTargets", toJson (!pkg.extraDepTargets.isEmpty)),
      ("hasExternLibs", toJson (!pkg.externLibs.isEmpty)),
      ("hasNativeExeMeta", toJson true),
      ("enableArtifactCache", toJson pkg.enableArtifactCache?),
      ("restoreAllArtifacts", toJson pkg.restoreAllArtifacts?),
      ("lean", leanCfgJ pkg.config.toLeanConfig),
      ("defaultTargets", toJson (pkg.defaultTargets.map (·.toString))),
      ("customTargets", toJson customDecls),
      ("libs", Json.arr libs),
      ("exes", Json.arr exes),
      ("deps", Json.arr deps)
    ])
  ]

/-- Lake.loadWorkspace with a pause after loading the root. The CLI holds the workspace lock
while it materializes missing Git sources for this configuration. Lake still resolves every
dependency against the same manifest, without elaborating the root a second time. -/
unsafe def loadWorkspaceWithSources (installPath out : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  runConfigLogged config do
    let ws ← Lake.loadWorkspaceRoot config
    if !config.updateDeps then
      if let some manifest ← Manifest.load? ws.manifestFile then
        if !ws.root.depConfigs.isEmpty && !manifest.packages.isEmpty &&
            ws.manifestFile == config.wsDir / defaultManifestFile && config.packageOverrides.isEmpty then
          let tmp := System.FilePath.mk (out ++ ".tmp")
          IO.FS.writeFile tmp (pkgConfigJ ws.root config.lakeOpts).compress
          IO.FS.rename tmp out
          if (← (← IO.getStdin).getLine) != "continue\n" then failure
        return ← ws.materializeDeps manifest config.leanOpts config.reconfigure config.packageOverrides
    ws.updateAndMaterialize {} config.leanOpts config.updateToolchain

/-- Evaluate a single standalone `lakefile.lean` package with `lakeOpts` and write `pkgConfigJ` to `out`. -/
unsafe def pkgConfig (installPath out lakefile optsJson : String) : IO Unit := do
  let baseCfg ← loadConfigHere installPath
  let lakefilePath := System.FilePath.mk lakefile
  let some pkgDir := lakefilePath.parent | throw <| IO.userError s!"pkg-config: {lakefile} has no parent"
  let some relCfg := lakefilePath.fileName | throw <| IO.userError s!"pkg-config: {lakefile} has no filename"
  let pairs : Array (String × String) ← match Json.parse optsJson >>= fromJson? with
    | .ok a => pure a
    | .error e => throw <| IO.userError s!"pkg-config: invalid opts JSON: {e}"
  let lakeOpts : NameMap String := pairs.foldl (init := {}) fun m (k, v) => m.insert (stringToLegalOrSimpleName k) v
  let cfg : LoadConfig := {
    baseCfg with
    wsDir := pkgDir
    pkgDir := pkgDir
    relConfigFile := System.FilePath.mk relCfg
    configFile := lakefilePath
    lakeOpts
    reconfigure := true
  }
  let (pkg?, log) ← (Lake.loadPackage cfg).run?
  let some pkg := pkg? | throw <| IO.userError s!"pkg-config failed for {lakefile}: {log}"
  let pid ← IO.Process.getPID
  let nanos ← IO.monoNanosNow
  let tmp := System.FilePath.mk s!"{out}.tmp.{pid}.{nanos}"
  IO.FS.writeFile tmp (pkgConfigJ pkg lakeOpts).compress
  IO.FS.rename tmp (System.FilePath.mk out)

def seedModJ (ws : Workspace) (frontend : OptionDecls) (mod : Lake.Module) : IO Json := do
  return Json.mkObj [
    ("name", toJson mod.name),
    ("file", toJson mod.leanFile.toString),
    ("relFile", toJson mod.relLeanFile.toString),
    ("pkgId", toJson mod.pkg.id?),
    ("pkgBaseName", toJson mod.pkg.baseName),
    ("pkgKeyName", toJson mod.pkg.keyName),
    ("pkgPrettyName", toJson mod.pkg.prettyName),
    ("libName", toJson mod.lib.name),
    ("settings", settingsJ frontend mod),
    ("leanArgs", toJson mod.leanArgs),
    ("weakLeanArgs", toJson mod.weakLeanArgs),
    ("serverOptions", serverSettingsJ frontend mod),
    ("precompile", toJson mod.shouldPrecompile),
    ("precompileImports", toJson mod.shouldPrecompileImports),
    ("allowNonModules", toJson mod.allowNonModules),
    ("requiresModuleSystem", toJson mod.requiresModuleSystem),
    ("hasNatives", toJson (hasNatives mod.lib)),
    ("plugins", ← pluginsJ ws mod.lib),
    -- An executable's root is of a library of the executable's name.
    ("exeInputs", toJson (mod.pkg.leanExes.any (·.name == mod.lib.name) && hasModuleInputs mod.lib)),
    ("native", libNativeSpecJ mod.lib)
  ]

/-- Switch `ws`'s Lean/Lake install to Leap's prepared sysroot `nativesSysroot` and disable Lake's cloud
cache so `workspaceMeta`, `natives`, and `natives-check` all execute native builds and freshness checks
with the same workspace configuration while loading the workspace under the shared toolchain prefix and
ambient process environment. -/
unsafe def withNativesSysroot (ws : Workspace) (nativesSysroot : System.FilePath)
    (sdkLibDir? : Option System.FilePath := none) : IO Workspace := do
  let install ← nativesInstall nativesSysroot
  let install := match sdkLibDir? with
    | some dir =>
      if !install.customCc then
        let extra := #["-L", dir.toString]
        { install with
          ccLinkStaticFlags := install.ccLinkStaticFlags ++ extra
          ccLinkSharedFlags := install.ccLinkSharedFlags ++ extra }
      else
        install
    | none => install
  return { ws with lakeEnv := { ws.lakeEnv with lean := install, lake := .ofLean install, noCache := true } }

/-- Lake owns the executable trace and links prebuilt direct-LLVM objects alongside any external
targets (`extern_lib`, `moreLinkObjs`, `moreLinkLibs`) without invoking a C compiler on Lean modules. -/
private structure ExecutableBuild where
  root : String
  file : String
  dir : System.FilePath
  objects : Array (String × System.FilePath)
  checked : Array String
  checkOnly : Bool
  checker : System.FilePath
  sdkLibDir : Option System.FilePath := none
  deriving FromJson

private def executableWorkspace (ws : Workspace) (cfg : ExecutableBuild)
    (uncheckedObjs : IO.Ref (Std.HashSet System.FilePath)) : IO Workspace := do
  let checked := Std.HashSet.ofArray cfg.checked
  let objects := Std.HashMap.ofArray cfg.objects
  let prebuilt (facet : Name) [FamilyOut FacetOut facet System.FilePath] (label : String) :
      ModuleFacetConfig facet :=
    mkFacetJobConfig fun mod => do
      let some file := objects[mod.name.toString]?
        | error s!"no compiled object for {mod.name}"
      unless checked.contains mod.name.toString do
        uncheckedObjs.modify (·.insert file)
      Job.async do
        newTrace s!"{mod.name}:{label}"
        addTrace (← computeTrace file)
        addLeanTrace
        return file
  return ((((((ws.addModuleFacetConfig (prebuilt Lake.Module.oFacet "o"))
    |>.addModuleFacetConfig (prebuilt Lake.Module.coFacet "c.o"))
    |>.addModuleFacetConfig (prebuilt Lake.Module.oExportFacet "o.export"))
    |>.addModuleFacetConfig (prebuilt Lake.Module.coExportFacet "c.o.export"))
    |>.addModuleFacetConfig (prebuilt Lake.Module.oNoExportFacet "o.noexport"))
    |>.addModuleFacetConfig (prebuilt Lake.Module.coNoExportFacet "c.o.noexport"))

/-- Check the actual object inputs, including external targets, before asking
Lake to link. A refusal is distinct from a compiler or linker failure. -/
private def buildExecutable (kit : System.FilePath) (cfg : ExecutableBuild)
    (uncheckedObjs : IO.Ref (Std.HashSet System.FilePath)) (exe : LeanExe) : FetchM (Job Json) :=
  withRegisterJob s!"{exe.name}:exe" <| withCurrPackage exe.pkg do
    let infoJob ← exe.root.linkInfoNoExport.fetch
    infoJob.mapM fun info => do
      let args := exe.exeOnlyLinkArgs ++ info.args
      let skip ← uncheckedObjs.get
      let checkedObjs := info.objs.filter (!skip.contains ·)
      let inputs := cfg.dir / "inputs.json"
      let libs ← mkLinkOrder info.libs
      IO.FS.writeFile inputs (Json.mkObj [
        ("kit", toJson kit), ("objects", toJson checkedObjs),
        ("libraries", toJson (libs.map (·.path))), ("args", toJson args)]).compress
      let result ← IO.Process.output {cmd := cfg.checker.toString, args := #["executable-inputs", inputs.toString]}
      unless result.exitCode == 0 do error s!"checking native inputs: {result.stderr}"
      unless result.stdout.isEmpty do
        if cfg.checkOnly then error "native inputs refused"
        return Json.mkObj [("reason", toJson result.stdout.trimAscii.toString)]
      -- Lake traces a raw object argument as a string. Trace its contents
      -- too, so replacing that object invalidates a native executable.
      for arg in args do
        let path := System.FilePath.mk arg
        if !arg.startsWith "-" && (← path.pathExists) && !(← path.isDir) then
          addTrace (← computeTrace path)
      addPureTrace exe.exeOnlyLinkArgs "LeanExe.exeOnlyLinkArgs"
      addPureTrace cfg.checked "Leap.checkedModules"
      let file ← buildLeanExeSync (cfg.dir / "program") info.objs info.libs args exe.sharedLean
      return Json.mkObj [("program", toJson file)]

unsafe def executable (ws : Workspace) (kit input out : System.FilePath) : IO Unit := do
  let cfg : ExecutableBuild ← IO.ofExcept <| (Json.parse (← IO.FS.readFile input)).bind fromJson?
  let some exe := (ws.packages.flatMap (·.leanExes)).find? fun e =>
      e.root.name.toString == cfg.root && e.file.toString == cfg.file
    | throw <| IO.userError s!"no executable for {cfg.root} at {cfg.file}"
  let refuse := fun (why : String) => IO.FS.writeFile out (Json.mkObj [("reason", toJson why)]).compress
  if exe.supportInterpreter then return ← refuse "the target requests interpreter support"
  if exe.sharedLean then return ← refuse "the target requires shared Lean libraries"
  for (name, _) in cfg.objects do
    let some mod := (if name == cfg.root then some exe.root else ws.findModule? name.toName)
      | return ← refuse s!"cannot resolve the native target for {name}"
    if mod.backend == .llvm then return ← refuse s!"{name} uses the LLVM backend"
    for facet in mod.nativeFacets false do
      unless [Lake.Module.oFacet, Lake.Module.coFacet, Lake.Module.oExportFacet, Lake.Module.coExportFacet].contains facet.name do
        return ← refuse s!"{name} uses the custom native facet {facet.name}"
  let uncheckedObjs ← IO.mkRef (∅ : Std.HashSet System.FilePath)
  let ws ← executableWorkspace (← withNativesSysroot ws kit cfg.sdkLibDir) cfg uncheckedObjs
  let job := buildExecutable kit cfg uncheckedObjs exe
  if cfg.checkOnly then
    if ← ws.checkNoBuild job then
      IO.FS.writeFile out (Json.mkObj [("program", toJson (cfg.dir / "program"))]).compress
    else
      refuse "native inputs changed"
  else
    IO.FS.writeFile out (← ws.runBuild job).compress

/-- Build custom Lake `target` declarations listed in `lines` (one `PACKAGE TARGET` line each). -/
unsafe def customTargetsLines (ws : Workspace) (lines : Array String) : IO Unit := do
  let specs ← lines.mapM fun line => do
    let [pkg, target] := line.splitOn " " | throw <| IO.userError s!"custom-targets: a line is a package and a target: `{line}`"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some decl := p.findTargetDecl? target.toName | throw <| IO.userError s!"no target {target} in package {pkg}"
    unless decl.kind.isAnonymous do
      throw <| IO.userError s!"{target} in package {pkg} is not a custom target"
    return (p, decl.name)
  let _ ← ws.runBuild do
    let jobs ← specs.mapM fun (pkg, name) => withCurrPackage pkg do
      return (← (pkg.target name).fetch).toOpaque
    return Job.mixArray jobs

/-- Build native inputs for the `PACKAGE LIBRARY` specs in `lines` (and any inline custom targets in
`customTargetLines` inside the same native child-env window), writing the native result JSON to `out`. -/
unsafe def buildNativesLines (ws : Workspace) (lines : Array String) (out : System.FilePath)
    (customTargetLines : Array String := #[]) : IO Unit := do
  let libs ← lines.mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"natives: a line is a package and a library: `{line}`"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := findNativeLib? p lib | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  -- Signal the runtime to activate native-build child env overrides (`PATH`, `LAKE_NO_CACHE`, `LEAP_TOOLCHAIN`)
  -- strictly for the duration of `ws.runBuild` (deactivated when `out` is atomically renamed below).
  let envStartTmp := System.FilePath.mk (out.toString ++ ".env-start.tmp")
  let envStart := System.FilePath.mk (out.toString ++ ".env-start")
  IO.FS.writeFile envStartTmp ""
  IO.FS.rename envStartTmp envStart
  let rows ← (withLeanSources ws).runBuild do
    let jobs ← libs.mapM fun (lib, links) => withCurrPackage lib.pkg do
      let dep ← fetchModuleInputs lib
      let objs ← if links then lib.moreLinkObjs.mapM (·.fetchIn lib.pkg) else pure #[]
      let externs ← if links then lib.pkg.externLibs.mapM (·.static.fetch) else pure #[]
      let dynlibs ← if links then lib.moreLinkLibs.mapM (·.fetchIn lib.pkg) else pure #[]
      let objs := Job.collectArray (objs ++ externs) "natives:objects"
      let dynlibs := Job.collectArray dynlibs "natives:libraries"
      let job ← dep.bindM (sync := true) fun trace => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure <| Json.mkObj [("package", toJson lib.pkg.baseName), ("library", toJson lib.name),
            ("objects", toJson (os.map (·.toString))), ("libraries", toJson (ls.map (·.path.toString))),
            ("trace", toJson trace)]
      return job
    return Job.collectArray jobs "natives"
  if !customTargetLines.isEmpty then
    customTargetsLines ws customTargetLines
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp (Json.arr rows).compress
  IO.FS.rename tmp out

/-- `x` with the jobs it starts kept from the build's monitor, which would count an out-of-date module's job as the
build's failure. -/
def unmonitored (x : FetchM α) : FetchM α := .ofFn fun fetch pkg? stack store ctx log => do
  x.toFn fetch pkg? stack store { ctx with registeredJobs := ← mkJobQueue } log

/-- Build a `noBuild` `BuildContext` for direct per-library freshness checks without Lake's 100 ms monitor polling
loop, matching `Lake.mkBuildContext` for `macosxDeploymentTarget?` and bootstrap `leanIncludeDirs`. -/
def mkNoBuildContext (ws : Workspace) (jobs : JobQueue) : BaseIO BuildContext := return {
  opaqueWs := ws
  toBuildConfig := {
    noBuild := true
    verbosity := .quiet
    macosxDeploymentTarget? := ← id do
      if System.Platform.isOSX then
        return some <| (← IO.getEnv "MACOSX_DEPLOYMENT_TARGET").getD "99.0"
      else
        return none
  }
  registeredJobs := jobs
  leanTrace := .ofHash (pureHash ws.lakeEnv.leanGithash)
    s!"Lean {Lean.versionStringCore}, commit {ws.lakeEnv.leanGithash}"
  leanIncludeDirs := ← ws.packages.mapM fun pkg => do
    unless pkg.bootstrap do
      return none
    let dir := pkg.bootstrapIncludeDir
    let mut trace := BuildTrace.nil "Lean includes"
    for header in #["lean.h", "config.h", "version.h", "mimalloc.h"] do
      let leanH := TextFilePath.mk <| dir / "lean" / header
      match ← (computeTrace (n := IO) leanH).toBaseIO with
      | .ok fileTrace => trace := trace.mix fileTrace
      | .error (.noFileOrDirectory ..) => continue
      | _ => return none
    return some (dir, trace)
}

/-- Check whether each `PACKAGE LIBRARY` spec in `lines` has all native inputs up to date under Lake's
`noBuild := true` without running any compiler or build action, writing `[{"package", "library", "upToDate", "objects",
"libraries", "trace"}]` atomically to `out`. Runs each library directly via `FetchT.run` in a fresh `BuildStore` and drains
all registered child jobs before emitting the per-library observation separator, avoiding `Monitor.main`'s 100 ms
poll sleep and preventing cross-library observation bleed. -/
unsafe def nativesCheckLines (ws : Workspace) (nativesSysroot : System.FilePath) (lines : Array String) (out : System.FilePath) : IO Unit := do
  let libs ← lines.mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"natives-check: a line is a package and a library: `{line}`"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := findNativeLib? p lib | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  let sepTmp := System.FilePath.mk (out.toString ++ ".sep.tmp")
  let sep := System.FilePath.mk (out.toString ++ ".sep")
  let mut rows : Array Json := Array.mkEmpty libs.size
  for (lib, links) in libs do
    -- Resolve `nativesSysroot` inside each library's observation segment so `LEAN_CC`/`CC`/`LEAN_AR`/`AR`
    -- and bundled tool probes invalidate per-library `natives-check` rows without polluting workspace plans.
    let wsNat := withLeanSources (← withNativesSysroot ws nativesSysroot)
    let jobs ← mkJobQueue
    let bctx ← mkNoBuildContext wsNat jobs
    let fetch : FetchM (Job (Array String × Array String × String)) := withCurrPackage lib.pkg do
      let dep ← fetchModuleInputs lib
      let objs ← if links then lib.moreLinkObjs.mapM (·.fetchIn lib.pkg) else pure #[]
      let externs ← if links then lib.pkg.externLibs.mapM (·.static.fetch) else pure #[]
      let dynlibs ← if links then lib.moreLinkLibs.mapM (·.fetchIn lib.pkg) else pure #[]
      let objs := Job.collectArray (objs ++ externs) "natives-check:objects"
      let dynlibs := Job.collectArray dynlibs "natives-check:libraries"
      dep.bindM (sync := true) fun trace => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure (os.map (·.toString), ls.map (·.path.toString), trace)
    let fetchRes ← (fetch.run.run'.run bctx).run Log.empty
    let mainRes ← match fetchRes with
      | .ok job _ => pure (some job.task.get)
      | .error _ _ => pure none
    -- Drain every job registered during this library's check before switching segments so no
    -- background task reads files after the separator, and detect any required failure/rebuild.
    let mut regIdx := 0
    let mut regOk := true
    repeat
      let reg ← jobs.get
      if regIdx >= reg.size then break
      let j := reg[regIdx]!
      regIdx := regIdx + 1
      let r := j.task.get
      let st := r.state
      let logFailed := st.log.hasEntries && st.log.maxLv ≥ .error
      let errRes := match r with | .error _ _ => true | .ok _ _ => false
      if st.wantsRebuild || (!j.optional && (errRes || logFailed)) then
        regOk := false
    let row := match mainRes with
      | some (.ok (os, ls, trace) st) =>
        let logFailed := st.log.hasEntries && st.log.maxLv ≥ .error
        if regOk && !st.wantsRebuild && !logFailed then
          Json.mkObj [
            ("package", toJson lib.pkg.baseName),
            ("library", toJson lib.name),
            ("upToDate", toJson true),
            ("objects", toJson os),
            ("libraries", toJson ls),
            ("trace", toJson trace)]
        else
          Json.mkObj [
            ("package", toJson lib.pkg.baseName),
            ("library", toJson lib.name),
            ("upToDate", toJson false),
            ("objects", Json.arr #[]),
            ("libraries", Json.arr #[])]
      | _ =>
        Json.mkObj [
          ("package", toJson lib.pkg.baseName),
          ("library", toJson lib.name),
          ("upToDate", toJson false),
          ("objects", Json.arr #[]),
          ("libraries", Json.arr #[])]
    rows := rows.push row
    IO.FS.writeFile sepTmp ""
    IO.FS.rename sepTmp sep
  try IO.FS.removeFile sep catch _ => pure ()
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp (Json.arr rows).compress
  IO.FS.rename tmp out

/-- The modules the file `modules` lists whose `.olean` files Lake's build would take as they are: its no-build check of
each module's artifacts against its source, its imports' artifacts, its options and the toolchain, whose githash is
`githash` (stock Lean's, which the traces of stock's builds hold; the workspace is loaded under this program's, so that
its configuration caches are its own). Written to the file `out`: a JSON object, by module, of its `.olean`'s path. -/
unsafe def stock (ws : Workspace) (modules out : System.FilePath) (githash : String) : IO Unit := do
  let ws := { ws with lakeEnv := { ws.lakeEnv with githashOverride := githash } }
  let mods := (← IO.FS.lines modules).filterMap (ws.findModule? ·.toName)
  let rows ← ws.runBuild (cfg := { noBuild := true, verbosity := .quiet }) do
    let jobs ← mods.mapM fun mod => unmonitored do return (← mod.elabArts.fetch).mapResult (sync := true) fun
      | .ok _ s => .ok (some (mod.name.toString, mod.oleanFile.toString)) { s with log := {} }
      -- Out of date, or an import is: Lake would build it.
      | .error _ s => .ok none { s with log := {}, wantsRebuild := false }
    return Job.collectArray jobs "stock"
  IO.FS.writeFile out (Json.mkObj (rows.toList.filterMap id |>.map fun (m, f) => (m, toJson f))).compress

/-- The jobs registered in `jobs` (those registered while they run included) that would build something or, being
required, failed, each with its log. -/
def wouldBuild (jobs : JobQueue) : BaseIO (Array String) := do
  let mut found := #[]
  let mut i := 0
  repeat
    let registered ← jobs.get
    if i >= registered.size then break
    let j := registered[i]!
    i := i + 1
    let r := j.task.get
    -- A failure as Lake's monitor counts one: an error, or an error-level entry in the job's log.
    let errored := match r with | .error .. => true | .ok .. => false
    let logFailed := r.state.log.hasEntries && r.state.log.maxLv ≥ .error
    if r.state.wantsRebuild || (!j.optional && (errored || logFailed)) then
      found := found.push s!"{j.caption}: {r.state.log.toString}"
  return found

/-- How Lake's build of the modules the file `modules` lists (`lake --old --no-cache build +M…`, as stock's measured
builds run it, each module's default facet) runs, for
stock Lean of `githash` (as `stock`), from Lake's own build graph, checked without building. Written to the file `out`:
a JSON object with the toolchain's C compiler `cc`, Lake's `LEAN_PATH` (`leanPath`), by module (`modules`) and by
library (`libraries`).

A module's `lean`: `lean ARGS FILE -o OLEAN -i ILEAN -c C --setup SETUP --json`, ARGS its `leanArgs`, SETUP the
JSON `setup` (Lake's `setup` facet: its options, import artifacts and the libraries loaded into it); `depHash`, the
hash of Lake's inputs of the module's build (its source, its imports' artifacts, the libraries it loads, its options and
the toolchain). A module that postpones its compilation (`compiler.postponeCompile`), whose C file Lake's `leanir`
writes in a run of its own, is refused. Every job of Lake's graph this reads must be up to date: Lake's build would
build nothing.

Its native work, from the jobs Lake's build registers: `object`, when Lake compiles its C file (`M:c.o`): the
arguments ARGS of `cc -c -o OBJECT C ARGS`; `dynlib`, when Lake links its shared library (`M:dynlib`): the library's
file name `file` and the arguments `link` of `cc -shared -o FILE @RSP`, the response file listing OBJECT and then
`link`; and `libraries`, the libraries of the root package whose link (`L:shared`) is charged to the module. A
library's link (`libraries`: its file name `file`, the modules whose objects it links in order, `objects`, and the
arguments `link` after them) is charged to the one module that imports a module of the library from another library
with the fewest transitive imports (ties by name), the earliest of its importers Lake can build. The native work of
dependency packages' modules and libraries is their build's, not the listed modules'. -/
unsafe def stockNative (ws : Workspace) (modules out : System.FilePath) (githash : String) : IO Unit := do
  let ws := { ws with lakeEnv := { ws.lakeEnv with githashOverride := githash } }
  let lean := ws.lakeEnv.lean
  if Lean.Internal.hasLLVMBackend () then
    throw <| IO.userError "stock-native: a toolchain with the LLVM backend writes bitcode, which this does not run"
  let mods ← (← IO.FS.lines modules).mapM fun name => do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    return mod
  let jobs ← mkJobQueue
  -- Stock's measured builds run `lake --old --no-cache build` (bench/stock-wall.py): their freshness is Lake's
  -- modification-time check.
  let bctx ← mkNoBuildContext ws jobs
  let bctx := { bctx with toBuildConfig := { bctx.toBuildConfig with oldMode := true } }
  let fetch : FetchM (Job (Array ((ModuleSetup × String) × Array Lake.Module × Nat))) := do
    let js ← mods.mapM fun mod => withCurrPackage mod.pkg do
      let build ← mod.irArts.fetch
      let presetup ← mod.presetup.fetch
      let imports ← (← mod.imports.fetch).await
      let closure ← (← mod.transImports.fetch).await
      let setup := ((← mod.setup.fetch).zipWith (fun setup pre => (setup, toString pre.trace.hash)) presetup).add build
      return setup.map (sync := true) fun setup => (setup, imports, closure.size)
    return Job.collectArray js "stock-native"
  let refuseStale : IO Unit := do
    let stale ← wouldBuild jobs
    unless stale.isEmpty do
      throw <| IO.userError s!"stock-native: Lake's build would build {stale.size} jobs:\n{"\n".intercalate (stale.toList.take 20)}"
  let setups ← match ← (fetch.run.run'.run bctx).run Log.empty with
    | .ok job _ => match job.task.get with
      | .ok setups _ => pure setups
      | .error _ s => do refuseStale; throw <| IO.userError s!"stock-native: Lake's setups failed:\n{s.log.toString}"
    | .error _ log => throw <| IO.userError s!"stock-native: Lake's build graph failed:\n{log.toString}"
  let mut objects : NameSet := {}
  let mut dynlibs : NameSet := {}
  let mut libraries : Array LeanLib := #[]
  for job in ← jobs.get do
    let (target, kind) := match job.caption.splitOn ":" with
      | [t, k] => (t.toName, k)
      | _ => (.anonymous, "")
    if kind == "shared" then
      if let some lib := ws.root.leanLibs.find? (·.name == target) then
        libraries := libraries.push lib
    else if kind == "c.o" || kind == "dynlib" then
      let some mod := ws.findModule? target | throw <| IO.userError s!"stock-native: no module {target} for {job.caption}"
      if mod.pkg.baseName == ws.root.baseName then
        unless mods.any (·.name == target) do
          throw <| IO.userError s!"stock-native: Lake builds {job.caption} of a module not listed"
        if kind == "c.o" then objects := objects.insert target else dynlibs := dynlibs.insert target
  let linkFlags := #["-L", lean.leanLibDir.toString] ++ lean.ccLinkFlags true
  let refuseLinked (lib : LeanLib) := do
    unless lib.moreLinkObjs.isEmpty && lib.moreLinkLibs.isEmpty && lib.pkg.externLibs.isEmpty do
      throw <| IO.userError s!"stock-native: library {lib.name} links objects or libraries of its own"
  let mut libRows : Array (String × Json) := #[]
  let mut charged : NameMap (Array String) := {}
  for lib in libraries do
    refuseLinked lib
    let libModules : FetchM (Array Lake.Module) := do (← lib.modules.fetch).await
    let libMods ← match ← (libModules.run.run'.run bctx).run Log.empty with
      | .ok ms _ => pure ms
      | .error _ log => throw <| IO.userError s!"stock-native: modules of {lib.name}:\n{log.toString}"
    for m in libMods do
      unless objects.contains m.name do
        throw <| IO.userError s!"stock-native: {lib.name}'s link has no object of {m.name}"
    let importers := (mods.zip setups).filter fun (mod, _, imports, _) =>
      mod.lib.name != lib.name && imports.any fun i => i.lib.name == lib.name && i.pkg.baseName == lib.pkg.baseName
    let some (importer, _) := importers.foldl (init := none) fun best (mod, _, _, size) =>
        match best with
        | some (b, bsize) => if size < bsize || (size == bsize && mod.name.toString < b.name.toString) then some (mod, size) else best
        | none => some (mod, size)
      | throw <| IO.userError s!"stock-native: no listed module imports library {lib.name}"
    charged := charged.insert importer.name ((charged.getD importer.name #[]).push lib.name.toString)
    libRows := libRows.push (lib.name.toString, Json.mkObj [
      ("file", toJson lib.sharedLibFileName.toString),
      ("objects", toJson (libMods.map (·.name.toString))),
      ("link", toJson (lib.weakLinkArgs ++ lib.linkArgs ++ linkFlags))])
  refuseStale
  let rows ← (mods.zip setups).mapM fun (mod, (setup, depHash), _, _) => do
    if setup.isModule && Lean.Compiler.compiler.postponeCompile.get setup.options.toOptions then
      throw <| IO.userError s!"module {mod.name}: its C file is written by `leanir` (`compiler.postponeCompile`)"
    let native := objects.contains mod.name || dynlibs.contains mod.name
    if native then
      -- Lake's object of a module on Linux: `Module.coExport` (the default `nativeFacets`, the C backend), compiled
      -- with the toolchain's own include directory from the C file its `lean -c` wrote.
      unless mod.backend matches .default | .c do
        throw <| IO.userError s!"module {mod.name}: compiled with the LLVM backend"
      unless (mod.nativeFacets true).map (·.name) == #[Module.oExportFacet] do
        throw <| IO.userError s!"module {mod.name}: compiled with its library's own `nativeFacets`"
      if mod.pkg.bootstrap then
        throw <| IO.userError s!"module {mod.name}: compiled in a bootstrap package"
    if dynlibs.contains mod.name then refuseLinked mod.lib
    let object := if objects.contains mod.name then
      toJson (#["-I", lean.includeDir.toString] ++ lean.ccFlags ++ mod.weakLeancArgs ++ mod.leancArgs ++ #["-DLEAN_EXPORTING"])
    else Json.null
    let dynlib := if dynlibs.contains mod.name then
      Json.mkObj [("file", toJson s!"{mod.dynlibName}.{sharedLibExt}"), ("link", toJson (mod.weakLinkArgs ++ mod.linkArgs ++ linkFlags))]
    else Json.null
    return (mod.name.toString, Json.mkObj [
      ("setup", toJson setup), ("depHash", toJson depHash), ("leanArgs", toJson (mod.weakLeanArgs ++ mod.leanArgs)),
      ("object", object), ("dynlib", dynlib), ("libraries", toJson (charged.getD mod.name #[]))])
  IO.FS.writeFile out (Json.mkObj [
    ("cc", toJson lean.cc.toString), ("leanPath", toJson ws.leanPath.toString),
    ("modules", Json.mkObj rows.toList), ("libraries", Json.mkObj libRows.toList)]).compress

/-- Git checkouts visited by `Workspace.materializeDeps`, in package order. A package
can live in a subdirectory of its checkout, and a workspace override can replace its source. -/
private def gitCheckouts (ws : Workspace) : IO (Array (String × String)) := do
  let some manifest ← Manifest.load? ws.manifestFile | return #[]
  let overrides ← Manifest.tryLoadEntries ws.packageOverridesFile
  let entries := (manifest.packages ++ overrides).foldl (init := mkNameMap PackageEntry)
    fun map entry => map.insert entry.name entry
  let dir := ws.dir / (manifest.packagesDir?.getD ws.relPkgsDir)
  let mut repos := #[]
  for pkg in ws.packages do
    unless pkg.isRoot do
      if let some entry := entries.find? pkg.baseName then
        if let .git .. := entry.src then
          repos := repos.push (entry.prettyName, (dir / entry.dirName).toString)
  return repos

/-- Emit slim workspace metadata (packages, libraries, globs, target roots) to `out` so the Rust driver scans all
module headers in parallel; when `nativesOut` is non-empty, read reached `PACKAGE LIBRARY` lines from stdin, build
their native inputs inside the already-loaded workspace without a second resolver invocation, and immediately run a
`noBuild` freshness check (`nativesOut ++ ".check"`) so subsequent cached-plan builds skip spawning `natives-check`. -/
unsafe def workspaceMeta (ws : Workspace) (out keep nativesSysroot nativesOut : System.FilePath) (specs : List String) : IO Unit := do
  let frontend ← getOptionDecls
  maybeWriteFrontendOptions frontend
  let noTargets := specs == ["--no-targets"]
  let (targets, custom) ← if noTargets then pure (#[], #[]) else resolveTargets ws specs
  let keptText? ←
    if noTargets then pure none
    else if (← keep.pathExists) then
      try some <$> IO.FS.readFile keep catch _ => pure none
    else pure none
  let rootMods ← if (keptText?.getD "").isEmpty then pure #[] else rootModules ws
  let mut seeds : Array Json := #[]
  let mut seenSeeds : NameSet := {}
  for (_, mods) in targets do
    for mod in mods do
      unless seenSeeds.contains mod.name do
        seenSeeds := seenSeeds.insert mod.name
        seeds := seeds.push (← seedModJ ws frontend mod)
  for mod in rootMods do
    unless seenSeeds.contains mod.name do
      seenSeeds := seenSeeds.insert mod.name
      seeds := seeds.push (← seedModJ ws frontend mod)
  -- Emit libraries and executables in exact `Workspace.findModule?`/`findTargetModule?` search order:
  -- packages forward, each package's libs/exes reversed.
  let mut optsByPkg : NameMap (NameMap String) := NameMap.empty.insert ws.root.baseName {}
  for pkg in ws.packages do
    for dep in pkg.depConfigs.reverse do
      unless optsByPkg.contains dep.name do
        optsByPkg := optsByPkg.insert dep.name dep.opts
  let mut libs : Array Json := #[]
  let mut exes : Array Json := #[]
  let mut needs : Array Json := #[]
  let mut packages : Array Json := #[]
  let mut pkgConfigs : Array Json := #[]
  for pkg in ws.packages do
    if pkg.relConfigFile.extension == some "lean" then
      pkgConfigs := pkgConfigs.push (pkgConfigJ pkg (optsByPkg.getD pkg.baseName {}))
    let customDecls := pkg.targetDecls.filterMap fun d =>
      if d.kind.isAnonymous then some d.name.toString else none
    packages := packages.push <| Json.mkObj [
      ("baseName", toJson pkg.baseName),
      ("keyName", toJson pkg.keyName),
      ("dir", toJson pkg.dir.toString),
      ("leanLibDir", toJson pkg.leanLibDir.toString),
      ("irDir", toJson pkg.irDir.toString),
      ("defaultTargets", toJson (pkg.defaultTargets.map (·.toString))),
      ("customTargets", toJson customDecls)
    ]
    for lib in pkg.leanLibs.reverse do
      libs := libs.push <| Json.mkObj [
        ("pkgId", toJson pkg.id?),
        ("pkgBaseName", toJson pkg.baseName),
        ("pkgKeyName", toJson pkg.keyName),
        ("pkgPrettyName", toJson pkg.prettyName),
        ("pkgDir", toJson pkg.dir.toString),
        ("name", toJson lib.name),
        ("srcDir", toJson lib.srcDir.toString),
        ("roots", toJson (lib.config.roots.map (·.toString))),
        ("globs", Json.arr (lib.config.globs.map globJ)),
        ("settings", libSettingsJ frontend lib),
        ("leanArgs", toJson lib.leanArgs),
        ("weakLeanArgs", toJson lib.weakLeanArgs),
        ("serverOptions", libServerSettingsJ frontend lib),
        ("precompile", toJson lib.precompileModules),
        ("precompileImports", toJson lib.precompileImports),
        ("precompileLibrary", toJson lib.config.precompileLibrary),
        ("isPlugin", toJson lib.isPlugin),
        ("allowNonModules", toJson lib.allowNonModules),
        ("requiresModuleSystem", toJson lib.requiresModuleSystem),
        ("hasNatives", toJson (hasNatives lib)),
        ("plugins", ← pluginsJ ws lib),
        ("elabOnlyDefault", toJson (lib.defaultFacets.all (· == LeanLib.elabArtsFacet))),
        ("native", libNativeSpecJ lib)
      ]
      if let some row := needsJ? ws lib then needs := needs.push row
    for exe in pkg.leanExes.reverse do
      if let some row := needsJ? ws exe.toLeanLib then needs := needs.push row
      exes := exes.push <| Json.mkObj [
        ("pkgBaseName", toJson pkg.baseName),
        ("pkgKeyName", toJson pkg.keyName),
        ("name", toJson exe.name),
        ("file", toJson exe.file.toString),
        ("rootSrcStem", toJson (exe.root.srcPath "").toString),
        ("root", ← seedModJ ws frontend exe.root),
        ("link", exeLinkSpecJ exe)
      ]
  let env := ws.augmentedEnvVars.map fun (name, value) => Json.arr #[toJson name, toJson value]
  let customTargets := custom.map fun (pkg, target) => Json.mkObj [("package", toJson pkg), ("target", toJson target)]
  -- The modules the targets build without their IR: requested only through `elabOnly` targets.
  let isElabOnly (row : Json) := (row.getObjValAs? Bool "elabOnly").toOption == some true
  let irMods : NameSet := targets.foldl (init := {}) fun acc (row, mods) =>
    if isElabOnly row then acc else mods.foldl (·.insert ·.name) acc
  let elabOnlyMods := (targets.filter (isElabOnly ·.1)).flatMap (·.2.map (·.name)) |>.filter (!irMods.contains ·)
  let payload := (Json.mkObj [
    ("root", toJson ws.root.id?),
    ("rootBaseName", toJson ws.root.baseName),
    ("targets", Json.arr (targets.map (·.1))),
    ("seedModules", Json.arr seeds),
    ("rootModules", toJson (rootMods.map (·.name.toString))),
    ("keptChecked", toJson (!noTargets)),
    ("keptText", match keptText? with | none => Json.null | some s => toJson s),
    ("libs", Json.arr libs),
    ("exes", Json.arr exes),
    ("packages", Json.arr packages),
    ("gitCheckouts", toJson (← gitCheckouts ws)),
    ("env", Json.arr env),
    ("customTargets", Json.arr customTargets),
    ("needs", Json.arr needs),
    ("elabOnlyTargets", toJson elabOnlyMods),
    ("rootLeanOptions", leanOptionsJ frontend ws.leanOptions),
    ("rootLeanArgs", toJson ws.leanArgs),
    ("rootPlugins", ← pluginsOfJ ws ws.root ws.root.plugins),
    ("moreGlobalServerArgs", toJson ws.root.moreGlobalServerArgs),
    ("rootServerOptions", leanOptionsJ frontend ws.serverOptions),
    ("pkgConfigs", Json.arr pkgConfigs)
  ]).compress
  let tmp := System.FilePath.mk (out.toString ++ ".tmp")
  IO.FS.writeFile tmp payload
  IO.FS.rename tmp out
  if !nativesOut.toString.isEmpty then
    let stdin ← IO.getStdin
    let input ← stdin.readToEnd
    let rawLines := input.splitOn "\n" |>.map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty) |>.toArray
    let mut nativeLines : Array String := #[]
    let mut checkOnlyLines : Array String := #[]
    let mut customTargetLines : Array String := #[]
    let mut stockReq : Option (String × String × String) := none
    for line in rawLines do
      if line.startsWith "@STOCK\t" then
        let parts := line.splitOn "\t"
        if parts.length == 4 then
          stockReq := some (parts[1]!, parts[2]!, parts[3]!)
      else if line.startsWith "@NATIVES_CHECK\t" then
        let parts := line.splitOn "\t"
        if parts.length == 2 && !parts[1]!.isEmpty then
          checkOnlyLines := checkOnlyLines.push parts[1]!
      else if line.startsWith "@CUSTOM_TARGETS\t" then
        let parts := line.splitOn "\t"
        if parts.length == 2 && !parts[1]!.isEmpty then
          customTargetLines := customTargetLines.push parts[1]!
      else
        nativeLines := nativeLines.push line
    if !nativeLines.isEmpty && nativesOut.toString != "@stdin" then
      let wsNat ← withNativesSysroot ws nativesSysroot
      buildNativesLines wsNat nativeLines nativesOut customTargetLines
      let checkLines := (nativeLines ++ checkOnlyLines).qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
        if acc.back? == some s then acc else acc.push s
      nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (nativesOut.toString ++ ".check"))
    else if !customTargetLines.isEmpty && nativesOut.toString != "@stdin" then
      let envStartTmp := System.FilePath.mk (nativesOut.toString ++ ".env-start.tmp")
      let envStart := System.FilePath.mk (nativesOut.toString ++ ".env-start")
      IO.FS.writeFile envStartTmp ""
      IO.FS.rename envStartTmp envStart
      let wsCustom ← withNativesSysroot ws nativesSysroot
      customTargetsLines wsCustom customTargetLines
      let tmp := System.FilePath.mk (nativesOut.toString ++ ".tmp")
      IO.FS.writeFile tmp "[]"
      IO.FS.rename tmp nativesOut
      if !checkOnlyLines.isEmpty then
        let checkLines := checkOnlyLines.qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
          if acc.back? == some s then acc else acc.push s
        nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (nativesOut.toString ++ ".check"))
    else if !checkOnlyLines.isEmpty && nativesOut.toString != "@stdin" then
      -- Trigger `LEAP_OBSERVED_AFTER_RENAME` without touching `.env-start` so per-library `noBuild`
      -- verification runs under the ambient environment and never executes build actions twice on retry.
      let tmp := System.FilePath.mk (nativesOut.toString ++ ".tmp")
      IO.FS.writeFile tmp "[]"
      IO.FS.rename tmp nativesOut
      let checkLines := checkOnlyLines.qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
        if acc.back? == some s then acc else acc.push s
      nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (nativesOut.toString ++ ".check"))
    if let some (stockModules, stockOut, stockGithash) := stockReq then
      let wsStock := { ws with lakeEnv := { ws.lakeEnv with noCache := true } }
      stock wsStock stockModules stockOut stockGithash

/-- Build custom Lake `target` declarations listed in `targetsFile` (one `PACKAGE TARGET` line each). -/
unsafe def customTargets (ws : Workspace) (nativesSysroot targetsFile : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines targetsFile).map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let envStartTmp := System.FilePath.mk (targetsFile.toString ++ ".env-start.tmp")
  let envStart := System.FilePath.mk (targetsFile.toString ++ ".env-start")
  IO.FS.writeFile envStartTmp ""
  IO.FS.rename envStartTmp envStart
  let wsCustom ← withNativesSysroot ws nativesSysroot
  customTargetsLines wsCustom lines

/-- The libraries the file `libraries` lists, a line `PACKAGE LIBRARY` each: each one's extra dependency targets built
(its `extraDep` facet: `needs`, `extraDepTargets`, its package's), and what its precompiled modules' native code links
(`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s as static libraries) built, by Lake's build of the
workspace; written to the file `out`, a row per library: its package and name, `objects`, `libraries` and `trace` (`fetchModuleInputs`). -/
unsafe def natives (ws : Workspace) (nativesSysroot libraries out : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines libraries).map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let readyTmp := System.FilePath.mk (out.toString ++ ".ready.tmp")
  let ready := System.FilePath.mk (out.toString ++ ".ready")
  IO.FS.writeFile readyTmp ""
  IO.FS.rename readyTmp ready
  let wsNat ← withNativesSysroot ws nativesSysroot
  buildNativesLines wsNat lines out
  let checkLines := lines.qsort (· < ·) |>.foldl (init := #[]) fun acc s =>
    if acc.back? == some s then acc else acc.push s
  nativesCheckLines ws nativesSysroot checkLines (System.FilePath.mk (out.toString ++ ".check"))

/-- Check whether each library in `libraries` (`PACKAGE LIBRARY` lines) has all native inputs up to date under Lake's
`noBuild := true` without running any compiler or build action, writing `[{"package", "library", "upToDate", "objects",
"libraries", "trace"}]` atomically to `out`. -/
unsafe def nativesCheck (ws : Workspace) (nativesSysroot libraries out : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.lines libraries).map (fun s => s.trimAscii.toString) |>.filter (!·.isEmpty)
  let readyTmp := System.FilePath.mk (out.toString ++ ".ready.tmp")
  let ready := System.FilePath.mk (out.toString ++ ".ready")
  IO.FS.writeFile readyTmp ""
  IO.FS.rename readyTmp ready
  nativesCheckLines ws nativesSysroot lines out

/-- The root package's test or lint driver (`kind`, `test` or `lint`) as `lake test` and `lake lint` resolve it
(`Package.resolveDriver`), in the file `out`: `kind` `script`, `exe` or `lib` with the driver's `package`, `name`, its
target spec `target` and its configured `args`; `error` for a driver Lake cannot resolve or `none` when none is
configured, with Lake's `message`; and `builtinLint`, whether `lake lint` runs builtin lints (the package's
`builtinLint`). -/
unsafe def driver (ws : Workspace) (kind : String) (out : System.FilePath) : IO Unit := do
  let root := ws.root
  let (configured, args) := if kind == "test" then (root.testDriver, root.testDriverArgs) else (root.lintDriver, root.lintDriverArgs)
  let builtinLint := ("builtinLint", toJson (kind == "lint" && root.config.builtinLint? == some true))
  let failed (k message : String) := Json.mkObj [("kind", k), ("message", message), builtinLint]
  let row ← try
      let (pkg, name) ← (root.resolveDriver kind configured).run (mkLakeContext ws)
      let target := if pkg.baseName == root.baseName then name else s!"{pkg.prettyName}/{name}"
      let found (k : String) := Json.mkObj [("kind", k), ("package", pkg.prettyName), ("name", name),
        ("target", target), ("args", toJson args), builtinLint]
      if (pkg.scripts.find? name.toName).isSome then pure (found "script")
      else if (pkg.findLeanExe? name.toName).isSome then pure (found "exe")
      else if kind == "test" && (pkg.findLeanLib? name.toName).isSome then pure (found "lib")
      else
        let what := if kind == "test" then "script, executable, or library" else "script or executable"
        pure (failed "error" s!"{root.prettyName}: invalid {kind} driver: unknown {what} '{name}'")
    catch e => pure (failed (if configured.isEmpty then "none" else "error") (toString e))
  IO.FS.writeFile out row.compress

/-- Resolve a script specifier (`NAME` across the workspace, or `PACKAGE/NAME`) as stock `Lake/CLI/Main.lean` does. -/
private def parseScriptSpec (ws : Workspace) (spec : String) : IO Script :=
  match spec.splitOn "/" with
  | [scriptName] =>
    match ws.findScript? (stringToLegalOrSimpleName scriptName) with
    | some script => return script
    | none => throw <| IO.userError s!"unknown script {spec}"
  | [pkgSpec, scriptName] => do
    let pkg ←
      if pkgSpec.isEmpty then pure ws.root
      else match ws.findPackageByName? (stringToLegalOrSimpleName pkgSpec) with
        | some pkg => pure pkg
        | none => throw <| IO.userError s!"unknown package '{pkgSpec}'"
    match pkg.scripts.find? (stringToLegalOrSimpleName scriptName) with
    | some script => return script
    | none => throw <| IO.userError s!"unknown script {spec}"
  | _ => throw <| IO.userError s!"invalid script specifier '{spec}' (too many '/')"

/-- Context passed by `leap` to `script-run` so scripts that call `ws.runBuild` can validate built Leap
artifacts, check toolchain module presence under `lean.leanLibDir`, and compile native module `.o` files
on demand via Leap's direct-LLVM object cache without writing extra files to `.lake/build` during builds. -/
private structure ScriptCtx where
  leap : System.FilePath
  wsState : System.FilePath
  nativesSysroot : System.FilePath
  scriptLibDir : System.FilePath
  kit : Option System.FilePath := none
  sdkLibDir : Option System.FilePath := none
  offline : Bool := false
  deriving FromJson

private structure ScriptArtifact where
  hash : String
  path : System.FilePath
  deriving FromJson, ToJson

private structure ScriptObjReq where
  name : String
  weakLeancArgs : Array String
  leancArgs : Array String
  deriving ToJson

private def loadScriptArtifacts (ctx : ScriptCtx) (ctxPath : System.FilePath) :
    IO (Std.HashMap String ScriptArtifact) := do
  let pid ← IO.Process.getPID
  let nanos ← IO.monoNanosNow
  let outFile := ctx.wsState / s!"script-arts-{pid}-{nanos}.json"
  try
    let res ← IO.Process.output {
      cmd := ctx.leap.toString
      args := #["script-artifacts", ctxPath.toString, outFile.toString]
    }
    unless res.exitCode == 0 do
      let msg := res.stderr.trimAscii.toString
      throw <| IO.userError (if msg.isEmpty then s!"script-artifacts failed (exit {res.exitCode})" else msg)
    let raw ← IO.FS.readFile outFile
    let pairs : List (String × ScriptArtifact) ← IO.ofExcept <| do
      let j ← Json.parse raw
      let obj ← j.getObj?
      obj.toList.mapM fun (k, v) => return (k, ← fromJson? v)
    return pairs.foldl (init := {}) fun m (k, v) => m.insert k v
  finally
    try IO.FS.removeFile outFile catch _ => pure ()

private unsafe def scriptWorkspace (ws : Workspace) (ctxPath : System.FilePath) : IO Workspace := do
  let ctx : ScriptCtx ← IO.ofExcept <| (Json.parse (← IO.FS.readFile ctxPath)).bind fromJson?
  let baseInstall ← match ctx.kit with
    | some kit =>
      let wsKit ← withNativesSysroot ws kit ctx.sdkLibDir
      pure wsKit.lakeEnv.lean
    | none =>
      nativesInstall ctx.nativesSysroot
  let lean := { baseInstall with
    lean := ctx.nativesSysroot / "bin" / "lean"
    leanLibDir := ctx.scriptLibDir
  }
  let lake := { LakeInstall.ofLean lean with
    home := ctx.nativesSysroot
    lake := ctx.nativesSysroot / "bin" / "lake"
  }
  let ws := withLeapExecutables { ws with lakeEnv := { ws.lakeEnv with lean, lake, noCache := true } }
  let artsMutex ← Std.Mutex.new (none : Option (Std.HashMap String ScriptArtifact))
  let objsMutex ← Std.Mutex.new ({} : Std.HashMap String System.FilePath)
  let pendingRef ← IO.mkRef (#[] : Array ScriptObjReq)
  let getArts (refresh : Bool) : IO (Std.HashMap String ScriptArtifact) :=
    artsMutex.atomically do
      let cur ← get
      match cur with
      | some m =>
        if !refresh then return m
        let m' ← loadScriptArtifacts ctx ctxPath
        set (some m')
        return m'
      | none =>
        let m' ← loadScriptArtifacts ctx ctxPath
        set (some m')
        return m'
  let mkArts (entry : ScriptArtifact) : Lake.ModuleOutputArtifacts :=
    let art : Artifact := { descr := { hash := pureHash entry.hash, ext := "oleap" }, path := entry.path, mtime := 0 }
    { isModule := false, olean := art, ilean := art }
  let moduleArts (facet : Name) [FamilyOut FacetOut facet ModuleOutputArtifacts] (label : String) :
      ModuleFacetConfig facet :=
    mkFacetJobConfig fun mod =>
      withRegisterJob s!"{mod.name}:{label}" <| Job.async do
        let noBuild := (← getBuildContext).noBuild
        let mut arts ← getArts false
        let mut entry? := arts[mod.name.toString]?
        if entry?.isNone then
          if noBuild then
            modifyThe JobState ({· with wantsRebuild := true})
            error s!"module '{mod.name}' needs rebuilding"
          let buildArgs := if ctx.offline then #["--offline", "build", s!"+{mod.name}"] else #["build", s!"+{mod.name}"]
          let child ← IO.Process.spawn {
            cmd := lake.lake.toString
            args := buildArgs
            cwd := ws.root.dir
            env := #[
              ("LEAN_GITHASH", none),
              ("LEAP_BUILD_LANES", none),
              ("LEAP_ACTIVE_BUILD_BASE", none),
              ("LEAP_ACTIVE_BUILD_OUT", none)
            ]
          }
          let code ← child.wait
          unless code == 0 do
            error s!"building +{mod.name} failed with exit code {code}"
          arts ← getArts true
          entry? := arts[mod.name.toString]?
        let some entry := entry?
          | error s!"no built artifact for module '{mod.name}'"
        let out := mkArts entry
        newTrace s!"{mod.name}:{label}"
        addTrace (BuildTrace.ofHash out.olean.hash s!"{mod.name}:oleap")
        addLeanTrace
        return out
  let compileObj (req : ScriptObjReq) : IO System.FilePath :=
    objsMutex.atomically do
      let compiled ← get
      if let some f := compiled[req.name]? then
        return f
      let arts ← getArts false
      let queued ← pendingRef.modifyGet fun arr =>
        let (ready, waiting) := arr.partition fun item => arts.contains item.name
        (waiting, ready)
      let mut batch : Array ScriptObjReq := #[]
      let mut seen : Std.HashSet String := {}
      for item in queued.push req do
        if !compiled.contains item.name && !seen.contains item.name then
          seen := seen.insert item.name
          batch := batch.push item
      let artsJson := Json.mkObj (arts.toList.map fun (k, v) => (k, toJson v))
      let payload := Json.mkObj [("modules", toJson batch), ("artifacts", artsJson)]
      let pid ← IO.Process.getPID
      let nanos ← IO.monoNanosNow
      let reqFile := ctx.wsState / s!"script-objs-req-{pid}-{nanos}.json"
      let outFile := ctx.wsState / s!"script-objs-out-{pid}-{nanos}.json"
      try
        IO.FS.writeFile reqFile payload.compress
        let res ← IO.Process.output {
          cmd := ctx.leap.toString
          args := #["script-objects", ctxPath.toString, reqFile.toString, outFile.toString]
        }
        unless res.exitCode == 0 do
          let msg := res.stderr.trimAscii.toString
          throw <| IO.userError (if msg.isEmpty then s!"script-objects failed (exit {res.exitCode})" else msg)
        let raw ← IO.FS.readFile outFile
        let pairs : List (String × System.FilePath) ← IO.ofExcept <| do
          let j ← Json.parse raw
          let obj ← j.getObj?
          obj.toList.mapM fun (k, v) => return (k, System.FilePath.mk (← fromJson? v))
        let updated := pairs.foldl (init := compiled) fun m (k, v) => m.insert k v
        set updated
        let some f := updated[req.name]?
          | throw <| IO.userError s!"no compiled object for {req.name}"
        return f
      finally
        try IO.FS.removeFile reqFile catch _ => pure ()
        try IO.FS.removeFile outFile catch _ => pure ()
  let moduleObj (facet : Name) [FamilyOut FacetOut facet System.FilePath] (label : String) :
      ModuleFacetConfig facet :=
    mkFacetJobConfig fun mod => do
      let irJob ← mod.irArts.fetch
      let req : ScriptObjReq := {
        name := mod.name.toString
        weakLeancArgs := mod.weakLeancArgs
        leancArgs := mod.leancArgs
      }
      pendingRef.modify (·.push req)
      withRegisterJob s!"{mod.name}:{label}" <| irJob.mapM fun _ => do
        let file ← liftM (m := IO) (compileObj req)
        newTrace s!"{mod.name}:{label}"
        addTrace (← computeTrace file)
        addLeanTrace
        return file
  return ((((((((ws.addModuleFacetConfig (moduleArts Lake.Module.elabArtsFacet "elabArts"))
    |>.addModuleFacetConfig (moduleArts Lake.Module.irArtsFacet "irArts"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.oFacet "o"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.coFacet "c.o"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.oExportFacet "o.export"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.coExportFacet "c.o.export"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.oNoExportFacet "o.noexport"))
    |>.addModuleFacetConfig (moduleObj Lake.Module.coNoExportFacet "c.o.noexport"))

/-- Print all available scripts in the workspace (`lake script list` / `lake scripts`). -/
unsafe def scriptList (ws : Workspace) : IO Unit := do
  ws.packages.forM fun pkg =>
    pkg.scripts.forM fun _ script =>
      IO.println script.name

/-- Print a script's docstring (`lake script doc`). -/
unsafe def scriptDoc (ws : Workspace) (spec : String) : IO Unit := do
  let script ← parseScriptSpec ws spec
  match script.doc? with
  | some doc => IO.println doc
  | none => throw <| IO.userError s!"no documentation provided for `{script.name}`"

/-- Run a workspace script (or the root package's default scripts when `spec?` is `none`) with `args`,
exiting with the script's exit code. -/
unsafe def scriptRun (ws : Workspace) (ctxPath : System.FilePath) (spec? : Option String) (args : List String) : IO Unit := do
  let ws ← scriptWorkspace ws ctxPath
  match spec? with
  | some spec =>
    let script ← parseScriptSpec ws spec
    let code ← (script.run args).run (mkLakeContext ws)
    IO.Process.exit code.toUInt8
  | none =>
    for script in ws.root.defaultScripts do
      let code ← (script.run []).run (mkLakeContext ws)
      if code != 0 then
        IO.Process.exit code.toUInt8
    IO.Process.exit 0

/-- `leap-lake-options options TARGETS PREFIX`: the options of the modules the file TARGETS lists (`options`);
`leap-lake-options plan OUT PREFIX KEEP TARGET…`: the build plan of the Lake targets in the file OUT, with the other
packages' modules the file KEEP lists (`plan`);
`leap-lake-options executable INPUT OUT PREFIX KIT`: compile and link the checked C files of one executable;
`leap-lake-options natives LIBRARIES OUT PREFIX NATIVES-SYSROOT`: the native inputs of the libraries the file LIBRARIES
lists, built, in the file OUT (`natives`);
`leap-lake-options natives-check LIBRARIES OUT PREFIX NATIVES-SYSROOT`: read-only freshness check of LIBRARIES (`nativesCheck`);
`leap-lake-options custom-targets TARGETS PREFIX NATIVES-SYSROOT`: run custom Lake targets listed in TARGETS (`customTargets`);
`leap-lake-options stock MODULES OUT PREFIX GITHASH`: the modules the file MODULES lists whose `.olean` files are up to
date for stock Lean of GITHASH, with their paths, in the file OUT (`stock`);
`leap-lake-options stock-native MODULES OUT PREFIX GITHASH`: how Lake's build of the modules the file MODULES lists runs
their `lean` and their native work, for stock Lean of GITHASH, in the file OUT (`stockNative`);
`leap-lake-options driver KIND OUT PREFIX`: the root package's test or lint driver, in the file OUT (`driver`);
`leap-lake-options script-list PREFIX`: list all scripts in the workspace (`scriptList`);
`leap-lake-options script-doc SPEC PREFIX`: print the docstring of script SPEC (`scriptDoc`);
`leap-lake-options script-run CTX PREFIX (--default | SPEC ARG…)`: run script SPEC (or default scripts) (`scriptRun`);
`leap-lake-options update PREFIX NATIVES-SYSROOT PACKAGE…`: `lake update` of the PACKAGEs, or of all (`update`).
PREFIX is the toolchain's installation. -/
unsafe def runMain : List String → IO Unit
  | ["frontend-options"] => frontendOptions
  | ["pkg-config", out, installPath, lakefile, optsJson] => pkgConfig installPath out lakefile optsJson
  | ["options", targetList, installPath] => do options (← loadWorkspaceHere installPath) targetList
  | "meta-sources" :: out :: installPath :: keep :: nativesSysroot :: nativesOut :: specs => do
      let ws ← loadWorkspaceWithSources installPath (out ++ ".root")
      workspaceMeta ws out keep nativesSysroot nativesOut specs
  | "meta-update" :: out :: installPath :: keep :: nativesSysroot :: nativesOut :: specs => do
      let some ws ← updateForPlan installPath | return
      workspaceMeta ws out keep nativesSysroot nativesOut specs
  | "meta" :: out :: installPath :: keep :: nativesSysroot :: nativesOut :: specs => do
      workspaceMeta (← loadWorkspaceForCLI installPath) out keep nativesSysroot nativesOut specs
  | ["executable", input, out, installPath, kit] => do
      executable (← loadWorkspaceHere installPath) kit input out
  | ["natives", libraries, out, installPath, nativesSysroot] => do
      natives (← loadWorkspaceHere installPath) nativesSysroot libraries out
  | ["natives-check", libraries, out, installPath, nativesSysroot] => do
      nativesCheck (← loadWorkspaceHere installPath) nativesSysroot libraries out
  | ["pkg-natives", pkgDir, relCfg, optsJson, libraries, out, installPath, nativesSysroot] => do
      natives (← loadStandaloneWorkspace installPath pkgDir relCfg optsJson) nativesSysroot libraries out
  | ["pkg-natives-check", pkgDir, relCfg, optsJson, libraries, out, installPath, nativesSysroot] => do
      nativesCheck (← loadStandaloneWorkspace installPath pkgDir relCfg optsJson) nativesSysroot libraries out
  | ["custom-targets", targetsFile, installPath, nativesSysroot] => do
      customTargets (← loadWorkspaceHere installPath) nativesSysroot targetsFile
  | ["stock", modules, out, installPath, githash] => do stock (← loadWorkspaceHere installPath) modules out githash
  | ["stock-native", modules, out, installPath, githash] => do
      stockNative (← loadWorkspaceHere installPath) modules out githash
  | ["driver", kind, out, installPath] => do driver (← loadWorkspaceHere installPath) kind out
  | ["script-list", installPath] => do scriptList (← loadWorkspaceForCLI installPath)
  | ["script-doc", spec, installPath] => do scriptDoc (← loadWorkspaceForCLI installPath) spec
  | ["script-run", ctxPath, installPath, "--default"] => do
      scriptRun (← loadWorkspaceForCLI installPath) ctxPath none []
  | "script-run" :: ctxPath :: installPath :: spec :: args => do
      scriptRun (← loadWorkspaceForCLI installPath) ctxPath (some spec) args
  | ["fetch-source", installPath, name] => fetchSource installPath name
  | "update" :: installPath :: nativesSysroot :: packages => do update installPath nativesSysroot packages
  | ["finish-update", installPath, nativesSysroot] => do finishUpdate installPath nativesSysroot
  | _ => throw <| IO.userError <|
      "expected `options TARGETS PREFIX`, `plan OUT PREFIX KEEP TARGET…`, `natives LIBRARIES OUT PREFIX NATIVES-SYSROOT`, " ++
      "`custom-targets TARGETS PREFIX NATIVES-SYSROOT`, `stock MODULES OUT PREFIX GITHASH`, " ++
      "`stock-native MODULES OUT PREFIX GITHASH`, `driver KIND OUT PREFIX`, " ++
      "`script-list PREFIX`, `script-doc SPEC PREFIX`, `script-run CTX PREFIX (--default | SPEC ARG…)`, " ++
      "`fetch-source PREFIX NAME`, `update PREFIX NATIVES-SYSROOT PACKAGE…` or `finish-update PREFIX NATIVES-SYSROOT`"

end Leap.LakeOptions

unsafe def main (args : List String) : IO Unit :=
  Leap.LakeOptions.runMain args
