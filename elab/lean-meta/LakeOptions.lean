import Lean
import Lake.Load.Workspace
-- `Lake`, which a `lakefile.lean` imports: the program's images are the ones the lakefile's environment finds its
-- imports' entries in, and Lake's DSL elaborators are builtin (`builtin_command_elab`), linked and initialized here.
import Lake

open Lean Lake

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
  return { lakeEnv, wsDir := ← IO.currentDir }

/-- `x` with the workspace directory `wsDir` locked: Lake writes the manifest while it loads or updates the workspace,
which concurrent resolvers must not read half written. -/
def withWorkspaceLock (wsDir : System.FilePath) (x : IO α) : IO α := do
  let dir ← IO.FS.Handle.mk wsDir .read
  dir.lock
  try x finally dir.unlock

/-- The workspace in the current directory as Lake loads it, with the toolchain installed at `installPath`. -/
unsafe def loadWorkspaceHere (installPath : String) : IO Workspace := do
  let config ← loadConfigHere installPath
  let (ws?, log) ← withWorkspaceLock config.wsDir (Lake.loadWorkspace config).run?
  let some ws := ws? | throw <| IO.userError s!"could not load Lake workspace {config.wsDir}: {log}"
  return ws

/-- `lake update PACKAGE…` in the current directory, with the toolchain installed at `installPath`: Lake's
`updateManifest`, which resolves the root's dependencies (all, or `packages` and what they require), materializes them,
writes the manifest and runs the packages' post-update hooks, its log printed as Lake prints it. Exits 1 when it fails. -/
unsafe def update (installPath : String) (packages : List String) : IO Unit := do
  let config ← loadConfigHere installPath
  let toUpdate := packages.foldl (·.insert <| stringToLegalOrSimpleName ·) {}
  let some _ ← withWorkspaceLock config.wsDir (updateManifest config toUpdate).toBaseIO | IO.Process.exit 1

/-- A module's effective options in the workspace Lake builds it in, each with whether the frontend declares it. -/
def settingsJ (frontend : OptionDecls) (mod : Lake.Module) : Json :=
  Json.arr <| mod.leanOptions.values.toArray.map fun (key, value) => Json.mkObj [
    ("name", key.toString), ("value", toJson value),
    ("frontend", frontend.contains (key.replacePrefix `weak .anonymous))]

/-- Each build target's effective options in the same workspace Lake uses to build it, and whether Lake precompiles
it: the modules listed in the file `targets`. -/
unsafe def options (ws : Workspace) (targets : String) : IO Unit := do
  let frontend ← getOptionDecls
  let mut rows := #[]
  for name in ← IO.FS.lines targets do
    let some mod := ws.findTargetModule? name.toName |
      throw <| IO.userError s!"module {name} has no Lake target in {ws.dir}"
    rows := rows.push (name, Json.mkObj [
      ("settings", settingsJ frontend mod),
      ("package", toJson mod.pkg.id?),
      -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
      ("precompile", toJson mod.shouldPrecompile)])
  IO.println (Json.mkObj rows.toList).compress

/-- Resolve one target name within package `pkg` (executable, library, custom target, or module). -/
def resolveTargetInPkg (pkg : Package) (spec : String) (name : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let row (mods : Array Lake.Module) (exe : Json) :=
    (Json.mkObj [("target", name.toString), ("modules", toJson (mods.map (·.name))), ("exe", exe)], mods)
  if let some exe := pkg.findLeanExe? name then
    return (#[row #[exe.root] (Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString)])], #[])
  if let some lib := pkg.findLeanLib? name then
    return (#[row (← lib.getModuleArray) Json.null], #[])
  if let some decl := pkg.findTargetDecl? name then
    if decl.kind.isAnonymous then
      return (#[row #[] Json.null], #[(pkg.baseName, decl.name)])
  if let some mod := pkg.findTargetModule? name then
    return (#[row #[mod] Json.null], #[])
  throw <| IO.userError s!"unknown target `{spec}` in {pkg.dir}"

/-- Resolve a package's default targets. -/
def resolvePkgDefaults (pkg : Package) : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let mut rows := #[]
  let mut custom := #[]
  for name in pkg.defaultTargets do
    let (r, c) ← resolveTargetInPkg pkg name.toString name
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Resolve a package specifier (`""` means root package). -/
def resolvePkgSpec (ws : Workspace) (pkgSpec : String) : IO Package := do
  if pkgSpec.isEmpty then
    return ws.root
  let name := stringToLegalOrSimpleName pkgSpec
  if let some pkg := ws.findPackageByName? name then
    return pkg
  throw <| IO.userError s!"unknown package `{pkgSpec}` in {ws.dir}"

/-- Resolve a target name across the workspace (exe, lib, custom target, package defaults, or module). -/
def resolveTargetInWs (ws : Workspace) (spec : String) (name : Name)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let row (mods : Array Lake.Module) (exe : Json) :=
    (Json.mkObj [("target", name.toString), ("modules", toJson (mods.map (·.name))), ("exe", exe)], mods)
  if let some exe := ws.findLeanExe? name then
    return (#[row #[exe.root] (Json.mkObj [("root", toJson exe.root.name), ("file", toJson exe.file.toString)])], #[])
  if let some lib := ws.findLeanLib? name then
    return (#[row (← lib.getModuleArray) Json.null], #[])
  if let some ⟨pkg, decl⟩ := ws.findTargetDecl? name then
    if decl.kind.isAnonymous then
      return (#[row #[] Json.null], #[(pkg.baseName, decl.name)])
  if let some pkg := ws.findPackageByName? name then
    return (← resolvePkgDefaults pkg)
  if let some mod := ws.findTargetModule? name then
    return (#[row #[mod] Json.null], #[])
  throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- Resolve one CLI target spec following `Lake/CLI/Build.lean` (`+Mod`, `.lean` file paths, `@pkg[/target]`,
`pkg/target`, executables, libraries, custom targets, packages, or modules). -/
def resolveSpec (ws : Workspace) (spec : String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  let modRow (mod : Lake.Module) :=
    (#[((Json.mkObj [("target", mod.name.toString), ("modules", toJson #[mod.name]), ("exe", Json.null)]), #[mod])], #[])
  if spec.startsWith "+" then
    let modName := (spec.drop 1).toString.toName
    if let some mod := ws.findTargetModule? modName then
      return modRow mod
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  if spec.startsWith "@" then
    let rest := (spec.drop 1).toString
    match rest.splitOn "/" with
    | [pkgSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      return (← resolvePkgDefaults pkg)
    | [pkgSpec, targetSpec] =>
      let pkg ← resolvePkgSpec ws pkgSpec
      if targetSpec.isEmpty then
        return (← resolvePkgDefaults pkg)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return modRow mod
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg pkg spec (stringToLegalOrSimpleName targetSpec))
    | _ =>
      throw <| IO.userError s!"invalid target spec `{spec}`"
  -- Existing file path (e.g. `Main.lean`, `src/Foo/Bar.lean`, `/abs/path/Foo.lean`).
  if let some path ← resolvePath? spec then
    if !(← path.isDir) then
      if let some mod := ws.findModuleBySrc? path then
        return modRow mod
  -- `pkg/target` form when not a file path.
  match spec.splitOn "/" with
  | [pkgSpec, targetSpec] =>
    if let some pkg := (if pkgSpec.isEmpty then some ws.root else ws.findPackageByName? (stringToLegalOrSimpleName pkgSpec)) then
      if targetSpec.isEmpty then
        return (← resolvePkgDefaults pkg)
      if targetSpec.startsWith "+" then
        let modName := (targetSpec.drop 1).toString.toName
        if let some mod := pkg.findTargetModule? modName then
          return modRow mod
        throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
      return (← resolveTargetInPkg pkg spec (stringToLegalOrSimpleName targetSpec))
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"
  | [_] =>
    return (← resolveTargetInWs ws spec (stringToLegalOrSimpleName spec))
  | _ =>
    throw <| IO.userError s!"unknown target `{spec}` in {ws.dir}"

/-- The Lake targets `specs` (the root package's default targets when there are none), as `lake build` resolves a
target spec: an executable (its root module, and its file), a library (its modules: roots and globs), a custom Lake
`target`, a `.lean` source file path, or a module. -/
def resolveTargets (ws : Workspace) (specs : List String)
    : IO (Array (Json × Array Lake.Module) × Array (Name × Name)) := do
  if specs.isEmpty then
    return (← resolvePkgDefaults ws.root)
  let mut rows := #[]
  let mut custom := #[]
  for spec in specs do
    let (r, c) ← resolveSpec ws spec
    rows := rows ++ r
    custom := custom ++ c
  return (rows, custom)

/-- Whether building library `lib` takes more than its modules: targets it needs first (`needs`, `extraDepTargets`,
its package's) or what its modules' native code links (`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s). -/
def hasNatives (lib : LeanLib) : Bool :=
  !lib.config.needs.isEmpty || !lib.extraDepTargets.isEmpty || !lib.pkg.extraDepTargets.isEmpty ||
    !lib.moreLinkObjs.isEmpty || !lib.moreLinkLibs.isEmpty || !lib.pkg.externLibs.isEmpty

/-- The build plan's rows of `mod` and the workspace modules it imports, directly or not, that `done` lacks, in
import order: each module's name, source file, package, header as Lake's build reads it (`Lean.parseImports'`: whether
it is a module of the module system and its imports, those of the toolchain included), Lake-level warnings (such as
importing a `requiresModuleSystem` package without `module`), and options. A module is in `done` once its row is in
`rows`; `visiting` holds those whose imports are being visited, an import cycle. -/
partial def visit (ws : Workspace) (frontend : OptionDecls) (mod : Lake.Module)
    (visiting : NameSet) : StateT (NameSet × Array Json) IO Unit := do
  if (← get).1.contains mod.name then return
  if visiting.contains mod.name then
    throw <| IO.userError s!"import cycle at {mod.name}"
  let header ← Lean.parseImports' (← IO.FS.readFile mod.leanFile) mod.leanFile.toString
  let mut warnings : Array String := #[]
  for imp in header.imports do
    if let some dep := ws.findModule? imp.module then
      if !header.isModule && !mod.allowNonModules && dep.requiresModuleSystem then
        let msg :=
          if mod.pkg.keyName == dep.pkg.keyName then
            s!"warning: {mod.relLeanFile}: missing `module` header as required by the `requiresModuleSystem` option"
          else
            s!"warning: {mod.relLeanFile}: imports `{imp.module}` from package `{dep.pkg.prettyName}`, which is designed for use with the module system; consider adding `module` to the start of this file"
        warnings := warnings.push msg
      visit ws frontend dep (visiting.insert mod.name)
  let file ← IO.FS.realPath mod.leanFile
  modify fun (done, rows) => (done.insert mod.name, rows.push <| Json.mkObj [
    ("name", toJson mod.name), ("file", toJson file.toString), ("package", toJson mod.pkg.id?),
    ("module", toJson header.isModule), ("imports", toJson header.imports),
    ("settings", settingsJ frontend mod),
    -- Lake compiles and loads the module natively (`precompileModules` on its library or package).
    ("precompile", toJson mod.shouldPrecompile),
    ("warnings", toJson warnings)])

/-- The modules of the root package's libraries and its executables' roots: every module a target of it can take. -/
def rootModules (ws : Workspace) : IO (Array Lake.Module) := do
  let mut mods := ws.root.leanExes.map (·.root)
  for lib in ws.root.leanLibs do
    mods := mods ++ (← try lib.getModuleArray catch _ => pure #[])
  return mods

/-- The modules of other packages that a module of the root package imports, directly or not (a module whose header
does not parse adds nothing). -/
def rootImports (ws : Workspace) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut out : NameSet := {}
  let mut todo := (← rootModules ws).toList
  while true do
    let mod :: rest := todo | break
    todo := rest
    if seen.contains mod.name then continue
    seen := seen.insert mod.name
    unless mod.pkg.baseName == ws.root.baseName do out := out.insert mod.name
    let header ← try some <$> Lean.parseImports' (← IO.FS.readFile mod.leanFile) mod.leanFile.toString catch _ => pure none
    for imp in header.map (·.imports) |>.getD #[] do
      if let some dep := ws.findModule? imp.module then
        unless seen.contains dep.name do todo := dep :: todo
  return out

/-- The build plan of the Lake targets `specs` (`resolveTargets`), written to the file `out`: the root package, the
targets' rows, the rows of their modules and of the workspace modules those import, directly or not, in import order
(`visit`), then those of the other packages' modules the file `keep` lists, a name a line, that a module of the root
package still imports (`rootImports`: the modules of other packages earlier plans of the workspace took, so that the
workspace's own modules, which build over the set of the plan's modules of other packages, keep it when the targets
change, and lose those no module imports any more); `natives`: the
libraries of the planned modules that take more than them (`hasNatives`), with their modules; and `customTargets`:
custom Lake `target` declarations requested directly. A missing `keep` lists nothing. -/
unsafe def plan (ws : Workspace) (out keep : System.FilePath) (specs : List String) : IO Unit := do
  let frontend ← getOptionDecls
  let (targets, custom) ← resolveTargets ws specs
  let kept ← if (← keep.pathExists) then IO.FS.lines keep else pure #[]
  let imported ← if kept.isEmpty then pure {} else rootImports ws
  let visitAll : StateT (NameSet × Array Json) IO Unit := do
    for (_, mods) in targets do
      for mod in mods do
        visit ws frontend mod {}
    for name in kept do
      let some mod := ws.findModule? name.toName | continue
      unless mod.pkg.baseName == ws.root.baseName || !imported.contains mod.name do
        try visit ws frontend mod {} catch _ => pure ()
  let (_, done, rows) ← visitAll.run ({}, #[])
  -- The environment Lake runs the workspace's programs in (`lake exe`, `lake env`): each variable set, or unset.
  let env := ws.augmentedEnvVars.map fun (name, value) => Json.arr #[toJson name, toJson value]
  -- The planned modules' libraries that take more than their modules (`hasNatives`), with those modules.
  let mut libs : Array (LeanLib × Array Name) := #[]
  for name in done.toList do
    let some mod := ws.findModule? name | continue
    unless hasNatives mod.lib do continue
    match libs.findIdx? fun (lib, _) => lib.pkg.baseName == mod.pkg.baseName && lib.name == mod.lib.name with
    | some i => libs := libs.modify i fun (lib, mods) => (lib, mods.push name)
    | none => libs := libs.push (mod.lib, #[name])
  let natives := libs.map fun (lib, mods) => Json.mkObj [("package", toJson lib.pkg.baseName),
    ("library", toJson lib.name), ("modules", toJson mods)]
  let customTargets := custom.map fun (pkg, target) => Json.mkObj [("package", toJson pkg), ("target", toJson target)]
  IO.FS.writeFile out (Json.mkObj [("root", toJson ws.root.id?), ("targets", Json.arr (targets.map (·.1))),
    ("modules", Json.arr rows), ("env", Json.arr env), ("natives", Json.arr natives),
    ("customTargets", Json.arr customTargets)]).compress

/-- Build custom Lake `target` declarations listed in `targetsFile` (one `PACKAGE TARGET` line each). -/
unsafe def customTargets (ws : Workspace) (targetsFile : System.FilePath) : IO Unit := do
  let specs ← (← IO.FS.lines targetsFile).mapM fun line => do
    let [pkg, target] := line.splitOn " " | throw <| IO.userError s!"{targetsFile}: a line is a package and a target"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some decl := p.findTargetDecl? target.toName | throw <| IO.userError s!"no target {target} in package {pkg}"
    unless decl.kind.isAnonymous do
      throw <| IO.userError s!"{target} in package {pkg} is not a custom target"
    return (p, decl.name)
  let _ ← ws.runBuild do
    let jobs ← specs.mapM fun (pkg, name) => withCurrPackage pkg do
      return (← (pkg.target name).fetch).toOpaque
    return Job.mixArray jobs

/-- The libraries the file `libraries` lists, a line `PACKAGE LIBRARY` each: each one's extra dependency targets built
(its `extraDep` facet: `needs`, `extraDepTargets`, its package's), and what its precompiled modules' native code links
(`moreLinkObjs`, `moreLinkLibs`, its package's `extern_lib`s as static libraries) built, by Lake's build of the
workspace; written to the file `out`, a row per library: its package and name, `objects` and `libraries`. -/
unsafe def natives (ws : Workspace) (libraries out : System.FilePath) : IO Unit := do
  let libs ← (← IO.FS.lines libraries).mapM fun line => do
    let [pkg, lib] := line.splitOn " " | throw <| IO.userError s!"{libraries}: a line is a package and a library"
    let some p := ws.packages.find? (·.baseName.toString == pkg) | throw <| IO.userError s!"no package {pkg} in {ws.dir}"
    let some l := p.leanLibs.find? (·.name.toString == lib) | throw <| IO.userError s!"no library {lib} in package {pkg}"
    return l
  let rows ← ws.runBuild do
    -- Each in its package, as Lake's own build of the library: its targets' inputs are that package's.
    let jobs ← libs.mapM fun lib => withCurrPackage lib.pkg do
      let dep ← lib.extraDep.fetch
      let objs ← lib.moreLinkObjs.mapM (·.fetchIn lib.pkg)
      let externs ← lib.pkg.externLibs.mapM (·.static.fetch)
      let dynlibs ← lib.moreLinkLibs.mapM (·.fetchIn lib.pkg)
      let objs := Job.collectArray (objs ++ externs) "natives:objects"
      let dynlibs := Job.collectArray dynlibs "natives:libraries"
      let job ← dep.bindM (sync := true) fun _ => objs.bindM (sync := true) fun (os : Array System.FilePath) =>
        dynlibs.mapM (sync := true) fun (ls : Array Lake.Dynlib) =>
          pure <| Json.mkObj [("package", toJson lib.pkg.baseName), ("library", toJson lib.name),
            ("objects", toJson (os.map (·.toString))), ("libraries", toJson (ls.map (·.path.toString)))]
      return job
    return Job.collectArray jobs "natives"
  IO.FS.writeFile out (Json.arr rows).compress

/-- `x` with the jobs it starts kept from the build's monitor, which would count an out-of-date module's job as the
build's failure. -/
def unmonitored (x : FetchM α) : FetchM α := .ofFn fun fetch pkg? stack store ctx log => do
  x.toFn fetch pkg? stack store { ctx with registeredJobs := ← mkJobQueue } log

/-- The modules the file `modules` lists whose `.olean` files Lake's build would take as they are: its no-build check of
each module's artifacts against its source, its imports' artifacts, its options and the toolchain, whose githash is
`githash` (stock Lean's, which the traces of stock's builds hold; the workspace is loaded under this program's, so that
its configuration caches are its own). Written to the file `out`: a JSON object, by module, of its `.olean`'s path. -/
unsafe def stock (ws : Workspace) (modules out : System.FilePath) (githash : String) : IO Unit := do
  let ws := { ws with lakeEnv := { ws.lakeEnv with githashOverride := githash } }
  let mods := (← IO.FS.lines modules).filterMap (ws.findModule? ·.toName)
  let rows ← ws.runBuild (cfg := { noBuild := true, verbosity := .quiet }) do
    let jobs ← mods.mapM fun mod => unmonitored do return (← mod.leanArts.fetch).mapResult (sync := true) fun
      | .ok _ s => .ok (some (mod.name.toString, mod.oleanFile.toString)) { s with log := {} }
      -- Out of date, or an import is: Lake would build it.
      | .error _ s => .ok none { s with log := {}, wantsRebuild := false }
    return Job.collectArray jobs "stock"
  IO.FS.writeFile out (Json.mkObj (rows.toList.filterMap id |>.map fun (m, f) => (m, toJson f))).compress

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

/-- Run the script `name` of package `pkg` with the arguments `args`, as `lake test` and `lake lint` run a script
driver (`Script.run`): the process exits with its exit code. -/
unsafe def script (ws : Workspace) (pkg name : String) (args : List String) : IO Unit := do
  let some p := ws.findPackageByName? pkg.toName | throw <| IO.userError s!"unknown package '{pkg}'"
  let some s := p.scripts.find? name.toName | throw <| IO.userError s!"{p.prettyName}: unknown script '{name}'"
  let code ← (s.run args).run (mkLakeContext ws)
  IO.Process.exit code.toUInt8

/-- `leap-lake-options options TARGETS PREFIX`: the options of the modules the file TARGETS lists (`options`);
`leap-lake-options plan OUT PREFIX KEEP TARGET…`: the build plan of the Lake targets in the file OUT, with the other
packages' modules the file KEEP lists (`plan`);
`leap-lake-options natives LIBRARIES OUT PREFIX`: the native inputs of the libraries the file LIBRARIES lists, built,
in the file OUT (`natives`);
`leap-lake-options custom-targets TARGETS PREFIX`: run custom Lake targets listed in TARGETS (`customTargets`);
`leap-lake-options stock MODULES OUT PREFIX GITHASH`: the modules the file MODULES lists whose `.olean` files are up to
date for stock Lean of GITHASH, with their paths, in the file OUT (`stock`);
`leap-lake-options driver KIND OUT PREFIX`: the root package's test or lint driver, in the file OUT (`driver`);
`leap-lake-options script PACKAGE NAME PREFIX ARG…`: package PACKAGE's script NAME run with the ARGs (`script`);
`leap-lake-options update PREFIX PACKAGE…`: `lake update` of the PACKAGEs, or of all (`update`). PREFIX is the
toolchain's installation. -/
unsafe def main : List String → IO Unit
  | ["options", targetList, installPath] => do options (← loadWorkspaceHere installPath) targetList
  | "plan" :: out :: installPath :: keep :: specs => do plan (← loadWorkspaceHere installPath) out keep specs
  | ["natives", libraries, out, installPath] => do natives (← loadWorkspaceHere installPath) libraries out
  | ["custom-targets", targetsFile, installPath] => do customTargets (← loadWorkspaceHere installPath) targetsFile
  | ["stock", modules, out, installPath, githash] => do stock (← loadWorkspaceHere installPath) modules out githash
  | ["driver", kind, out, installPath] => do driver (← loadWorkspaceHere installPath) kind out
  | "script" :: pkg :: name :: installPath :: args => do script (← loadWorkspaceHere installPath) pkg name args
  | "update" :: installPath :: packages => do update installPath packages
  | _ => throw <| IO.userError <|
      "expected `options TARGETS PREFIX`, `plan OUT PREFIX KEEP TARGET…`, `natives LIBRARIES OUT PREFIX`, " ++
      "`custom-targets TARGETS PREFIX`, `stock MODULES OUT PREFIX GITHASH`, `driver KIND OUT PREFIX`, " ++
      "`script PACKAGE NAME PREFIX ARG…` or `update PREFIX PACKAGE…`"
