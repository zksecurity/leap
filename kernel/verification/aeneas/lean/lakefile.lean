import Lake
open Lake DSL System

require aeneas from git "https://github.com/zksecurity/aeneas-pp" @ "03c159c3d4c1269a5654d4fc290604a59b5a9563" / "backends/lean"
require «con-leche» from git "https://github.com/leanprover/con-leche" @ "e3fd221f1e43826653e210ff725fb2cc3e0d93f0"

package «kernel» {}

@[default_target] lean_lib Kernel

/-- The source of `Proof/Audit/Modules.lean`, the axiom audit's import list: `Proof` and every module under `Proof/`
outside `Proof/Audit/`, sorted. -/
def auditModulesSource (root : FilePath) : IO String := do
  let mut modules := #[]
  for file in ← (root / "Proof").walkDir do
    unless file.extension == some "lean" do continue
    let some relative := (file.withExtension "").toString.dropPrefix? (root.toString ++ "/") | continue
    let components := relative.toString.splitOn "/"
    unless components.take 2 == ["Proof", "Audit"] do
      modules := modules.push (".".intercalate components)
  let imports := (#["Proof"] ++ modules.qsort (· < ·)).toList.map ("import " ++ ·)
  return "\n".intercalate imports ++ "\n\n/-! The modules the axiom audit inspects, written by the lakefile's \
    `auditModules` target: `Proof` and every module under `Proof/` outside `Proof/Audit/`. -/\n"

/-- Keeps `Proof/Audit/Modules.lean` complete. Lake reads imports before running targets, so a stale list is rewritten
and the build fails; the next build audits the new list. -/
target auditModules pkg : Unit := do
  let file := pkg.dir / "Proof" / "Audit" / "Modules.lean"
  let source ← auditModulesSource pkg.dir
  let current ← IO.FS.readFile file |>.toBaseIO
  unless current.toOption == some source do
    IO.FS.writeFile file source
    error "Proof/Audit/Modules.lean did not list every module under Proof/; it was rewritten, build again"
  return .nil

/-- The correctness proof outside its axiom audit: `Proof` and the modules under `Proof/` outside `Proof/Audit/`. -/
@[default_target] lean_lib Proof where
  globs := #[.one `Proof, .one `Proof.ConLeche, .one `Proof.CoreBlock, .one `Proof.Fixpoint, .one `Proof.Levels,
    .one `Proof.MutualFixpoint, .one `Proof.Telescope, .one `Proof.Terms, .submodules `Proof.Core,
    .submodules `Proof.Inductive, .submodules `Proof.Levels, .submodules `Proof.Native, .submodules `Proof.Nbe,
    .submodules `Proof.Reader, .submodules `Proof.Spec, .submodules `Proof.Terms]

/-- The axiom audit of every module under `Proof/`, whose import list `auditModules` keeps complete. -/
@[default_target] lean_lib ProofAudit where
  globs := #[.submodules `Proof.Audit]
  needs := #[auditModules]
