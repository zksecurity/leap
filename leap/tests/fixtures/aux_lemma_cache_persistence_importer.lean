import CompPoly.Bivariate.Bytes

open Lean Meta Elab Command

-- Verify that importers observe the exact reconciled `.sync` extension entries exported by
-- `CompPoly.Bivariate.Bytes` (`Section::Entries`), matching stock Lean 4.36:
--   * §22: cleared `nativeEarly.aux_congr_ext` absent
--   * §22b: replaced `replaceMapA` absent, `replaceMapB` present
--   * §22c: `.local`-only `replaceMapLocalOnly` and `replaceMapLocalFwd` absent, `replaceMapB` preserved
--   * §24: nested async-proof `checkedOnlyTacReplay.aux_congr_tac` present in `congrKindsExt`,
--          non-prefix `nativeEarly.aux_congr_tac` absent in `congrKindsExt` and tagged in `backwardDefeqAttr`
run_cmd liftTermElabM do
  let env ← getEnv
  if (congrKindsExt.find? env `nativeEarly.aux_congr_ext).isSome then
    throwError "importer: expected cleared nativeEarly.aux_congr_ext absent in congrKindsExt"
  if (congrKindsExt.find? env ``replaceMapA).isSome then
    throwError "importer: expected replaced replaceMapA absent in congrKindsExt"
  unless (congrKindsExt.find? env ``replaceMapB).isSome do
    throwError "importer: expected replaceMapB present in congrKindsExt"
  if (congrKindsExt.find? env ``replaceMapLocalOnly).isSome then
    throwError "importer: expected .local-only replaceMapLocalOnly absent in congrKindsExt"
  if (congrKindsExt.find? env ``replaceMapLocalFwd).isSome then
    throwError "importer: expected .local-only replaceMapLocalFwd absent in congrKindsExt"
  unless (congrKindsExt.find? env `checkedOnlyTacReplay.aux_congr_tac).isSome do
    throwError "importer: expected checkedOnlyTacReplay.aux_congr_tac present in congrKindsExt"
  if (congrKindsExt.find? env `nativeEarly.aux_congr_tac).isSome then
    throwError "importer: expected non-prefix nativeEarly.aux_congr_tac absent in congrKindsExt"
  unless backwardDefeqAttr.hasTag env `nativeEarly.aux_congr_tac do
    throwError "importer: expected nativeEarly.aux_congr_tac tagged in backwardDefeqAttr"
  logInfo "aux_lemma_cache_persistence_importer ok"
