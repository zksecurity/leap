module

public import LeapRefinement.Host.TwinPagesRelCore
public import LeapRefinement.Host.Twin.Program
meta import LeapRefinement.Host.DerivePagesRel

/-!
# `Body.RelOK` proofs for all Session and M6 Twin entry bodies

Derives `Body.RelOK (A_coarse P) (R_coarse P) _` for all 24 Session `Twin.Body.*` entries and all
12 M6 `Twin.Body.*` entries on top of `TwinPagesRelCore`, with zero hardcoded monomorphization
hashes and within the 20,000-heartbeat budget.
-/

@[expose] public section
namespace Leap.Host.PagesRel

/-! ### Session entries (24 Twin bodies) -/

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.new 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.new

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.str_name 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.str_name

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.num_name 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.num_name

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.level 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.level

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.node 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.node

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.declaration.Input.declare 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.declaration.Input.declare

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.flush 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.flush 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.flush

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.transaction.Input.checkpoint

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.transaction.Input.commit_checkpoint

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.transaction.Input.rollback

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.query.Input.whnf_under

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.query.Input.infer_under

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.query.Input.is_def_eq_under

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.get_decl 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.get_decl

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.name_key 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.name_key

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.name_text 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.name_text

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.get_level 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.get_level

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.get_node 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.get_node

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.visible_constant

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.declared 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.declared

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.repeated

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.declaration_name

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.display_name

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.release_checking_memory

/-! ### M6 entries (12 Twin bodies) -/

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Input.new_root 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Input.new_root

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.name_native_module

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.views.Input.enter_root_view 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.views.Input.enter_root_view

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.artifact.Input.rollback_module_artifact

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.snapshot.write_bootstrap

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.snapshot.load_bootstrap_mapped_root

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.snapshot.thaw.freeze

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw' 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.snapshot.thaw.thaw'

derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.checkers.pool

/-! ### Uniform wrappers for worker/catch closures -/

open Aeneas Aeneas.Std Result Kernel Leap.Host Leap.Host.Occurrence Leap.Statement

theorem workRun_relOK (P : PagesPred) (w : parse.Work) (hw : WorkOK P w) :
    Body.RelOK (A_coarse P) (R_coarse P) (fun r => WorkerValueOK P r.1)
      (Leap.Host.Twin.Body.Kernel.parse.Work.run w) :=
  Leap.Host.PagesRel.Body.Kernel.parse.Work.run P w hw

theorem catchWorkerCursor_relOK (P : PagesPred)
    (s : parse.WorkerState parse.Cursor) (o : parse.Progress) (hs : WorkerStateOK P s) :
    Body.RelOK (A_coarse P) (R_coarse P) (fun r => CatchOkValOK P .workerCursor r.1)
      (Leap.Host.Twin.Body.PureSource.workerRunCursor s o) :=
  Leap.Host.PagesRel.Body.PureSource.workerRunCursor P s hs o

theorem catchWorkerShared_relOK (P : PagesPred)
    (s : parse.WorkerState parse.Shared) (o : parse.Progress) (hs : WorkerStateOK P s) :
    Body.RelOK (A_coarse P) (R_coarse P) (fun r => CatchOkValOK P .workerShared r.1)
      (Leap.Host.Twin.Body.PureSource.workerRunShared s o) :=
  Leap.Host.PagesRel.Body.PureSource.workerRunShared P s hs o

theorem catchRecheck_relOK (P : PagesPred)
    (s : parse.RecheckState) (o : parse.Progress) (hs : RecheckStateOK P s) :
    Body.RelOK (A_coarse P) (R_coarse P) (fun r => CatchOkValOK P .recheck r.1)
      (Leap.Host.Twin.Body.Kernel.parse.recheck_run s o) :=
  Leap.Host.PagesRel.Body.Kernel.parse.recheck_run P s hs o

end Leap.Host.PagesRel
