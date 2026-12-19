module

public import LeapRefinement.Host.PagesRelCoarse
meta import LeapRefinement.Host.DerivePagesRel

/-!
# Core `Body.RelOK` proofs for the Twin evaluator and worker closures

Derives `Body.RelOK (A_coarse P) (R_coarse P) _` for the shared Twin evaluator mutual group
(`Engine.scoped_whnf.members` and all 147 member arms), `recheck_run`, `workerRunCursor`,
`workerRunShared`, and `Work.run`, all within the 20,000-heartbeat budget.
-/

@[expose] public section
namespace Leap.Host.PagesRel

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.recheck_run 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.recheck_run

derive_pages_rel_deps Leap.Host.Twin.Body.PureSource.workerRunCursor 40
derive_pages_rel Leap.Host.Twin.Body.PureSource.workerRunCursor

derive_pages_rel_deps Leap.Host.Twin.Body.PureSource.workerRunShared 40
derive_pages_rel Leap.Host.Twin.Body.PureSource.workerRunShared

derive_pages_rel_deps Leap.Host.Twin.Body.Kernel.parse.Work.run 40
derive_pages_rel Leap.Host.Twin.Body.Kernel.parse.Work.run

end Leap.Host.PagesRel
