module

public import LeapRefinement.Host.JobPred
public import LeapRefinement.Host.Twin.Bodies
meta import LeapRefinement.Host.DerivePagesRel

@[expose] public section

derive_jobs Leap.Host.Twin.Body.Kernel.parse.artifact.Input.begin_module_artifact
derive_jobs Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.commit_module_artifact
derive_jobs Leap.Host.Twin.Body.Kernel.parse.artifact.io.Input.import_module_artifact
