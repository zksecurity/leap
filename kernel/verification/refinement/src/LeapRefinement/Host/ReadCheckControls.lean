module

public import LeapRefinement.Host.Generated.Rules
meta import LeapRefinement.Host.ReadCheck
meta import LeapRefinement.Host.Refused

/-!
# Controls of the one-read-per-site checks

Each `fails_closed` command elaborates a construction that drops, merges or reuses a site read, a stand-in the
kernel could unfold, or a read of a site outside a host instance's, and requires it to fail with the named error. The
positive cases beside them pass.
-/

noncomputable section
open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated Leap.Host.Occurrence

namespace Leap.Host.ReadCheck.Controls

/-- The equation that merges two capacity reads at one receiver into one. -/
theorem merge {T : Type} (x : alloc.vec.Vec T) (f : Std.Usize → Std.Usize → Result Unit) :
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b) =
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a => f a a) := by
  simp [alloc.vec.Vec.capacity.eq_source, alloc.vec.Vec.capacity.source]

/-- The equation that makes the second of two capacity reads unused. -/
theorem reuse {T : Type} (x : alloc.vec.Vec T) (f : Std.Usize → Std.Usize → Result Unit) :
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b) =
    (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun _ => f a a) := by
  simp [alloc.vec.Vec.capacity.eq_source, alloc.vec.Vec.capacity.source]

-- A `lift` cannot drop the read of a sealed model stand-in.
fails_closed "ype mismatch"
example {T : Type} (v : alloc.vec.Vec T) (g : Std.Usize → Result Unit) :
    BodyImplementation Generated.sourceCall (alloc.vec.Vec.capacity alloc.alloc.Global v >>= g) :=
  BodyImplementation.lift (g (alloc.vec.Vec.len v))

-- A `lift` cannot drop the read of a sealed generated stand-in.
fails_closed "ype mismatch"
example {T : Type} (guard : std.sync.poison.mutex.MutexGuard (storage.page_cache.Residents T)) :
    BodyImplementation Generated.sourceCall (storage.page_cache.unlock guard) :=
  BodyImplementation.lift (ok ())

-- Two reads at equal arguments merged into one.
fails_closed "of_eq with the equation"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.of_eq (merge x f)
    (BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a))

-- Both reads present, the first reply used for both.
fails_closed "of_eq with the equation"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.of_eq (reuse x f)
    (BodyImplementation.bind (Rule.vecCapacity k x) fun a =>
      BodyImplementation.bind (Rule.vecCapacity k x) fun _ => BodyImplementation.lift (f a a))

-- A stand-in's own equation in `of_eq`.
fails_closed "of_eq with the equation"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) =>
  BodyImplementation.of_eq (congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source _) alloc.alloc.Global) x)
    (BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x))

-- A structure instance whose recovery is not another core's or a case split's.
fails_closed "neither another core's recovery nor a casesOn"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) =>
  (⟨(Rule.vecCapacity k x).body, (Rule.vecCapacity k x).recovers⟩ :
    BodyImplementation Generated.sourceCall (alloc.vec.Vec.capacity alloc.alloc.Global x))

-- The two reads, each reply used once.
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.bind (Rule.vecCapacity k x) fun a =>
    BodyImplementation.bind (Rule.vecCapacity k x) fun b => BodyImplementation.lift (f a b)

-- A refused symbol the kernel can unfold.
fails_closed "a definition the kernel can unfold"
refuse_in_cores [alloc.vec.Vec.capacity.source] with []

-- A site call the kernel can unfold, and a sealed one.
fails_closed "a stand-in the kernel can unfold"
check_stuck_term fun (s : String) => alloc.string.String.capacity.source s

check_stuck_term fun (s : String) => alloc.string.String.capacity s

-- The back function of an `onceLockGetMut` reply applied outside an `onceLockGetMutBack` read.
fails_closed "escapes"
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (σ := signature) (.onceLockGetMut k) c) fun r => Body.lift (ok (r.2 none))

-- An `onceLockGetMutBack` read of a function no `onceLockGetMut` reply handed out.
fails_closed "whose function is not"
check_confined_term fun (k : PageRecordKind) (f : Option (OnceLockLevel.super.Value k) →
    std.sync.once_lock.OnceLock (OnceLockLevel.super.Value k)) (v : Option (OnceLockLevel.super.Value k)) =>
  Body.read (σ := signature) (.onceLockGetMutBack k) (f, v)

-- The write-back of the value read.
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (σ := signature) (.onceLockGetMut k) c) fun r => Body.read (σ := signature) (.onceLockGetMutBack k) (r.2, r.1)

-- A conditional's equation at a hypothesis built from a stand-in's equation (R1).
fails_closed "at a hypothesis that is not the branch's"
check_host_tree Generated fun {T : Type} (A : Type) (v : alloc.vec.Vec T) =>
  BodyImplementation.of_eq
    (@if_pos (alloc.vec.Vec.capacity A v = alloc.vec.Vec.capacity.source A v) (Classical.propDecidable _)
      (congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source T) A) v) _ (ok ()) (ok ()))
    (BodyImplementation.lift (ok ()))

-- A write-back at a kind other than the read's (R2): the kinds are compared as written.
fails_closed "writes back an onceLockGetMut reply read at"
check_confined_term fun (k : PageRecordKind) (c : Arg (.onceLockGetMut k)) =>
  Body.bind (Body.read (σ := signature) (.onceLockGetMut k) c) fun r => Body.read (σ := signature) (.onceLockGetMutBack (id k)) (r.2, r.1)

/-- A constant in the rules' namespace that the rules module does not declare (R3). -/
public def _root_.Leap.Host.Generated.Rule.outsider {T : Type} (x : alloc.vec.Vec T) :
    BodyImplementation Generated.sourceCall (alloc.vec.Vec.capacity alloc.alloc.Global x) :=
  BodyImplementation.lift _

fails_closed "not in LeapRefinement.Host.Generated.Rules"
check_host_tree Generated fun {T : Type} (x : alloc.vec.Vec T) => Rule.outsider x

-- A case split on an equation (R4): `Eq.casesOn` would rewrite by a stand-in's equation, ...
fails_closed "a case split on the indexed family"
check_host_tree Generated fun {T : Type} (x : alloc.vec.Vec T) =>
  (⟨(BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x)).body,
    @Eq.casesOn _ (alloc.vec.Vec.capacity.source alloc.alloc.Global x)
      (fun y _ => Leap.Host.Recovers (σ := Generated.signature) Generated.sourceCall (y) ((BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x)).body.eval (BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x)).body.entry))
      (alloc.vec.Vec.capacity alloc.alloc.Global x)
      (congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source T) _) x).symm
      (BodyImplementation.lift (alloc.vec.Vec.capacity.source alloc.alloc.Global x)).recovers⟩ :
    BodyImplementation Generated.sourceCall (alloc.vec.Vec.capacity alloc.alloc.Global x))

-- ... or merge two reads by an equation that needs no stand-in's.
fails_closed "a case split on the indexed family"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  (⟨(BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)).body,
    @Eq.casesOn _ (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a => f a a)
      (fun y _ => Leap.Host.Recovers (σ := Generated.signature) Generated.sourceCall (y) ((BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)).body.eval (BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)).body.entry))
      (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a => alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b)
      (merge x f).symm
      (BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)).recovers⟩ :
    BodyImplementation Generated.sourceCall (alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun a =>
      alloc.vec.Vec.capacity alloc.alloc.Global x >>= fun b => f a b))

-- A case split on a proposition, binding a proof built from a stand-in's equation for a conditional's equation.
fails_closed "which can be a proposition"
check_host_tree Generated fun {T : Type} (A : Type) (v : alloc.vec.Vec T) =>
  (⟨(BodyImplementation.lift (ok () : Result Unit)).body,
    @And.casesOn (alloc.vec.Vec.capacity A v = alloc.vec.Vec.capacity.source A v) True
      (fun _ => Leap.Host.Recovers (σ := Generated.signature) Generated.sourceCall (@ite _ (alloc.vec.Vec.capacity A v = alloc.vec.Vec.capacity.source A v) (Classical.propDecidable _) (ok ()) (ok ())) ((BodyImplementation.lift (ok () : Result Unit)).body.eval (BodyImplementation.lift (ok () : Result Unit)).body.entry))
      ⟨congrFun (congrFun (congrFun alloc.vec.Vec.capacity.eq_source T) A) v, trivial⟩
      (fun h _ => (BodyImplementation.of_eq (@if_pos _ (Classical.propDecidable _) h _ (ok ()) (ok ()))
        (BodyImplementation.lift (ok () : Result Unit))).recovers)⟩ :
    BodyImplementation Generated.sourceCall (@ite _ (alloc.vec.Vec.capacity A v = alloc.vec.Vec.capacity.source A v)
      (Classical.propDecidable _) (ok ()) (ok ())))

-- A case split whose discriminant (a site call) is not its body's.
fails_closed "is not its body's"
check_host_tree Generated fun {T : Type} (A : Type) (v : alloc.vec.Vec T) =>
  (⟨(BodyImplementation.lift (ok () : Result Unit)).body,
    @Prod.casesOn (Result Std.Usize) Unit (fun _ => Leap.Host.Recovers (σ := Generated.signature) Generated.sourceCall (ok () : Result Unit) ((BodyImplementation.lift (ok () : Result Unit)).body.eval (BodyImplementation.lift (ok () : Result Unit)).body.entry))
      (alloc.vec.Vec.capacity A v, ())
      (fun _ _ => (BodyImplementation.lift (ok () : Result Unit)).recovers)⟩ :
    BodyImplementation Generated.sourceCall (ok () : Result Unit))

/-- The sites of a host instance for the site-set controls: the vector capacities. -/
inductive CapacitySite where
  | capacity (k : ArenaVector)

def CapacitySite.toSite : CapacitySite → Site
  | .capacity k => .vecCapacity k

def readsCapacity (k : ArenaVector) (x : Arg (.vecCapacity k)) := Body.read (σ := signature) (.vecCapacity k) x

def readsExclusive (k : OpeningArc) (x : Arg (.exclusive k)) := Body.read (σ := signature) (.exclusive k) x

/-- A site named by a helper definition rather than in the reading term. -/
def exclusiveSite (k : OpeningArc) : Site := .exclusive k

def readsThroughHelper (k : OpeningArc) (x : Arg (exclusiveSite k)) := Body.read (σ := signature) (exclusiveSite k) x

check_sites_of Generated within CapacitySite.toSite at [readsCapacity]

-- A read of a site outside the instance's.
fails_closed "which is neither a site of Generated nor its own"
check_sites_of Generated within CapacitySite.toSite at [readsExclusive]

-- A read of a site outside the instance's, through a helper.
fails_closed "which is neither a site of Generated nor its own"
check_sites_of Generated within CapacitySite.toSite at [readsThroughHelper]

-- A family covered by an embedding that keeps its parameters.
check_family_covered Generated CapacitySite.toSite at Site.vecCapacity

/-- A host instance with one decoded-bytes site: a single member of the family. -/
inductive OneKindSite where
  | u32

def OneKindSite.toSite : OneKindSite → Site
  | .u32 => .decodedBytes .U32

-- A family of which the embedding covers one member.
fails_closed "does not cover the family"
check_family_covered Generated OneKindSite.toSite at Site.decodedBytes

-- A rule check outside the instance's rules module.
fails_closed "but runs in"
check_host_rules Generated within @id Leap.Host.Generated.Site

-- A recovery walk outside the instance's recovery modules.
fails_closed "but runs in"
check_host_reads Pure

end Leap.Host.ReadCheck.Controls

open Aeneas Aeneas.Std Result Kernel Leap.Host.Generated Leap.Host.Occurrence
noncomputable section
namespace Leap.Host.ReadCheck.BindControls

check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Result Unit) =>
  BodyImplementation.bindBody (Rule.vecCapacity k x) (fun a => BodyImplementation.lift (f a))
    (Rule.vecCapacity k x).body (fun a => Body.lift (f a)) (Eq.refl (Rule.vecCapacity k x).body) (fun a => Eq.refl (Body.lift (f a)))

fails_closed "expected pointwise reflexivity"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Result Unit) =>
  BodyImplementation.bindBody (Rule.vecCapacity k x) (fun a => BodyImplementation.lift (f a))
    (Rule.vecCapacity k x).body (fun a => Body.lift (f a)) (Eq.symm (Eq.refl (Rule.vecCapacity k x).body)) (fun a => Eq.refl (Body.lift (f a)))

fails_closed "expected pointwise reflexivity"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Result Unit) =>
  BodyImplementation.bindBody (Rule.vecCapacity k x) (fun a => BodyImplementation.lift (f a))
    (Rule.vecCapacity k x).body (fun a => Body.lift (f a)) (Eq.refl (Rule.vecCapacity k x).body) (fun a => Eq.symm (Eq.refl (Body.lift (f a))))


-- Both children of an explicit bind are still checked for merged reads.
fails_closed "of_eq with the equation"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.bindBody
    (BodyImplementation.of_eq (Controls.merge x f)
      (BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)))
    (fun _ => BodyImplementation.lift (ok ()))
    ((Rule.vecCapacity k x).body.bind fun a => Body.lift (f a a)) (fun _ => Body.lift (ok ()))
    (Eq.refl ((Rule.vecCapacity k x).body.bind fun a => Body.lift (f a a))) (fun _ => Eq.refl (Body.lift (ok ())))

fails_closed "of_eq with the equation"
check_host_tree Generated fun (k : ArenaVector) (x : Arg (.vecCapacity k)) (f : Std.Usize → Std.Usize → Result Unit) =>
  BodyImplementation.bindBody (Rule.vecCapacity k x)
    (fun _ => BodyImplementation.of_eq (Controls.merge x f)
      (BodyImplementation.bind (Rule.vecCapacity k x) fun a => BodyImplementation.lift (f a a)))
    (Rule.vecCapacity k x).body (fun _ => (Rule.vecCapacity k x).body.bind fun a => Body.lift (f a a))
    (Eq.refl (Rule.vecCapacity k x).body)
    (fun _ => Eq.refl ((Rule.vecCapacity k x).body.bind fun a => Body.lift (f a a)))

end Leap.Host.ReadCheck.BindControls
end
