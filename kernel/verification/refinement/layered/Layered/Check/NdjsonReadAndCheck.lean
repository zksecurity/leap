import Layered.Check.NdjsonEntry

/-!
# Read and Check (`parse.rs:546-553`)

`read_and_check` consumes the input: it reads an export like `read`, but releases the ingest-only tables before the
final flush (`release_ingest_tables`), the interning table of the names among them. The flush reads only the name
tables without the interning table, so the final input is coupled through `M1InputCoupledF`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The final flush of a consuming read: a typed `flush` step, with or without queued jobs. -/
inductive M1FlushStep : (parse.Input × M1Target) → (parse.Input × M1Target) → Type 1 where
  | empty {inp inp' : parse.Input} {T : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (hEmpty : inp.jobs.val = [])
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp')) :
      M1FlushStep (inp, T) (inp', T)
  | batch {inp inp' : parse.Input} {T₀ T₁ : M1Target}
      (hPool : ∀ {T0 F : Type} (inst : core.ops.function.FnOnce F Unit (T0 × Bool))
        (f : F) (h : parse.checkers.Handle T0) (res : T0),
        parse.checkers.run inst f = Result.ok (.Ok h) →
        parse.checkers.Handle.wait h = Result.ok (.Ok res) →
        ∃ b, inst.call_once f () = Result.ok (res, b))
      (hCatch : ∀ {S O R F : Type} (inst : core.ops.function.FnOnce F (S × O) (R × O))
        (s : S) (o o' : O) (f : F) (r : R),
        parse.catch_worker inst s o f = Result.ok (.Ok r, o') →
        inst.call_once f (s, o) = Result.ok (r, o'))
      (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
        (back : Option (storage.Base α) → storage.Base α),
        alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
        (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
      (hMapErrOk : ∀ r t t',
        core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
          Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
      (gOf : synthetic.Context → GenContextC)
      (hJobsKindOrName : ∀ job ∈ inp.jobs.val,
        (∃ v h, job.decl.kind = .Definition v h) ∨ job.decl.kind = .Opaque ∨
        (job.decl.kind = .Axiom ∧ ∀ s, arenaCell inp.env.names job.decl.name.val = some s →
          s ≠ toStr "propext" ∧ s ≠ toStr "Classical.choice" ∧
          s ≠ toStr "Quot.sound" ∧ s ≠ toStr "Lean.trustCompiler"))
      (hJobsWorld : ∀ job ∈ inp.jobs.val,
        (∀ n, (staticWorld inp.t inp.env job.context job.context.known).authorized n →
          (∀ z, (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero = some z →
            (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
              (staticWorld inp.t inp.env job.context job.context.known).known.nat_zero z) ∧
          (∀ s, (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ = some s →
            (staticWorld inp.t inp.env job.context job.context.known).ReservedSafe
              (staticWorld inp.t inp.env job.context job.context.known).known.nat_succ s)) ∧
        GenKnownMatch (staticWorld inp.t inp.env job.context job.context.known) (gOf job.context))
      (hRust : parse.Input.flush inp = Result.ok (.Ok (), inp'))
      (admit : FlushBatchAdmit inp' gOf inp.jobs.val T₀ T₁) :
      M1FlushStep (inp, T₀) (inp', T₁)

/-- A flush step keeps the coupling with the flush name tables and moves the logical world by a supported step. -/
theorem M1FlushStep.toDeclStepF {p₀ p₁ : parse.Input × M1Target} (step : M1FlushStep p₀ p₁) (hE₀ : EnvWF p₀.2.E)
    (hC₀ : M1InputCoupledF p₀.1 p₀.2)
    (hWA₀ : WorldAgreesC (staticWorld p₀.1.t p₀.1.env p₀.1.context p₀.1.context.known)
      p₀.2.g p₀.2.K (p₀.2.toLogicalWorld p₀.1 hE₀)) :
    ∃ (hE₁ : EnvWF p₁.2.E),
      Nonempty (Σ' (st : DeclStreamStep (p₀.2.toCheckedWorld p₀.1 hE₀) (p₁.2.toCheckedWorld p₁.1 hE₁)),
        M1InputCoupledF p₁.1 p₁.2 ∧ Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  cases step with
  | empty hPool hCatch hArcGetMut hMapErrOk hEmpty hRust =>
    exact ⟨hE₀, (flush_empty_stepF hPool hCatch hArcGetMut hMapErrOk hEmpty hRust hE₀ hC₀ hWA₀).2⟩
  | batch hPool hCatch hArcGetMut hMapErrOk gOf hJobsKindOrName hJobsWorld hRust admit =>
    exact (flush_batch_stepF hPool hCatch hArcGetMut hMapErrOk gOf hJobsKindOrName hJobsWorld hRust admit hE₀ hC₀
      hWA₀).2

#print axioms M1FlushStep.toDeclStepF

/-- `release_ingest_tables` (`parse.rs:559-570`) empties the index maps, the plain dependency table and the
parameter tables, clears the term hints and drops the interning table of the names. -/
theorem release_frame {inp inp' : parse.Input} (h : parse.Input.release_ingest_tables inp = Result.ok inp') :
    ∃ (th : scope_backend.TermHints) (m : storage.Map env.NameKey U32),
      inp'.t = { inp.t with scope := { inp.t.scope with hints := th } } ∧
      inp'.env = { inp.env with name_intern := m } ∧ inp'.context = inp.context ∧
      inp'.generations = inp.generations ∧ inp'.views = inp.views ∧ inp'.transaction_failed = inp.transaction_failed ∧
      inp'.pending_batch = inp.pending_batch ∧ inp'.stores = inp.stores ∧ inp'.checks = inp.checks ∧
      inp'.jobs = inp.jobs := by
  unfold parse.Input.release_ingest_tables at h
  obtain ⟨im, -, h⟩ := bind_eq_ok h
  obtain ⟨hm, -, h⟩ := bind_eq_ok h
  obtain ⟨hm1, -, h⟩ := bind_eq_ok h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  obtain ⟨e, he, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold term.Terms.clear_hints at ht
  iterate 4 obtain ⟨_, -, ht⟩ := bind_eq_ok ht
  obtain ⟨th, -, ht⟩ := bind_eq_ok ht
  cases Result.ok_injective ht
  unfold env.Environment.drop_intern_for_checking at he
  obtain ⟨m, -, he⟩ := bind_eq_ok he
  cases Result.ok_injective he
  exact ⟨th, m, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms release_frame

/-- The release of the ingest tables keeps the coupling with the flush name tables and the logical world: the
coupling reads neither the term hints nor the interning table. -/
theorem coupled_release {inp inp' : parse.Input} {T : M1Target} {hE₀ : EnvWF T.E}
    (hC : M1InputCoupled inp T)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T.g T.K
      (T.toLogicalWorld inp hE₀))
    (h : parse.Input.release_ingest_tables inp = Result.ok inp') :
    M1InputCoupledF inp' T ∧
      WorldAgreesC (staticWorld inp'.t inp'.env inp'.context inp'.context.known) T.g T.K
        (T.toLogicalWorld inp' hE₀) := by
  obtain ⟨th, m, ht, he, hctx, hgen, hvw, htf', hpb, hst, hchk, hjb⟩ := release_frame h
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, hgenLe, hknOK, hvwCur, hvwLoc,
    htf, hNoPb, hStores, hChkInv, hJobsInv, hJobsGenUniq, hCov⟩ := hC
  have hEw : ∀ {ctx : synthetic.Context}, EnvOK inp.t inp.env ctx rows → EnvOK inp'.t inp'.env ctx rows := fun h0 =>
    (h0.env_congr (ev' := inp'.env) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he])).grow
      (by rw [ht]; exact ArenaExtends.refl _) hlw.mem (by rw [ht]; exact hlw.mem) (by rw [ht]; exact ArenaExtends.refl _)
  have hW : ∀ {ctx : synthetic.Context} kn, ctx.live = false → EnvOK inp.t inp.env ctx rows →
      staticWorld inp'.t inp'.env ctx kn = staticWorld inp.t inp.env ctx kn :=
    fun _ hl hE1 => staticWorld_congr_env_cells hl hE1 (hEw hE1) (fun _ => by rw [ht]) (fun _ => by rw [ht])
      (fun _ => by rw [he]) (fun _ => by rw [he])
  have hknw : ∀ {ctx : synthetic.Context}, ctx.live = false → KnownOK inp.env ctx ctx.known →
      KnownOK inp'.env ctx ctx.known := fun hl hk slot text hs => by
    rw [resolve_dead inp.env _ _ text hl]; exact hk slot text hs
  refine ⟨⟨rows, by rw [ht]; exact ⟨hok.terms, ⟨hok.freeNames.sound, hok.freeNames.complete⟩, hok.abstracts, hok.substs, hok.blocks,
      hok.values⟩, by rw [ht]; dsimp only; exact hlw, by rw [ht]; dsimp only; exact hinst,
    by rw [he]; dsimp only; exact hnt.flush,
    by rw [hctx]; exact hEw hE, by rw [hctx]; exact hlive, by rw [hctx, hgen]; exact hgenLe,
    by rw [hctx]; exact hknw hlive hknOK, by rw [hvw]; exact hvwCur, by rw [hvw]; exact hvwLoc,
    by rw [htf']; exact htf, by rw [hpb]; exact hNoPb, fun s hs => ?_, by rw [hchk]; exact hChkInv,
    fun job hj => ?_, by rw [hjb]; exact hJobsGenUniq, fun n d hr hu hp => ?_⟩, ?_⟩
  · rw [hst] at hs
    rcases hStores s hs with hNone | ⟨ctx, G, hsgen, hclive, hcgen, hcctx, hcjb, hckn, hcE, hcinv, hcloc⟩
    · exact Or.inl hNone
    · refine Or.inr ⟨ctx, G, hsgen, hclive, by rw [hgen]; exact hcgen, by rw [hctx]; exact hcctx,
        by rw [hjb]; exact hcjb, hknw hclive hckn, hEw hcE, ?_, hcloc⟩
      rw [hW _ hclive hcE]
      exact Layered.Check.StoreInv.env_congr hcinv (by rw [he]) (by rw [he])
  · rw [hjb] at hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hJobsInv job hj
    exact ⟨h1, h2, h3, h4, by rw [hgen]; exact h5, by rw [hctx]; exact h6, hknw h4 h7, hEw h8⟩
  · rcases hCov n d hr hu hp with hRes | ⟨j, hj, hjn⟩
    · exact Or.inl hRes
    · exact Or.inr ⟨j, by rw [hjb]; exact hj, hjn⟩
  · have hL : T.toLogicalWorld inp' hE₀ = T.toLogicalWorld inp hE₀ := by
      unfold M1Target.toLogicalWorld; rw [ht]
    rw [hctx, hW _ hlive hE, hL]
    exact hWA

#print axioms coupled_release

/-- A successful `read_and_check` (`parse.rs:546-553`) is a successful `read_inner` that drops the ingest
tables, and reports the count of the input it reaches. -/
theorem read_and_check_ok {T0 : Type} {inst : alloc.io.read.Read T0} {inp : parse.Input} {input : T0}
    {size : Option U64} {count : Usize}
    (h : parse.Input.read_and_check inst inp input size = Result.ok (.Ok (), count)) :
    ∃ out : parse.Input, parse.Input.read_inner inst inp input size true = Result.ok (.Ok (), out) ∧
      out.count = count := by
  unfold parse.Input.read_and_check at h
  iterate 4 obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨res, out⟩, hri, h⟩ := bind_eq_ok h
  obtain ⟨hres, hcount⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hres
  exact ⟨out, hri, hcount⟩

#print axioms read_and_check_ok

/-- **Read and check soundness (`read_and_check_sound`).** A successful `read_and_check`, from an input coupled to
the logical target `T₀` with the tables of an entry point, moves the logical world by a declaration stream whose
every step is supported, to a target `T₂` coupled with the flush name tables to the consumed input, given a trace
of the stream's lines from the input the size hint's reserve leaves, with the premises of each line's typed
analogue, and the final flush, after the release of the ingest tables, as a typed `flush` step. The input `out` it
reaches is the one `read_inner` returns, whose count `read_and_check` reports. -/
theorem read_and_check_sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) (hLaw : IngestLinesLaw streamLines)
    {T0 : Type} {inst : alloc.io.read.Read T0} {inp : parse.Input} {input : T0} {size : Option U64}
    {count : Usize} {T₀ : M1Target} (hE₀ : EnvWF T₀.E)
    (hRun : parse.Input.read_and_check inst inp input size = Result.ok (.Ok (), count))
    (hC : M1InputCoupled inp T₀)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K (T₀.toLogicalWorld inp hE₀))
    (hP : EntryPhys inp)
    (hTr : ∀ (inp₁ : parse.Input) (b : Bool) (doc : json.Document), readReserve inp size = Result.ok inp₁ →
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc → readRecording inp₁ = Result.ok b →
      ∃ (s : ReadState) (T₁ : M1Target),
        ReadTrace inst 0 (0#u64, { inp₁ with defer_submit := true, recording_deps := b }, doc) T₀
          (streamLines inst input) s T₁ ∧
        ∀ inpR out : parse.Input, parse.Input.release_ingest_tables (flushInput s.2.1) = Result.ok inpR →
          parse.Input.flush inpR = Result.ok (.Ok (), out) → ∃ T₂ : M1Target, Nonempty (M1FlushStep (inpR, T₁) (out, T₂))) :
    ∃ (out : parse.Input) (T₂ : M1Target) (hE₂ : EnvWF T₂.E),
      parse.Input.read_inner inst inp input size true = Result.ok (.Ok (), out) ∧ out.count = count ∧
      Nonempty (Σ' tr : DeclStream (T₀.toCheckedWorld inp hE₀) (T₂.toCheckedWorld out hE₂),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      M1InputCoupledF out T₂ ∧
      WorldAgreesC (staticWorld out.t out.env out.context out.context.known) T₂.g T₂.K (T₂.toLogicalWorld out hE₂) := by
  obtain ⟨out, hri, hcount⟩ := read_and_check_ok hRun
  obtain ⟨-, inp₁, doc, b, c, c₁, c₂, inpR, hres, hdoc, hrec, hl, -, hrel, hflush⟩ := read_inner_ok hri
  obtain ⟨s, T₁, htr, hfl⟩ := hTr inp₁ b doc hres hdoc hrec
  obtain ⟨ev', rfl, hd, hm, hi, hn, hk, hc⟩ := readReserve_frame hArc hres
  obtain ⟨hC', hWA'⟩ := coupled_env_rows hC hWA hd hc hn hm hk hi
  have hP' := entryPhys_env_rows hP hC hd hc hn hm hk
  obtain ⟨s', hrun, -, hc₁, -⟩ := hLaw inst input _ c c₁ c₂ hl
  have hss := htr.run_eq hrun
  rw [hc₁, hss] at hrel
  have hrel' : parse.Input.release_ingest_tables (flushInput s.2.1) = Result.ok inpR := hrel
  have hI₀ : ReadInv { inp with env := ev', defer_submit := true, recording_deps := b } T₀ hE₀ :=
    ⟨hC', hWA', hP'.1.1, hP'.1.readDep hrec, rfl, fun m hm => by simp [cliqueDefs, hP.2] at hm⟩
  obtain ⟨hE₁, hI₁, ⟨⟨tr, htr'⟩⟩⟩ := htr.sound hbv hArc hI₀
  obtain ⟨hC₁, hWA₁, -⟩ := hI₁
  obtain ⟨hCR, hWAR⟩ := coupled_release (inp := flushInput s.2.1) hC₁ hWA₁ hrel'
  obtain ⟨T₂, ⟨fs⟩⟩ := hfl inpR out hrel' hflush
  obtain ⟨hE₂, ⟨⟨st, hC₂, hst⟩⟩⟩ := fs.toDeclStepF hE₁ hCR hWAR
  let st₀ : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
      (T₀.toCheckedWorld { inp with env := ev', defer_submit := true, recording_deps := b } hE₀) :=
    ⟨.refl, CategoryTheory.Category.comp_id _, fun _ => hWA'⟩
  let st₁ : DeclStreamStep (T₁.toCheckedWorld s.2.1 hE₁) (T₁.toCheckedWorld inpR hE₁) :=
    ⟨.refl, CategoryTheory.Category.comp_id _, fun _ => hWAR⟩
  let tr₂ := DeclStream.snoc (DeclStream.snoc (DeclStream.cons st₀ tr) st₁) st
  exact ⟨out, T₂, hE₂, hri, hcount, ⟨⟨tr₂, .snoc (.snoc (DeclStream.AllStepOK.cons .refl htr') .refl) hst⟩⟩, hC₂,
    (declStream_worldAgreesC tr₂ hWA).2⟩

#print axioms read_and_check_sound

end Layered.Check
