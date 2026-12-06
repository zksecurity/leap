import Layered.Check.EntryPhys

/-!
# A Successful Read (`parse.rs:488-603`)

`read` refuses a failed input, runs `read_inner` and passes its result through `transaction_result`. A
successful `read_inner` reserves capacity for the size hint, sets deferred submission and dependency recording,
runs `ingest::lines` over the stream, rejects an empty one, and flushes the queued declarations. The reserve keeps
everything the coupling reads (`coupled_env_rows`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
open Metalean Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The release of the ingest-only tables before a consuming read flushes (`parse.rs:655-657`). -/
noncomputable def readRelease (inp : parse.Input) (drop : Bool) : Result parse.Input :=
  if drop then parse.Input.release_ingest_tables inp else Result.ok inp

/-- A successful `read_inner` (`parse.rs:573-658`): the input reads an export; after the reserve of the size hint,
`ingest::lines` accepted the stream from the input with deferred submission and recording `b` on, at least one
line, and the flush of the last input, after the release of the ingest tables when they are dropped, succeeded. -/
theorem read_inner_ok {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0}
    {size : Option U64} {drop : Bool}
    (hri : parse.Input.read_inner inst inp input size drop = Result.ok (.Ok (), out)) :
    inp.root = false ∧
    ∃ (inp₁ : parse.Input) (doc : json.Document) (b : Bool) (c c₁ c₂ : ReadState) (inpR : parse.Input),
      readReserve inp size = Result.ok inp₁ ∧
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc ∧ readRecording inp₁ = Result.ok b ∧
      ingest.linesT0read_innerclosure inst inst input (0#u64, { inp₁ with defer_submit := true, recording_deps := b }, doc) =
        Result.ok (.Ok (), c, c₁, c₂) ∧
      c.1 ≠ 0#u64 ∧ readRelease (flushInput c₁.2.1) drop = Result.ok inpR ∧
      parse.Input.flush inpR = Result.ok (.Ok (), out) := by
  unfold parse.Input.read_inner at hri
  obtain ⟨r1, hr1, hri⟩ := bind_eq_ok hri
  unfold parse.Input.ensure_reads at hr1
  cases hroot : inp.root
  · refine ⟨rfl, ?_⟩
    rw [hroot] at hr1
    simp only [Bool.false_eq_true, ↓reduceIte] at hr1
    cases Result.ok_injective hr1
    obtain ⟨inp₁, hres, hri⟩ := bind_eq_ok hri
    obtain ⟨doc, hdoc, hri⟩ := bind_eq_ok hri
    obtain ⟨b1, hb1, hri⟩ := bind_eq_ok hri
    obtain ⟨⟨rr, ⟨lines, i1, d1⟩, ⟨n2, self2, d2⟩, c₂⟩, hl, hri⟩ := bind_eq_ok hri
    simp only [Aeneas.Std.uncurry_apply_pair] at hri
    cases rr with
    | Err e =>
      simp only at hri
      obtain ⟨_, -, hri⟩ := bind_eq_ok hri
      split at hri
      · obtain ⟨self3, -, hri⟩ := bind_eq_ok hri
        obtain ⟨_, -, hri⟩ := bind_eq_ok hri
        obtain ⟨⟨r2, self4⟩, -, hri⟩ := bind_eq_ok hri
        cases r2 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
        | Ok _ =>
          obtain ⟨⟨r3, self5⟩, -, hri⟩ := bind_eq_ok hri
          cases r3 with
          | Err _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
          | Ok _ => cases (Prod.mk.inj (Result.ok_injective hri)).1
      · cases (Prod.mk.inj (Result.ok_injective hri)).1
    | Ok u =>
      cases u
      dsimp only [Aeneas.Std.uncurry] at hri
      split at hri
      · obtain ⟨_, -, hri⟩ := bind_eq_ok hri
        cases (Prod.mk.inj (Result.ok_injective hri)).1
      · rename_i hc0
        obtain ⟨o, -, hri⟩ := bind_eq_ok hri
        obtain ⟨⟨t, im, im1, im2⟩, hst, hri⟩ := bind_eq_ok hri
        have hst' : (t, im, im1, im2) = (self2.t, self2.names, self2.levels, self2.exprs) := by
          split at hst
          · iterate 37 obtain ⟨_, -, hst⟩ := bind_eq_ok hst
            exact (Result.ok_injective hst).symm
          · exact (Result.ok_injective hst).symm
        obtain ⟨rfl, rfl, rfl, rfl⟩ : t = self2.t ∧ im = self2.names ∧ im1 = self2.levels ∧ im2 = self2.exprs := by
          simpa using hst'
        cases drop
        · simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hri
          exact ⟨inp₁, doc, b1, (lines, i1, d1), (n2, self2, d2), c₂, _, hres, hdoc, hb1, hl, hc0, rfl, hri⟩
        · simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte] at hri
          obtain ⟨self3, hrel, hri⟩ := bind_eq_ok hri
          exact ⟨inp₁, doc, b1, (lines, i1, d1), (n2, self2, d2), c₂, self3, hres, hdoc, hb1, hl, hc0, hrel, hri⟩
  · rw [hroot] at hr1
    simp only [↓reduceIte] at hr1
    obtain ⟨_, -, hr1⟩ := bind_eq_ok hr1
    cases Result.ok_injective hr1
    simp only at hri
    cases (Prod.mk.inj (Result.ok_injective hri)).1

#print axioms read_inner_ok

/-- A successful `read` (`parse.rs:488-603`): the input had not failed and reads an export; after the reserve of
the size hint, `ingest::lines` accepted the stream from the input with deferred submission and recording `b` on, at
least one line, and the flush of the last input succeeded. -/
theorem read_ok {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0} {size : Option U64}
    (h : parse.Input.read inst inp input size = Result.ok (.Ok (), out)) :
    inp.transaction_failed = false ∧ inp.root = false ∧
    ∃ (inp₁ : parse.Input) (doc : json.Document) (b : Bool) (c c₁ c₂ : ReadState),
      readReserve inp size = Result.ok inp₁ ∧
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc ∧ readRecording inp₁ = Result.ok b ∧
      ingest.linesT0read_innerclosure inst inst input (0#u64, { inp₁ with defer_submit := true, recording_deps := b }, doc) =
        Result.ok (.Ok (), c, c₁, c₂) ∧
      c.1 ≠ 0#u64 ∧ parse.Input.flush (flushInput c₁.2.1) = Result.ok (.Ok (), out) := by
  unfold parse.Input.read at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  unfold parse.transaction.Input.transaction_ready at hr
  cases r with
  | Err e => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    have hf : inp.transaction_failed = false := by
      cases hfl : inp.transaction_failed
      · rfl
      · simp only [hfl, ↓reduceIte] at hr
        obtain ⟨_, -, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
    refine ⟨hf, ?_⟩
    simp only at h
    obtain ⟨⟨res, self1⟩, hri, h⟩ := bind_eq_ok h
    unfold parse.transaction.Input.transaction_result at h
    obtain ⟨b0, hb0, h⟩ := bind_eq_ok h
    cases res with
    | Err e =>
      cases b0
      · simp only [Bool.false_eq_true, ↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
      · simp only [↓reduceIte] at h; cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok v =>
      cases v
      have hb0' : b0 = false := by
        simpa [core.result.Result.is_err] using (Result.ok_injective hb0).symm
      subst hb0'
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨hroot, inp₁, doc, b, c, c₁, c₂, inpR, hres, hdoc, hrec, hl, hc0, hrel, hfl⟩ := read_inner_ok hri
      cases Result.ok_injective hrel
      exact ⟨hroot, inp₁, doc, b, c, c₁, c₂, hres, hdoc, hrec, hl, hc0, hfl⟩

#print axioms read_ok

/-- The tables of an entry point carry over to an input whose environment keeps the declarations, the name tables
and the rows, whatever its checking cache. -/
theorem entryPhys_env_rows {inp : parse.Input} {T : M1Target} {ev' : env.Environment} (hP : EntryPhys inp)
    (hC : M1InputCoupled inp T) (hd : ev'.decls = inp.env.decls)
    (hc : ev'.checking_cache = inp.env.checking_cache ∨ ev'.checking_cache = none)
    (hn : ev'.names = inp.env.names) (hm : ev'.name_map = inp.env.name_map) (hk : ev'.name_keys = inp.env.name_keys) :
    EntryPhys { inp with env := ev' } := by
  obtain ⟨rows, hok, -, -, -, hE, -, -, -, hvwCur, -⟩ := hC
  have hE' : EnvOK inp.t ev' inp.context rows := by
    rcases hc with hc | hc
    · exact hE.env_congr hd hc hn hm
    · exact hE.cache_none hd hc hn hm
  refine ⟨⟨IngestTablesOK.transfer hP.1.1 ⟨rfl, rfl, rfl⟩ (by rw [hk]; exact ArenaExtends.refl _)
    (ArenaExtends.refl _) (ArenaExtends.refl _), hP.1.2.1, hP.1.2.2.1,
    DepClosed.grow hP.1.2.2.2 hok (ArenaExtends.refl _)
      (fun n hn' => (declared_iff_get (inp := { inp with env := ev' }) hvwCur n).mpr
      (let ⟨d, hd'⟩ := (declared_iff_get hvwCur n).mp hn'
       ⟨d, (env_get_rows hE'.table n d).mpr ((env_get_rows hE.table n d).mp hd')⟩)) rfl rfl rfl⟩, hP.2⟩

#print axioms entryPhys_env_rows

/-- **NDJSON read soundness (`read_sound`).** A successful `read`, from an input coupled to the logical target
`T₀` with the tables of an entry point, moves the logical world by a declaration stream to a target `T₂` coupled to
the read's result, which keeps the tables of an entry point, given a trace of the stream's lines from the input the
size hint's reserve leaves, with the premises of each line's typed analogue and the flush as a typed `flush` step.
The stream's lines are those `ingest::lines` feeds (`IngestLinesLaw`). -/
theorem read_sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw)
    (streamLines : ∀ {T0 : Type}, alloc.io.read.Read T0 → T0 → List (Slice U8)) (hLaw : IngestLinesLaw streamLines)
    {T0 : Type} {inst : alloc.io.read.Read T0} {inp out : parse.Input} {input : T0} {size : Option U64}
    {T₀ T₂ : M1Target} (hE₀ : EnvWF T₀.E)
    (hRead : parse.Input.read inst inp input size = Result.ok (.Ok (), out))
    (hC : M1InputCoupled inp T₀)
    (hWA : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) T₀.g T₀.K (T₀.toLogicalWorld inp hE₀))
    (hP : EntryPhys inp)
    (hTr : ∀ (inp₁ : parse.Input) (b : Bool) (doc : json.Document), readReserve inp size = Result.ok inp₁ →
      json.Document.Insts.CoreDefaultDefault.default = Result.ok doc → readRecording inp₁ = Result.ok b →
      ∃ (s : ReadState) (T₁ : M1Target),
        ReadTrace inst 0 (0#u64, { inp₁ with defer_submit := true, recording_deps := b }, doc) T₀
          (streamLines inst input) s T₁ ∧ Nonempty (M1EntryStep (flushInput s.2.1, T₁) (out, T₂))) :
    ∃ hE₂ : EnvWF T₂.E,
      Nonempty (Σ' tr : DeclStream (T₀.toCheckedWorld inp hE₀) (T₂.toCheckedWorld out hE₂),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) ∧
      M1InputCoupled out T₂ ∧
      WorldAgreesC (staticWorld out.t out.env out.context out.context.known) T₂.g T₂.K (T₂.toLogicalWorld out hE₂) ∧
      EntryPhys out := by
  obtain ⟨-, -, inp₁, doc, b, c, c₁, c₂, hres, hdoc, hrec, hl, -, hflush⟩ := read_ok hRead
  obtain ⟨s, T₁, htr, ⟨hstep⟩⟩ := hTr inp₁ b doc hres hdoc hrec
  obtain ⟨ev', rfl, hd, hm, hi, hn, hk, hc⟩ := readReserve_frame hArc hres
  obtain ⟨hC', hWA'⟩ := coupled_env_rows hC hWA hd hc hn hm hk hi
  have hP' := entryPhys_env_rows hP hC hd hc hn hm hk
  obtain ⟨s', hrun, -, hc₁, -⟩ := hLaw inst input _ c c₁ c₂ hl
  have hss := htr.run_eq hrun
  subst hss
  have hI₀ : ReadInv { inp with env := ev', defer_submit := true, recording_deps := b } T₀ hE₀ :=
    ⟨hC', hWA', hP'.1.1, hP'.1.readDep hrec, rfl, fun m hm => by simp [cliqueDefs, hP.2] at hm⟩
  obtain ⟨hE₁, hI₁, ⟨⟨tr, htr'⟩⟩⟩ := htr.sound hbv hArc hI₀
  obtain ⟨hC₁, hWA₁, hT₁, hdc₁, -⟩ := hI₁
  obtain ⟨hE₂, ⟨⟨st, hC₂, hst⟩⟩⟩ := hstep.toDeclStep hE₁ hC₁ hWA₁
  have hP₂ := (M1EntryStep.physCore hbv hstep hE₁ hC₁ hWA₁ hC₂ (physCore_flushInput hT₁ hdc₁)).1
  obtain ⟨-, -, -, -, hcl⟩ := flush_steps hflush
  let st₀ : DeclStreamStep (T₀.toCheckedWorld inp hE₀)
      (T₀.toCheckedWorld { inp with env := ev', defer_submit := true, recording_deps := b } hE₀) :=
    ⟨.refl, CategoryTheory.Category.comp_id _, fun _ => hWA'⟩
  exact ⟨hE₂, ⟨⟨.snoc (DeclStream.cons st₀ tr) st, .snoc (DeclStream.AllStepOK.cons .refl htr') hst⟩⟩, hC₂,
    (declStream_worldAgreesC (.snoc (DeclStream.cons st₀ tr) st) hWA).2, hP₂, hcl⟩

#print axioms read_sound

end Layered.Check
