import Layered.Check.StageGate
import Layered.Check.LitCerts
import Layered.Nbe.LitInfer
import Layered.Check.EnvGrow
import Layered.Check.VerdictProvenance
import Layered.Check.WorldIn

/-!
# Literal-free rows at a stage

The rows of an engine whose roots decode to terms without a gated literal give the literal-free world the
literal transport needs. An environment whose declarations are closed under their literals' support names holds
no literal of a kind whose support names are not all spelled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Terms
open Leap.EndStatement (arenaCell lookupDeclInMap termCell)
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A node below a child of a node is below the node. -/
theorem NodeBelow.lift {nodes : Nat → Option expr_ast.Node} {root c e : U32} {x : expr_ast.Node}
    (h : NodeBelow nodes c e) (hx : nodes root.val = some x) (hc : c ∈ nodeChildren x) : NodeBelow nodes root e := by
  induction h with
  | root => exact .child .root hx hc
  | child _ hn hc' ih => exact .child ih hn hc'

/-- A gated literal of a decoded term is a literal node below its root. -/
theorem RawTermDenotes.litNode {nodes : Nat → Option expr_ast.Node} {g : LitGate} {root : U32} {raw : RawTerm}
    (h : RawTermDenotes nodes root raw) (hl : RawHasLit g raw) :
    ∃ e, NodeBelow nodes root e ∧
      ((g.nat = true ∧ ∃ k, nodes e.val = some (.Nat k)) ∨ (g.str = true ∧ ∃ s, nodes e.val = some (.Str s)) ∨
        (g.byteArray = true ∧ ∃ bs, nodes e.val = some (.ByteArray bs))) := by
  induction h with
  | bound _ | free _ | sort _ | const _ => exact hl.elim
  | natLit hn => exact ⟨_, .root, .inl ⟨hl, _, hn⟩⟩
  | strLit hn => exact ⟨_, .root, .inr (.inl ⟨hl, _, hn⟩)⟩
  | byteArrayLit hn => exact ⟨_, .root, .inr (.inr ⟨hl, _, hn⟩)⟩
  | app hn _ _ ih1 ih2 =>
    rcases hl with hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | lam hn _ _ ih1 ih2 | pi hn _ _ ih1 ih2 =>
    rcases hl with hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | letE hn _ _ _ ih1 ih2 ih3 =>
    rcases hl with hl | hl | hl
    · obtain ⟨e, hb, he⟩ := ih1 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih2 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
    · obtain ⟨e, hb, he⟩ := ih3 hl
      exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩
  | proj hn _ ih =>
    obtain ⟨e, hb, he⟩ := ih hl
    exact ⟨e, hb.lift hn (by simp [nodeChildren]), he⟩

/-- An environment whose declarations are closed under their literals' support names holds no gated literal when a
support name of each gated kind is not spelled. -/
theorem rows_lit_of_declsClosed {t : term.Terms} {ev : env.Environment} {rows : U32 → Option env.Decl}
    {g : LitGate} (hDC : DeclsClosed t ev) (hr : EnvRows ev rows)
    (hnat : g.nat = true → ∃ nm ∈ natLitNames, ¬ Spelled ev nm)
    (hstr : g.str = true → ∃ nm ∈ strLitNames, ¬ Spelled ev nm)
    (hbytes : g.byteArray = true → ∃ nm ∈ byteArrayLitNames, ¬ Spelled ev nm) :
    ∀ n d, rows n = some d → ∀ root ∈ declRoots d, ∀ raw,
      RawTermDenotes (termCell t.scope) root raw → ¬ RawHasLit g raw := by
  intro n d hd root hroot raw hraw hl
  have hlook : lookupDeclInMap ev.decls n = Result.ok (some d) := by rw [hr.map n, hd]
  obtain ⟨e, hb, hlit⟩ := RawTermDenotes.litNode hraw hl
  rcases hlit with ⟨hg, k, hk⟩ | ⟨hg, s', hs⟩ | ⟨hg, bs, hbs⟩
  · obtain ⟨nm, hnm, hns⟩ := hnat hg
    exact hns (hDC.nat n d hlook root hroot e k hb hk nm hnm)
  · obtain ⟨nm, hnm, hns⟩ := hstr hg
    exact hns (hDC.str n d hlook root hroot e s' hb hs nm hnm)
  · obtain ⟨nm, hnm, hns⟩ := hbytes hg
    exact hns (hDC.byteArray n d hlook root hroot e bs hb hbs nm hnm)

/-- The rows of an engine whose roots decode to terms without a gated literal give a literal-free world. -/
theorem litWorld_engine_of_rows {scope : CheckScope} {en : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    {g : LitGate} (hE : EnvOK en.t en.env ctx rows)
    (hR : ∀ n d, rows n = some d → ∀ root ∈ declRoots d, ∀ raw,
      RawTermDenotes (termCell en.t.scope) root raw → ¬ RawHasLit g raw) :
    LitWorld (scopedEngineWorld scope en) g (fun _ => False) := by
  have hclosed : ∀ n d root, rows n = some d → root ∈ declRoots d → TermClosed en.t root →
      LitTerm (scopedEngineWorld scope en) g (fun _ => False) root := by
    intro n d root hd hroot hcl
    obtain ⟨raw, hraw, hfb⟩ := hcl
    refine RawTermDenotes.litTerm (fun _ => rfl) hraw (hR n d hd root hroot raw hraw) fun i hi => ?_
    obtain ⟨u, -, hu⟩ := RawFree.freeIn hi
    have := freeIn_lt hu
    omega
  intro n di hdi
  change (engineWorld en).decl n = some di at hdi
  rw [engineWorld_decl_rows hE.table] at hdi
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hdi
  refine ⟨hclosed n d d.ty hd (List.mem_cons_self ..) (hE.tyClosed n d hd), fun v hints hk => ?_,
    fun np ni nm nmin rules k ind hk r hr => ?_⟩
  · change d.kind = _ at hk
    exact hclosed n d v hd (by simp [declRoots, hk]) (hE.valueClosed n d v hints hd hk).toTermClosed
  · change d.kind = _ at hk
    exact hclosed n d r.rhs hd (by simp [declRoots, hk]; exact .inr ⟨r, hr, rfl⟩)
      (hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr)

/-- The byte-array schema requires all twelve support slots. -/
theorem byteArrayTypeSchema_slots {W : World} (h : W.ByteArrayTypeSchema) :
    none ∉ World.byteArraySchemaNames W.known := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hn, _, _, hz, _, _, hs, _, _, hl, _, _, hnil, _, _, hcons, _, _, hu, _, _, hof, _, _,
    ha, _, _, ham, _, _, hb, _, _, hbm, _⟩ := h
  simp [World.byteArraySchemaNames, hn, hz, hs, hl, hnil, hcons, hu, hof, ha, ham, hb, hbm]

/-- Strings additionally require the four string and character slots. -/
theorem stringTypeSchema_slots {W : World} {e : U32} (h : W.StringTypeSchema e) :
    none ∉ World.stringSchemaNames W.known := by
  obtain ⟨-, hba, _, _, _, _, _, _, _, _, _, _, _, _, _, hs, _, _, _, hof, _, _, hc, _, _, hn, _⟩ := h
  simp [World.stringSchemaNames, hs, hof, hc, hn, byteArrayTypeSchema_slots hba]

/-- Fully inferred terms cannot use a gated literal whose schema is unavailable. -/
theorem Replays.inferFull_noLit {W : World} {T : LocalTable} {Δ : Ctx} {e : U32} {τ : CVal} {g : LitGate}
    (h : Replays W T Δ (.infer .full CEnv.empty e τ)) (hnat : g.nat = true → W.known.nat = none)
    (hstr : g.str = true → ∀ e', ¬ W.StringTypeSchema e')
    (hbytes : g.byteArray = true → ¬ W.ByteArrayTypeSchema) : ¬ TermHasLit W.node g e := fun ht => by
  have hd := h _ (oframe_of_localTable T Δ)
  rcases Derives.inferFullLit (g := g) hd ht with ⟨hg, n, hn⟩ | ⟨hg, e', hs⟩ | ⟨hg, hb⟩
  · rw [hnat hg] at hn
    cases hn.1
  · exact hstr hg e' hs
  · exact hbytes hg hb

theorem slice_next_total {α : Type} (it : core.slice.iter.Iter α) :
    ∃ r, core.slice.iter.IteratorSliceIter.next it = Result.ok r := by
  unfold core.slice.iter.IteratorSliceIter.next
  split <;> exact ⟨_, rfl⟩

/-- The literal check answers when every name lookup returns. -/
theorem literal_has_occ_loop_total (names : Slice U32) {ev : env.Environment} (hun : NameMapTotal ev) :
    ∀ (k : Nat) (iter : core.slice.iter.Iter Str), (sliceRest iter).length = k →
      ∃ b, inductive.literal_has_occ_loop names iter ev = Result.ok b := by
  intro k
  induction k with
  | zero =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, -⟩ := slice_next_rest hr
    rw [List.length_eq_zero_iff.mp hk] at ho
    subst ho
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, List.head?_nil]
    exact ⟨false, rfl⟩
  | succ k ih =>
    intro iter hk
    obtain ⟨⟨o, iter1⟩, hr⟩ := slice_next_total iter
    obtain ⟨ho, hrest⟩ := slice_next_rest hr
    unfold inductive.literal_has_occ_loop
    rw [hr]
    simp only [bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o with
    | none => exact ⟨false, rfl⟩
    | some t =>
      have hk1 : (sliceRest iter1).length = k := by rw [hrest, List.length_tail, hk]; rfl
      simp only [env.Environment.impl.name_map, bind_ok]
      obtain ⟨o1, ho1⟩ := hun t
      rw [show storage.Map.get _ _ _ _ _ _ _ _ _ _ = Result.ok o1 from ho1, bind_ok]
      cases o1 with
      | none => exact ih iter1 hk1
      | some n =>
        dsimp only
        rw [Leap.Refinement.Levels.slice_contains_u32_spec, bind_ok]
        split
        · exact ⟨true, rfl⟩
        · exact ih iter1 hk1

/-- The literal check finds a literal name that resolves to one of the names. -/
theorem literal_has_occ_true {ev : env.Environment} {lits : Slice Str} {names : Slice U32}
    (hun : NameMapTotal ev)
    (hmem : ∃ t ∈ lits.val, ∃ n, nameGet ev t = Result.ok (some n) ∧ n ∈ names.val) :
    inductive.literal_has_occ ev lits names = Result.ok true := by
  unfold inductive.literal_has_occ SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
  simp only [bind_ok]
  obtain ⟨b, hb⟩ := literal_has_occ_loop_total names hun _ _ rfl
  rw [hb]
  have hspec := literal_has_occ_loop_spec names ev _ b hb
  simp only [sliceRest, List.drop_zero] at hspec
  rw [hspec.mpr hmem]

/-- A changed slot whose text is one of the literal names makes the literal check find the block. -/
theorem slot_changed_literal {k1 k3 : nbe.Known} {added : List U32} {E3names : Nat → Option Str}
    {ev ev3 : env.Environment} {lits : Slice Str} {names : Slice U32} (i : Nat) (text : Str)
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ E3names n.val = some text))
    (hslot3 : ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k3)[i]? = some (some m) → nameGet ev3 text = Result.ok (some m))
    (hget : ∀ K ∈ knownTexts, nameGet ev3 (toStr K) = nameGet ev (toStr K))
    (hun : NameMapTotal ev) (hadded : ∀ n ∈ added, n ∈ names.val)
    (ht : (knownTexts.map toStr)[i]? = some text) (hlit : text ∈ lits.val)
    {o1 o3 : Option U32} (h1 : (knownOptions k1)[i]? = some o1) (h3 : (knownOptions k3)[i]? = some o3)
    (hne : o3 ≠ o1) : inductive.literal_has_occ ev lits names = Result.ok true := by
  rcases hcls i text o1 o3 ht h1 h3 with h | ⟨-, n, hn, rfl, -⟩
  · exact absurd h hne
  · have hg := hslot3 i text n ht h3
    obtain ⟨K, hK, rfl⟩ : ∃ K, knownTexts[i]? = some K ∧ toStr K = text := by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at ht
      exact ht
    rw [hget K (List.mem_of_getElem? hK)] at hg
    exact literal_has_occ_true hun ⟨_, hlit, n, hg, hadded n hn⟩

/-- When the gate opens a literal kind, the literal check over the block's names finds that kind. -/
theorem stageGate_literal {k1 k3 : nbe.Known} {added : List U32} {E3names : Nat → Option Str}
    {ev ev3 : env.Environment} {names : Slice U32}
    (hcls : ∀ (i : Nat) text o1 o3, (knownTexts.map toStr)[i]? = some text → (knownOptions k1)[i]? = some o1 →
      (knownOptions k3)[i]? = some o3 →
      o3 = o1 ∨ (o1 = none ∧ ∃ n ∈ added, o3 = some n ∧ E3names n.val = some text))
    (hslot3 : ∀ (i : Nat) (text : Str) (m : U32), (knownTexts.map toStr)[i]? = some text →
      (knownOptions k3)[i]? = some (some m) → nameGet ev3 text = Result.ok (some m))
    (hget : ∀ K ∈ knownTexts, nameGet ev3 (toStr K) = nameGet ev (toStr K))
    (hun : NameMapTotal ev) (hadded : ∀ n ∈ added, n ∈ names.val) :
    ((stageGate k1 k3).nat = true →
      inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) names = Result.ok true) ∧
    ((stageGate k1 k3).str = true →
      inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) names = Result.ok true) ∧
    ((stageGate k1 k3).byteArray = true →
      inductive.literal_has_occ ev (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) names = Result.ok true) := by
  have go {spells : List Lean.Name} {slots : List (Option U32)} (lits : Slice Str)
      (hlits : lits.val = spells.map (fun nm : Lean.Name => toStr (nm.toStringWithSep "." false)))
      (h : ChangedSlot k1 k3 spells slots) : inductive.literal_has_occ ev lits names = Result.ok true := by
    obtain ⟨i, nm, o1, o3, mem, _, text, h1, h3, ne⟩ := h
    exact slot_changed_literal i (toStr (nm.toStringWithSep "." false)) hcls hslot3 hget hun hadded
      (by simp [text]) (by rw [hlits]; exact List.mem_map_of_mem mem) h1 h3 ne
  exact ⟨fun h => go _ (by unfold term.NAT_LITERAL_NAMES; rfl) (stageGate_nat h),
    fun h => go _ (by unfold term.STRING_LITERAL_NAMES; rfl) (stageGate_str h),
    fun h => go _ (by unfold term.BYTE_ARRAY_LITERAL_NAMES; rfl) (stageGate_bytes h)⟩

/-- A constructor type that `inductive::uniform` accepted holds no literal of a kind the literal check finds in
the block. -/
theorem uniform_gate_noLit {t t' : term.Terms} {ev : env.Environment} {names : alloc.vec.Vec U32}
    {levels : List U32} {np : Nat} {ty : U32} {g : LitGate}
    (hU : ∀ raw, RawTermDenotes (termCell t.scope) ty raw →
      Uniform names.val levels np
        (inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false)
        (inductive.literal_has_occ ev (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
          Result.ok false) 0 raw)
    (hcl : TermClosed t ty) (hx : TermArenasExtend t.scope t'.scope)
    (hnat : g.nat = true →
      inductive.literal_has_occ ev (Array.to_slice term.NAT_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
        Result.ok true)
    (hstr : g.str = true →
      inductive.literal_has_occ ev (Array.to_slice term.STRING_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
        Result.ok true)
    (hbytes : g.byteArray = true →
      inductive.literal_has_occ ev (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) (alloc.vec.Vec.deref names) =
        Result.ok true) :
    ∀ rc, RawTermDenotes (termCell t'.scope) ty rc → ¬ RawHasLit g rc := by
  intro rc hrc hl
  obtain ⟨raw, hraw, -⟩ := hcl
  cases RawTermDenotes.functional hrc (RawTermDenotes.mono hx.cells hraw)
  rcases Uniform.hasLit (hU rc hraw) hl with ⟨hg, hok⟩ | ⟨hg, hok⟩ | ⟨hg, hok⟩
  · rw [hnat hg] at hok
    cases Result.ok_injective hok
  · rw [hstr hg] at hok
    cases Result.ok_injective hok
  · rw [hbytes hg] at hok
    cases Result.ok_injective hok

/-- A scoped telescope's binder types reach only the allowed locals and earlier binders. -/
theorem TeleScoped.frees : ∀ {F : Nat → Prop} {qs : List (U32 × RawTerm)}, TeleScoped F qs →
    ∀ k (hk : k < qs.length) i, RawFree (qs[k]'hk).2 i → F i ∨ ∃ j, ∃ hj : j < k, (qs[j]'(by omega)).1.val = i
  | _, [], _, k, hk, _, _ => absurd hk (by simp)
  | F, q :: qs, ⟨h1, h2⟩, k, hk, i, hi => by
    cases k with
    | zero =>
      obtain ⟨u, rfl, hu⟩ := RawFree.freeIn hi
      exact .inl (h1 u hu)
    | succ k =>
      rcases TeleScoped.frees h2 k (by simpa using hk) i hi with h | ⟨j, hj, hji⟩
      · rcases h with h | h
        · exact .inl h
        · exact .inr ⟨0, by omega, h.symm⟩
      · exact .inr ⟨j + 1, by omega, hji⟩

end Layered.Check
