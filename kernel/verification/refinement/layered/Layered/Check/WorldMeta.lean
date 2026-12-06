import Layered.Terms.Meta
import Layered.Nbe.Physical.Inv

/-!
# Worlds over the Term Arena: Metadata Fields

For a world whose nodes are the engine's term arena, the metadata fields of `WorldMatches` follow
from the exact metadata of the term store (`ArenasOK`): loose indices give `Avoids`, the free
bound gives `HasFree`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {W : World} {nodes : Nat → Option expr_ast.Node}

theorem node_of_world
    (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x)
    {e : U32} {raw : RawTerm} {n : expr_ast.Node} (hr : RawTermDenotes nodes e raw)
    (hc : W.node e = some n) : nodes e.val = some n := by
  obtain ⟨n0, h0⟩ : ∃ n0, nodes e.val = some n0 := by cases hr <;> exact ⟨_, ‹_›⟩
  rw [hW _ _ h0] at hc
  cases hc
  exact h0

theorem avoids_of_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ i, ¬ raw.Occurs i → Avoids W e i := by
  intro e raw h
  induction h with
  | bound hc => intro i hi; exact .bound (hW _ _ hc) (fun h => hi h)
  | free hc => intro i _; exact .free (hW _ _ hc)
  | sort hc => intro i _; exact .sort (hW _ _ hc)
  | const hc => intro i _; exact .const (hW _ _ hc)
  | app hc _ _ ihf iha =>
    intro i hi
    exact .app (hW _ _ hc) (ihf i (fun h => hi (.inl h))) (iha i (fun h => hi (.inr h)))
  | lam hc _ _ iht ihb =>
    intro i hi
    exact .lam (hW _ _ hc) (iht i (fun h => hi (.inl h))) (ihb (i + 1) (fun h => hi (.inr h)))
  | pi hc _ _ iht ihb =>
    intro i hi
    exact .pi (hW _ _ hc) (iht i (fun h => hi (.inl h))) (ihb (i + 1) (fun h => hi (.inr h)))
  | letE hc _ _ _ iht ihv ihb =>
    intro i hi
    exact .letE (hW _ _ hc) (iht i (fun h => hi (.inl h)))
      (ihv i (fun h => hi (.inr (.inl h)))) (ihb (i + 1) (fun h => hi (.inr (.inr h))))
  | proj hc _ ihs => intro i hi; exact .proj (hW _ _ hc) (ihs i hi)
  | natLit hc => intro i _; exact .nat (hW _ _ hc)
  | strLit hc => intro i _; exact .str (hW _ _ hc)

theorem not_occurs_of_avoids (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {i : Nat}, Avoids W e i → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw →
      ¬ raw.Occurs i := by
  intro e i h
  induction h with
  | bound hc hne =>
    intro raw hr
    replace hc := node_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    exact hne
  | free hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | sort hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | const hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | nat hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | str hc => intro raw hr; replace hc := node_of_world hW hr hc; have := raw_inv hc hr; simp only [RawOfNode] at this; subst this; exact id
  | app hc _ _ ihf iha =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, ha⟩ := raw_inv hc hr
    rintro (h | h)
    · exact ihf hf h
    · exact iha ha h
  | lam hc _ _ iht ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rintro (h | h)
    · exact iht ht h
    · exact ihb hb h
  | pi hc _ _ iht ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, hb⟩ := raw_inv hc hr
    rintro (h | h)
    · exact iht ht h
    · exact ihb hb h
  | letE hc _ _ _ iht ihv ihb =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, hv, hb⟩ := raw_inv hc hr
    rintro (h | h | h)
    · exact iht ht h
    · exact ihv hv h
    · exact ihb hb h
  | proj hc _ ihs =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact fun h => ihs hs h

theorem hasFree_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32}, HasFree W e → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound := by
  intro e h
  induction h with
  | free hc =>
    intro raw hr; replace hc := node_of_world hW hr hc
    have := raw_inv hc hr; simp only [RawOfNode] at this; subst this
    simp [RawTerm.freeBound]
  | appL hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, hf, _⟩ := raw_inv hc hr
    have := ih hf; simp only [RawTerm.freeBound]; omega
  | appR hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rf, ra, rfl, _, ha⟩ := raw_inv hc hr
    have := ih ha; simp only [RawTerm.freeBound]; omega
  | lamD hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | lamB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | piD hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, ht, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | piB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rb, rfl, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | letT hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, ht, _, _⟩ := raw_inv hc hr
    have := ih ht; simp only [RawTerm.freeBound]; omega
  | letV hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, hv, _⟩ := raw_inv hc hr
    have := ih hv; simp only [RawTerm.freeBound]; omega
  | letB hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rt, rv, rb, rfl, _, _, hb⟩ := raw_inv hc hr
    have := ih hb; simp only [RawTerm.freeBound]; omega
  | proj hc _ ih =>
    intro raw hr; replace hc := node_of_world hW hr hc
    obtain ⟨rs, rfl, hs⟩ := raw_inv hc hr
    exact ih (raw := rs) hs

theorem hasFree_of_raw (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → 0 < raw.freeBound → HasFree W e := by
  intro e raw h
  induction h with
  | free hc => intro _; exact .free (hW _ _ hc)
  | @app _ _ _ rf _ hc _ _ ihf iha =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rf.freeBound
    · exact .appL (hW _ _ hc) (ihf h0)
    · exact .appR (hW _ _ hc) (iha (by omega))
  | @lam _ _ _ rt _ hc _ _ iht ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .lamD (hW _ _ hc) (iht h0)
    · exact .lamB (hW _ _ hc) (ihb (by omega))
  | @pi _ _ _ rt _ hc _ _ iht ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .piD (hW _ _ hc) (iht h0)
    · exact .piB (hW _ _ hc) (ihb (by omega))
  | @letE _ _ _ _ rt rv _ hc _ _ _ iht ihv ihb =>
    intro hp; simp only [RawTerm.freeBound] at hp
    by_cases h0 : 0 < rt.freeBound
    · exact .letT (hW _ _ hc) (iht h0)
    · by_cases h1 : 0 < rv.freeBound
      · exact .letV (hW _ _ hc) (ihv h1)
      · exact .letB (hW _ _ hc) (ihb (by omega))
  | proj hc _ ihs => intro hp; exact .proj (hW _ _ hc) (ihs hp)
  | _ => intro hp; simp [RawTerm.freeBound] at hp

private theorem slice_get_eq {α : Type} {s : Slice α} {i : Usize} {o : Option α}
    (h : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok o) :
    o = s.val[i.val]? := by
  unfold core.slice.Slice.get core.slice.index.SliceIndexUsizeSlice at h
  dsimp only at h
  unfold core.slice.index.Usize.get at h
  exact (Result.ok_injective h).symm

/-- The engine's metadata overlay agrees with its term arena. -/
def MetaOverlayOK (en : nbe.Engine) : Prop :=
  ∀ k x, en.«meta».val[k]? = some x → arenaCell en.t.scope.«meta» k = some x

/-- A metadata read through the engine's view is exact for the term the handle decodes to. -/
theorem view_meta_exact {en : nbe.Engine} (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en)
    {vw : nbe.View} {e : U32} {m : scope_backend.Meta} (hvw : nbe.Engine.view en = ok vw)
    (hm : nbe.View.impl.meta vw e = ok m) :
    arenaCell en.t.scope.«meta» e.val = some m ∧
      ∃ raw, RawTermDenotes (arenaCell en.t.scope.nodes) e raw ∧ MetaExact m raw := by
  unfold nbe.Engine.view at hvw
  cases Result.ok_injective hvw
  unfold nbe.View.impl.meta at hm
  simp only [lift, bind_ok] at hm
  obtain ⟨o, ho, hm⟩ := bind_eq_ok hm
  have ho' := slice_get_eq ho
  rw [cast_usize_val] at ho'
  have hcell : arenaCell en.t.scope.«meta» e.val = some m := by
    cases o with
    | none =>
      obtain ⟨s, hs, hm⟩ := bind_eq_ok hm
      unfold term.Terms.Insts.CoreOpsDerefDerefStorage.deref at hs
      cases Result.ok_injective hs
      have := arena_index_cell hok.metasWF hm
      rwa [cast_usize_val] at this
    | some x =>
      cases Result.ok_injective hm
      exact hmb _ _ ho'.symm
  refine ⟨hcell, ?_⟩
  have hlt : e.val < arenaLen en.t.scope.nodes := by
    rw [← hok.len]; exact arenaCell_some_lt hok.metasWF hcell
  obtain ⟨raw, hraw⟩ := hok.decodes e hlt
  exact ⟨raw, hraw, hok.exact e m raw hcell hraw⟩

variable {en : nbe.Engine}

theorem world_metaShortBound (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta) (sb : U16),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      scope_backend.Meta.impl.short_bound m = ok sb → sb = 0#u16 → ∀ i, Avoids W e i := by
  intro vw e m sb hvw hm hsb h0 i
  unfold scope_backend.Meta.impl.short_bound at hsb
  cases Result.ok_injective hsb
  obtain ⟨_, raw, hraw, hex⟩ := view_meta_exact hok hmb hvw hm
  have hne : m.short_bound ≠ core.num.U16.MAX := by
    rw [h0]; intro he; have := congrArg UScalar.val he; rw [u16max_val] at this; cases this
  have hl := hex.sbound hne
  rw [h0] at hl
  exact avoids_of_raw hW hraw i (fun ho => by have := RawTerm.occurs_lt raw i ho; simp at hl; omega)

theorem world_metaKeySupportClosed (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      m.key_support = .Closed → ∀ i, Avoids W e i := by
  intro vw e m hvw hm hks
  obtain ⟨_, raw, hraw, hex⟩ := view_meta_exact hok hmb hvw hm
  exact world_metaShortBound hW hok hmb vw e m m.short_bound hvw hm rfl (hex.closed.mp hks)

theorem world_metaKeySupportMasked (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      m.key_support = .Masked → ∀ i, ¬ Avoids W e i →
        i < 64 ∧ m.support_or_bound.val.testBit i = true := by
  intro vw e m hvw hm hks i hav
  obtain ⟨_, raw, hraw, hex⟩ := view_meta_exact hok hmb hvw hm
  obtain ⟨hsb, hsob⟩ := hex.masked hks
  have hocc : raw.Occurs i := by
    by_contra hno
    exact hav (avoids_of_raw hW hraw i hno)
  exact (hex.mask hsb hsob i).mpr hocc

theorem world_metaMask (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta) (bits : U64),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      scope_backend.Meta.mask m = ok bits → bits ≠ scope_backend.ALL_VARIABLES →
      ∀ i, (i < 64 ∧ bits.val.testBit i = true) ↔ ¬ Avoids W e i := by
  intro vw e m bits hvw hm hbits hne i
  obtain ⟨_, raw, hraw, hex⟩ := view_meta_exact hok hmb hvw hm
  have hmk := hex.mask_ok hbits hne i
  rw [hmk]
  exact ⟨fun ho hav => not_occurs_of_avoids hW hav hraw ho,
    fun hav => by by_contra hno; exact hav (avoids_of_raw hW hraw i hno)⟩

theorem world_metaShortBoundLe (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta) (sb : U16),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      scope_backend.Meta.impl.short_bound m = ok sb → sb ≤ 64#u16 →
      ∀ i, ¬ Avoids W e i → i < 64 := by
  intro vw e m sb hvw hm hsb hle i hav
  unfold scope_backend.Meta.impl.short_bound at hsb
  cases Result.ok_injective hsb
  obtain ⟨_, raw, hraw, hex⟩ := view_meta_exact hok hmb hvw hm
  have hle' : m.short_bound.val ≤ 64 := hle
  have hne : m.short_bound ≠ core.num.U16.MAX := fun he => by
    rw [he, u16max_val] at hle'; omega
  have hocc : raw.Occurs i := by
    by_contra hno
    exact hav (avoids_of_raw hW hraw i hno)
  have := RawTerm.occurs_lt raw i hocc
  rw [← hex.sbound hne] at this
  omega

private theorem view_free {vw : nbe.View} {e i : U32} (h : nbe.View.free vw e = ok i) :
    ∃ m, nbe.View.impl.meta vw e = ok m ∧ i = m.free := by
  unfold nbe.View.free at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  exact ⟨m, hm, (Result.ok_injective h).symm⟩

/-- `metaHasFree`: `View.has_free` checks `meta.free > 0` directly in every engine state. -/
theorem world_metaHasFree (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en)
    (hnodeLt : ∀ (vw : nbe.View) (e : U32) (n : expr_ast.Node),
      nbe.Engine.view en = ok vw → nbe.View.node vw e = ok n → e.val < arenaLen en.t.scope.nodes) :
    ∀ (vw : nbe.View) (e : U32) (b : Bool),
      nbe.Engine.view en = ok vw → nbe.View.has_free vw e = ok b → b = false →
      ((∃ m, nbe.View.impl.meta vw e = ok m) ∨ ∃ n, nbe.View.node vw e = ok n) → ¬ HasFree W e := by
  intro vw e b hvw hhf hb hread hfree
  have hlt : e.val < arenaLen en.t.scope.nodes := by
    rcases hread with ⟨m, hm⟩ | ⟨n, hn⟩
    · obtain ⟨hcell, _⟩ := view_meta_exact hok hmb hvw hm
      rw [← hok.len]
      exact arenaCell_some_lt hok.metasWF hcell
    · exact hnodeLt vw e n hvw hn
  have hvw' := hvw
  unfold nbe.Engine.view at hvw'
  cases Result.ok_injective hvw'
  unfold nbe.View.has_free at hhf
  obtain ⟨i, hi, hhf⟩ := bind_eq_ok hhf
  cases Result.ok_injective hhf
  obtain ⟨raw, hraw⟩ := hok.decodes e hlt
  have hpos := hasFree_raw hW hfree hraw
  obtain ⟨m, hm, rfl⟩ := view_free hi
  obtain ⟨hcell, _⟩ := view_meta_exact hok hmb rfl hm
  have h0 : ¬ (0#u32 < m.free) := by simpa using hb
  apply h0
  change 0 < m.free.val
  rw [hok.free e m raw hcell hraw]
  exact hpos

theorem world_metaHasFreeTrue (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en) :
    ∀ (vw : nbe.View) (e : U32),
      nbe.Engine.view en = ok vw → nbe.View.has_free vw e = ok true → HasFree W e := by
  intro vw e hvw hhf
  have hvw' := hvw
  unfold nbe.Engine.view at hvw'
  cases Result.ok_injective hvw'
  unfold nbe.View.has_free at hhf
  obtain ⟨i, hi, hhf⟩ := bind_eq_ok hhf
  obtain ⟨m, hm, rfl⟩ := view_free hi
  obtain ⟨hcell, raw, hraw, hex⟩ := view_meta_exact hok hmb rfl hm
  have hpos : 0 < m.free.val := by simpa using (Result.ok_injective hhf).symm
  rw [hex.free] at hpos
  exact hasFree_of_raw hW hraw hpos

/-! ### Polymorphism -/

theorem closed_eval {levels : Nat → Option level_ast.Univ} :
    ∀ {l : U32}, LevelClosedA levels l → ∃ u, LvlEval levels l u ∧ Lvl.AllowedIn [] u := by
  intro l h
  induction h with
  | zero hc => exact ⟨_, .zero hc, fun _ _ _ => rfl⟩
  | succ hc _ ih =>
    obtain ⟨u, hu, ha⟩ := ih
    exact ⟨_, .succ hc hu, fun φ₁ φ₂ hag => by simp [Lvl.succ, ha φ₁ φ₂ hag]⟩
  | max hc _ _ iha ihb =>
    obtain ⟨u, hu, hau⟩ := iha
    obtain ⟨v, hv, hav⟩ := ihb
    exact ⟨_, .max hc hu hv, fun φ₁ φ₂ hag => by simp [Lvl.max, hau φ₁ φ₂ hag, hav φ₁ φ₂ hag]⟩
  | imax hc _ _ iha ihb =>
    obtain ⟨u, hu, hau⟩ := iha
    obtain ⟨v, hv, hav⟩ := ihb
    exact ⟨_, .imax hc hu hv, fun φ₁ φ₂ hag => by simp [Lvl.imax, hau φ₁ φ₂ hag, hav φ₁ φ₂ hag]⟩

theorem closed_usesOnly {levels : Nat → Option level_ast.Univ}
    (hsrc : ∀ (l : U32) x, levels l.val = some x → W.srcLevel l = some x) :
    ∀ {l : U32}, LevelClosedA levels l → W.LevelUsesOnly l [] := by
  intro l h
  induction h with
  | zero hc => exact .zero (hsrc _ _ hc)
  | succ hc _ ih => exact .succ (hsrc _ _ hc) ih
  | max hc _ _ iha ihb => exact .max (hsrc _ _ hc) iha ihb
  | imax hc _ _ iha ihb => exact .imax (hsrc _ _ hc) iha ihb

private theorem level_of_closed {levels : Nat → Option level_ast.Univ}
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u) {l : U32} (h : LevelClosedA levels l) :
    ∃ u, W.level l = some u ∧ Lvl.AllowedIn [] u := by
  obtain ⟨u, hu, ha⟩ := closed_eval h
  exact ⟨u, hlv l u hu, ha⟩

private theorem mapM_closed {levels : Nat → Option level_ast.Univ}
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u) :
    ∀ (xs : List U32), (∀ l ∈ xs, LevelClosedA levels l) →
      ∃ ls, xs.mapM W.level = some ls ∧ ∀ u ∈ ls, Lvl.AllowedIn [] u
  | [], _ => ⟨[], rfl, fun _ h => by cases h⟩
  | x :: xs, h => by
    obtain ⟨u, hu, ha⟩ := level_of_closed hlv (h x (.head _))
    obtain ⟨ls, hls, hall⟩ := mapM_closed hlv xs (fun l hl => h l (.tail _ hl))
    refine ⟨u :: ls, by simp [List.mapM_cons, hu, hls], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact hall v hv

theorem mono_of_raw {levels : Nat → Option level_ast.Univ}
    (hW : ∀ (e : U32) x, nodes e.val = some x → W.node e = some x)
    (hlv : ∀ l u, LvlEval levels l u → W.level l = some u)
    (hsrc : ∀ (l : U32) x, levels l.val = some x → W.srcLevel l = some x) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw →
      raw.LevelsOK (LevelClosedA levels) → raw.freeBound = 0 → TermMonomorphic W e := by
  intro e raw h
  induction h with
  | bound hc => intro _ _; exact .bound (hW _ _ hc)
  | free hc => intro _ hf; simp [RawTerm.freeBound] at hf
  | sort hc =>
    intro hl _
    obtain ⟨u, hu, ha⟩ := level_of_closed hlv hl
    exact .sort (hW _ _ hc) hu ha (closed_usesOnly hsrc hl)
  | @const e nm us hc =>
    intro hl _
    obtain ⟨ls, hls, hall⟩ := mapM_closed hlv _ hl
    exact .const (hW _ _ hc) hls hall (fun j hj => closed_usesOnly hsrc (hl j hj))
  | app hc _ _ ihf iha =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .app (hW _ _ hc) (ihf hl.1 (by omega)) (iha hl.2 (by omega))
  | lam hc _ _ iht ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .lam (hW _ _ hc) (iht hl.1 (by omega)) (ihb hl.2 (by omega))
  | pi hc _ _ iht ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .pi (hW _ _ hc) (iht hl.1 (by omega)) (ihb hl.2 (by omega))
  | letE hc _ _ _ iht ihv ihb =>
    intro hl hf; simp only [RawTerm.freeBound] at hf
    exact .letE (hW _ _ hc) (iht hl.1 (by omega)) (ihv hl.2.1 (by omega))
      (ihb hl.2.2 (by omega))
  | proj hc _ ihs => intro hl hf; exact .proj (hW _ _ hc) (ihs hl hf)
  | natLit hc => intro _ _; exact .nat (hW _ _ hc)
  | strLit hc => intro _ _; exact .str (hW _ _ hc)

theorem world_metaPolymorphic (hW : ∀ (e : U32) x, arenaCell en.t.scope.nodes e.val = some x → W.node e = some x)
    (hok : TermStoreOK en.t.u.levels en.t.scope) (hmb : MetaOverlayOK en)
    (hlv : ∀ l u, LvlEval (arenaCell en.t.u.levels) l u → W.level l = some u)
    (hsrc : ∀ (l : U32) x, arenaCell en.t.u.levels l.val = some x → W.srcLevel l = some x) :
    ∀ (vw : nbe.View) (e : U32) (m : scope_backend.Meta),
      nbe.Engine.view en = ok vw → nbe.View.impl.meta vw e = ok m →
      m.polymorphic = false → ¬ HasFree W e → TermMonomorphic W e := by
  intro vw e m hvw hm hp hnf
  obtain ⟨hcell, raw, hraw, _⟩ := view_meta_exact hok hmb hvw hm
  have hfb : raw.freeBound = 0 := by
    by_contra hne
    exact hnf (hasFree_of_raw hW hraw (by omega))
  exact mono_of_raw hW hlv hsrc hraw (hok.poly e m raw hcell hraw hp) hfb

end Layered.Check
