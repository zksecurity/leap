import Layered.Check.NameScoping
import Layered.Check.QuoteInv
import Layered.Nbe.LitRaw

/-!
# String-free engine locals

The raw terms of a term store and the engine locals whose types and values hold no string literal. With scoped
locals they give the string-free local table the literal transport reads.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Terms
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem Unannotates.lit {unary binary : List (Option U32)} {r r' : RawTerm} (h : Unannotates unary binary r r')
    {g : LitGate} : (RawHasLit g r' → RawHasLit g r) ∧ ∀ i, RawFree r' i → RawFree r i := by
  induction h with
  | done _ _ => exact ⟨id, fun _ h => h⟩
  | unary _ _ ih => exact ⟨fun h => .inr (ih.1 h), fun i h => .inr (ih.2 i h)⟩
  | binary _ _ ih => exact ⟨fun h => .inl (.inr (ih.1 h)), fun i h => .inl (.inr (ih.2 i h))⟩


/-- Term `e` decodes to a raw term holding no string literal. -/
def RawLit (nodes : scope_backend.Storage) (e : U32) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ ¬ RawHasLit strGate raw

/-- The engine locals at indices allowed by `F` have types and values holding no string literal. -/
def LocalsLit (nodes : scope_backend.Storage) (locals : List (U32 × Option U32)) (F : Nat → Prop) :
    Prop :=
  ∀ k ty val, locals[k]? = some (ty, val) → F k → RawLit nodes ty ∧ ∀ e, val = some e → RawLit nodes e

theorem RawLit.mono {nodes nodes' : scope_backend.Storage} {e : U32} (h : RawLit nodes e)
    (hx : TermArenasExtend nodes nodes') : RawLit nodes' e := by
  obtain ⟨raw, hr, hl⟩ := h
  exact ⟨raw, hr.mono hx.cells, hl⟩
theorem RawLit.of_raw {nodes : scope_backend.Storage} {e : U32} {raw : RawTerm} (h : RawLit nodes e)
    (hr : RawTermDenotes (termCell nodes) e raw) : ¬ RawHasLit strGate raw := by
  obtain ⟨raw', hr', hl⟩ := h
  rw [RawTermDenotes.functional hr hr']
  exact hl

/-- A scoped string-free term holds no string literal in the engine's world. -/
theorem RawLit.litTerm {en : nbe.Engine} {e : U32} {F : Nat → Prop} (hR : RawScoped en.t.scope e F)
    (hL : RawLit en.t.scope e) : LitTerm (engineWorld en) strGate F e := by
  obtain ⟨raw, hr, hf⟩ := hR
  refine Layered.Nbe.RawTermDenotes.litTerm (fun _ => rfl) hr (hL.of_raw hr) fun i hi => ?_
  obtain ⟨u, rfl, hu⟩ : ∃ u : U32, u.val = i ∧ FreeIn u raw := by
    clear hf hL hr
    induction raw generalizing i with
    | free fv => exact ⟨fv, hi, rfl⟩
    | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
      rcases hi with hi | hi
      · obtain ⟨u, hu, h⟩ := ihf i hi; exact ⟨u, hu, .inl h⟩
      · obtain ⟨u, hu, h⟩ := iha i hi; exact ⟨u, hu, .inr h⟩
    | letE t v b iht ihv ihb =>
      rcases hi with hi | hi | hi
      · obtain ⟨u, hu, h⟩ := iht i hi; exact ⟨u, hu, .inl h⟩
      · obtain ⟨u, hu, h⟩ := ihv i hi; exact ⟨u, hu, .inr (.inl h)⟩
      · obtain ⟨u, hu, h⟩ := ihb i hi; exact ⟨u, hu, .inr (.inr h)⟩
    | proj _ _ s ih => exact ih i hi
    | bound _ | sort _ | const _ _ | natLit _ | strLit _ => exact hi.elim
  exact hf u hu

/-- A term that holds no string literal in the engine's world decodes to a string-free raw term. -/
theorem RawLit.of_litTerm {en : nbe.Engine} {e : U32} {F : Nat → Prop} {raw : RawTerm}
    (hr : RawTermDenotes (termCell en.t.scope) e raw) (h : LitTerm (engineWorld en) strGate F e) :
    RawLit en.t.scope e :=
  ⟨raw, hr, fun hl => h.1 (Layered.Nbe.RawTermDenotes.termHasLit hr hl)⟩

theorem LocalsLit.grow {a b : scope_backend.Storage} {L L' : List (U32 × Option U32)} {F : Nat → Prop}
    (h : LocalsLit a L F) (hx : TermArenasExtend a b) (hl : ∃ added, L' = L ++ added) (hF : ∀ i, F i → i < L.length) :
    LocalsLit b L' F := by
  obtain ⟨added, rfl⟩ := hl
  intro k ty val hk hFk
  rw [List.getElem?_append_left (hF k hFk)] at hk
  obtain ⟨h1, h2⟩ := h k ty val hk hFk
  exact ⟨h1.mono hx, fun e he => (h2 e he).mono hx⟩

theorem LocalsLit.push {a : scope_backend.Storage} {L : List (U32 × Option U32)} {F : Nat → Prop}
    {ty : U32} (h : LocalsLit a L F) (hty : RawLit a ty) :
    LocalsLit a (L ++ [(ty, none)]) (fun i => F i ∨ i = L.length) := by
  intro k ty' val hk hFk
  by_cases hkl : k < L.length
  · rw [List.getElem?_append_left hkl] at hk
    exact h k ty' val hk (hFk.resolve_right (by omega))
  · rw [List.getElem?_append_right (by omega)] at hk
    have hk0 : k - L.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simp at this
      omega
    rw [hk0] at hk
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    exact ⟨hty, fun e he => by cases he⟩

theorem LocalsLit.mono {nodes : scope_backend.Storage} {L : List (U32 × Option U32)}
    {F F' : Nat → Prop} (h : LocalsLit nodes L F) (hF : ∀ i, F' i → F i) : LocalsLit nodes L F' :=
  fun k ty val hk hFk => h k ty val hk (hF k hFk)

/-- The ghost locals of an engine whose scoped locals hold no string literal hold none, as the evaluations of their
types and values. -/
theorem litTable_of_locals {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {F : Nat → Prop}
    (hinv : Inv (engineWorld en) G Δ en) (hW : LitWorld (engineWorld en) strGate (fun _ => False))
    (hs : LocalsScoped en.t.scope en.locals.val F) (hlit : LocalsLit en.t.scope en.locals.val F) :
    LitTable (engineWorld en) strGate F G.locals Δ.context := by
  have hk : ∀ k, ∀ lid l, G.locals Δ.context lid = some l → l.index = k → F k →
      LitVal (engineWorld en) strGate (fun i => F i ∧ i < k) l.ty ∧
        ∀ e, l.value = some e → LitTerm (engineWorld en) strGate (fun i => F i ∧ i < k) e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro lid l hl hlk hFk
      obtain ⟨tyExpr, hget, hev⟩ := hinv.extra.openLocals lid l hl
      rw [hlk] at hget
      obtain ⟨hty, hval⟩ := hs k tyExpr l.value hget hFk
      obtain ⟨lty, lval⟩ := hlit k tyExpr l.value hget hFk
      have hT : LitTable (engineWorld en) strGate (fun i => F i ∧ i < k) G.locals Δ.context := by
        intro lid' l' hl' hF'
        obtain ⟨h1, h2⟩ := ih l'.index hF'.2 lid' l' hl' rfl hF'.1
        have hm : ∀ i, (F i ∧ i < l'.index) → F i ∧ i < k := fun i hi => ⟨hi.1, by omega⟩
        exact ⟨LitVal.mono hm h1, fun e he => LitTerm.mono hm (h2 e he)⟩
      have hev' := (Evidence.replays hev rfl) _ (⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩ :
        OFrame G.locals Δ (.dependent Δ.context) { Δ with locals := G.locals Δ.context })
      refine ⟨(Derives.lit_transport_of (knownAgrees_self_str _) (LitWorld.mono (fun _ h => h.elim) hW) hev'
        (hT.ctx ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (show LitInputs _ strGate _ (.eval CEnv.empty tyExpr l.ty) from
          ⟨litEnvFor_empty _ _ _ _, lty.litTerm hty⟩)).1, fun e he => (lval e he).litTerm (hval e he)⟩
  intro lid l hl hF
  obtain ⟨h1, h2⟩ := hk _ lid l hl rfl hF
  exact ⟨LitVal.mono (fun i hi => hi.1) h1, fun e he => LitTerm.mono (fun i hi => hi.1) (h2 e he)⟩

/-- The rows of an engine whose roots hold no string literal give a string-free world. -/
theorem litWorld_of_rows {en : nbe.Engine} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hE : EnvOK en.t en.env ctx rows)
    (hR : ∀ n d, rows n = some d → ∀ root ∈ declRoots d, RawLit en.t.scope root) :
    LitWorld (engineWorld en) strGate (fun _ => False) := by
  have hclosed : ∀ n d root, rows n = some d → root ∈ declRoots d → TermClosed en.t root →
      LitTerm (engineWorld en) strGate (fun _ => False) root := fun n d root hd hroot hcl => by
    obtain ⟨raw, hraw, hfb⟩ := hcl
    exact RawLit.litTerm ⟨raw, hraw, fun i hi => by have := freeIn_lt hi; omega⟩ (hR n d hd root hroot)
  intro n di hdi
  rw [engineWorld_decl_rows hE.table] at hdi
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hdi
  refine ⟨hclosed n d d.ty hd (List.mem_cons_self ..) (hE.tyClosed n d hd), fun v hints hk => ?_,
    fun np ni nm nmin rules k ind hk r hr => ?_⟩
  · change d.kind = _ at hk
    exact hclosed n d v hd (by simp [declRoots, hk]) (hE.valueClosed n d v hints hd hk).toTermClosed
  · change d.kind = _ at hk
    exact hclosed n d r.rhs hd (by simp [declRoots, hk]; exact .inr ⟨r, hr, rfl⟩)
      (hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hr)

end Layered.Check
