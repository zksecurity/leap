import Layered.Check.QuoteInv

/-!
# Names of Raw Terms Avoiding New Declarations

The declaration names a raw term mentions, and the transport of "avoids the names `S_new`" between raw
terms, term DAGs, engine locals and checker steps. Together with the free-local scoping of `Scoping`, a
term whose raw term avoids `S_new` and mentions only allowed locals is clean in a world that does not
declare `S_new` and whose builtins avoid it; quoting keeps both.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement hiding World
open Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

variable {scope : CheckScope}

variable {rows : U32 → Option env.Decl}

/-- The declaration name `c` occurs in a raw term, as a constant or as a projection's structure. -/
def ConstIn (c : U32) : RawTerm → Prop
  | .const n _ => n = c
  | .proj n _ s => n = c ∨ ConstIn c s
  | .app f a | .lam f a | .pi f a => ConstIn c f ∨ ConstIn c a
  | .letE t v b => ConstIn c t ∨ ConstIn c v ∨ ConstIn c b
  | _ => False

/-- Closing a free variable does not change the constants occurring in a raw term. -/
theorem constIn_close : ∀ {r : RawTerm} {x : U32} {d : Nat} {c : U32},
    ConstIn c (r.close x d) ↔ ConstIn c r
  | .bound _, _, _, _ => Iff.rfl
  | .free v, x, d, c => by
    unfold RawTerm.close
    split <;> simp [ConstIn]
  | .sort _, _, _, _ => Iff.rfl
  | .const _ _, _, _, _ => Iff.rfl
  | .app f a, x, d, c => by
    simp only [RawTerm.close, ConstIn, constIn_close (r := f), constIn_close (r := a)]
  | .lam t b, x, d, c => by
    simp only [RawTerm.close, ConstIn, constIn_close (r := t), constIn_close (r := b)]
  | .pi t b, x, d, c => by
    simp only [RawTerm.close, ConstIn, constIn_close (r := t), constIn_close (r := b)]
  | .letE t v b, x, d, c => by
    simp only [RawTerm.close, ConstIn, constIn_close (r := t), constIn_close (r := v),
      constIn_close (r := b)]
  | .proj _ _ s, x, d, c => by
    simp only [RawTerm.close, ConstIn, constIn_close (r := s)]
  | .natLit _, _, _, _ => Iff.rfl
  | .strLit _, _, _, _ | .byteArrayLit _, _, _, _ => Iff.rfl

/-- Constants of a left-folded application spine are those of the head or of an argument. -/
theorem constIn_foldl_app {f : RawTerm} {args : List RawTerm} {c : U32} :
    ConstIn c (args.foldl .app f) ↔ ConstIn c f ∨ ∃ a ∈ args, ConstIn c a := by
  induction args generalizing f with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, ih, ConstIn, List.mem_cons, exists_eq_or_imp]
    tauto

/-- The constants of `bindRaw lam xs b` are exactly those of the binder types in `xs` and of `b`. -/
theorem constIn_bindRaw {lam : Bool} {xs : List (U32 × RawTerm)} {b : RawTerm} {c : U32} :
    ConstIn c (bindRaw lam xs b) ↔ (∃ q ∈ xs, ConstIn c q.2) ∨ ConstIn c b := by
  induction xs with
  | nil => simp [bindRaw]
  | cons q rest ih =>
    constructor
    · intro hc
      have hstep : ConstIn c q.2 ∨ ConstIn c ((bindRaw lam rest b).close q.1 0) := by
        cases lam <;> exact hc
      rcases hstep with hq | hb
      · exact .inl ⟨q, List.mem_cons_self, hq⟩
      · rcases ih.mp (constIn_close.mp hb) with ⟨p, hp, hcp⟩ | hcb
        · exact .inl ⟨p, List.mem_cons_of_mem _ hp, hcp⟩
        · exact .inr hcb
    · intro hc
      have hstep : ConstIn c q.2 ∨ ConstIn c ((bindRaw lam rest b).close q.1 0) := by
        rcases hc with ⟨p, hp, hcp⟩ | hb
        · rcases List.mem_cons.mp hp with rfl | hmem
          · exact .inl hcp
          · exact .inr (constIn_close.mpr (ih.mpr (.inl ⟨p, hmem, hcp⟩)))
        · exact .inr (constIn_close.mpr (ih.mpr (.inr hb)))
      cases lam <;> exact hstep

theorem constIn_shift {c : U32} : ∀ {t : RawTerm} {k a : Nat}, ConstIn c (t.shift k a) → ConstIn c t
  | .bound _, _, _, h => by simp [RawTerm.shift, ConstIn] at h
  | .free _, _, _, h => h
  | .app _ _, _, _, h | .lam _ _, _, _, h | .pi _ _, _, _, h => by
    simp only [RawTerm.shift, ConstIn] at h ⊢
    exact h.imp constIn_shift constIn_shift
  | .letE _ _ _, _, _, h => by
    simp only [RawTerm.shift, ConstIn] at h ⊢
    exact h.imp constIn_shift (Or.imp constIn_shift constIn_shift)
  | .proj _ _ _, _, _, h => by simp only [RawTerm.shift, ConstIn] at h ⊢; exact h.imp id constIn_shift
  | .sort _, _, _, h | .const _ _, _, _, h | .natLit _, _, _, h | .strLit _, _, _, h | .byteArrayLit _, _, _, h => by
    simp only [RawTerm.shift] at h; exact h

/-- A name of a substitution is a name of the term or of a substituted argument. -/
theorem constIn_substBlock {c : U32} {args : List RawTerm} :
    ∀ {t : RawTerm} {d : Nat}, ConstIn c (t.substBlock args d) → ConstIn c t ∨ ∃ a ∈ args, ConstIn c a
  | .bound k, d, h => by
    simp only [RawTerm.substBlock] at h
    split at h
    · simp [ConstIn] at h
    · split at h
      · exact .inr ⟨_, List.getElem_mem _, constIn_shift h⟩
      · simp [ConstIn] at h
  | .free _, _, h => .inl h
  | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simp only [RawTerm.substBlock, ConstIn] at h ⊢
    rcases h with h | h
    · exact (constIn_substBlock h).imp .inl id
    · exact (constIn_substBlock h).imp .inr id
  | .letE _ _ _, _, h => by
    simp only [RawTerm.substBlock, ConstIn] at h ⊢
    rcases h with h | h | h
    · exact (constIn_substBlock h).imp .inl id
    · exact (constIn_substBlock h).imp (fun h => .inr (.inl h)) id
    · exact (constIn_substBlock h).imp (fun h => .inr (.inr h)) id
  | .proj _ _ _, _, h => by
    simp only [RawTerm.substBlock, ConstIn] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (constIn_substBlock h).imp .inr id
  | .sort _, _, h | .const _ _, _, h | .natLit _, _, h | .strLit _, _, h | .byteArrayLit _, _, h => by
    simp only [RawTerm.substBlock] at h; exact .inl h

section
variable {node : U32 → Option expr_ast.Node} {nodes : Nat → Option expr_ast.Node}

theorem cTermNames_of_constIn (hn : ∀ e, node e = nodes e.val) :
    ∀ {e : U32} {raw : RawTerm}, RawTermDenotes nodes e raw → ∀ {c : U32}, ConstIn c raw → CTermNames node e c := by
  intro e raw hr
  induction hr with
  | const h => intro c hc; simp only [ConstIn] at hc; subst hc; exact .const (by rw [hn]; exact h)
  | app h _ _ ihf iha =>
    intro c hc
    rcases hc with hc | hc
    · exact .appL (by rw [hn]; exact h) (ihf hc)
    · exact .appR (by rw [hn]; exact h) (iha hc)
  | lam h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .lamDom (by rw [hn]; exact h) (iht hc)
    · exact .lamBody (by rw [hn]; exact h) (ihb hc)
  | pi h _ _ iht ihb =>
    intro c hc
    rcases hc with hc | hc
    · exact .piDom (by rw [hn]; exact h) (iht hc)
    · exact .piBody (by rw [hn]; exact h) (ihb hc)
  | letE h _ _ _ iht ihv ihb =>
    intro c hc
    rcases hc with hc | hc | hc
    · exact .letTy (by rw [hn]; exact h) (iht hc)
    · exact .letVal (by rw [hn]; exact h) (ihv hc)
    · exact .letBody (by rw [hn]; exact h) (ihb hc)
  | proj h _ ihs =>
    intro c hc
    rcases hc with hc | hc
    · subst hc; exact .projOwner (by rw [hn]; exact h)
    · exact .projRecv (by rw [hn]; exact h) (ihs hc)
  | _ => intro c hc; simp [ConstIn] at hc

theorem constIn_of_cTermNames (hn : ∀ e, node e = nodes e.val) :
    ∀ {e c : U32}, CTermNames node e c → ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → ConstIn c raw := by
  intro e c h
  induction h with
  | const h0 =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all [ConstIn]
  | projOwner h0 =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all [ConstIn]
  | projRecv h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all [ConstIn]
  | appL h0 _ ih | appR h0 _ ih | lamDom h0 _ ih | lamBody h0 _ ih | piDom h0 _ ih | piBody h0 _ ih
  | letTy h0 _ ih | letVal h0 _ ih | letBody h0 _ ih =>
    intro raw hr
    rw [hn] at h0
    cases hr <;> simp_all [ConstIn]

end

/-! ### Terms and locals avoiding names -/

/-- A term of the arena whose raw term has every constant satisfying `P`. -/
def RawConstIn (nodes : scope_backend.Storage) (e : U32) (P : U32 → Prop) : Prop :=
  ∃ raw, RawTermDenotes (termCell nodes) e raw ∧ ∀ c, ConstIn c raw → P c

/-- The engine locals at indices allowed by `F` have types and values avoiding the names `S`. -/
def LocalsNamed (nodes : scope_backend.Storage) (locals : List (U32 × Option U32))
    (S : U32 → Bool) (F : Nat → Prop) : Prop :=
  ∀ k ty val, locals[k]? = some (ty, val) → F k → RawConstIn nodes ty (fun c => S c = false) ∧ ∀ e, val = some e → RawConstIn nodes e (fun c => S c = false)

/-- A world closed under its rows without the names `S`, whose builtins avoid `S`. -/
def NamesFresh (W : World) (S : U32 → Bool) : Prop :=
  WorldSubClosed (maskWorld W S) W S ∧ KnownClean W S ∧ StringKnownClean W S

theorem RawConstIn.mono {nodes nodes' : scope_backend.Storage} {e : U32} {P : U32 → Prop}
    (h : RawConstIn nodes e P) (hx : TermArenasExtend nodes nodes') : RawConstIn nodes' e P := by
  obtain ⟨raw, hr, hn⟩ := h
  exact ⟨raw, hr.mono hx.cells, hn⟩
theorem RawConstIn.of_raw {nodes : scope_backend.Storage} {e : U32} {raw : RawTerm} {P : U32 → Prop}
    (h : RawConstIn nodes e P) (hr : RawTermDenotes (termCell nodes) e raw) : ∀ c, ConstIn c raw → P c := by
  obtain ⟨raw', hr', hn⟩ := h
  rw [RawTermDenotes.functional hr hr']
  exact hn

theorem LocalsNamed.grow {a b : scope_backend.Storage} {L L' : List (U32 × Option U32)}
    {S : U32 → Bool} {F : Nat → Prop} (h : LocalsNamed a L S F) (hx : TermArenasExtend a b)
    (hl : ∃ added, L' = L ++ added) (hF : ∀ i, F i → i < L.length) : LocalsNamed b L' S F := by
  obtain ⟨added, rfl⟩ := hl
  intro k ty val hk hFk
  rw [List.getElem?_append_left (hF k hFk)] at hk
  obtain ⟨h1, h2⟩ := h k ty val hk hFk
  exact ⟨h1.mono hx, fun e he => (h2 e he).mono hx⟩

theorem LocalsNamed.push {a : scope_backend.Storage} {L : List (U32 × Option U32)}
    {S : U32 → Bool} {F : Nat → Prop} {ty : U32} (h : LocalsNamed a L S F)
    (hty : RawConstIn a ty (fun c => S c = false)) : LocalsNamed a (L ++ [(ty, none)]) S (fun i => F i ∨ i = L.length) := by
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

theorem LocalsNamed.add {nodes : scope_backend.Storage} {L : List (U32 × Option U32)}
    {S : U32 → Bool} {F : Nat → Prop} {k : Nat} {ty : U32} {val : Option U32} (h : LocalsNamed nodes L S F)
    (hk : L[k]? = some (ty, val)) (hty : RawConstIn nodes ty (fun c => S c = false)) (hval : ∀ e, val = some e → RawConstIn nodes e (fun c => S c = false)) :
    LocalsNamed nodes L S (fun i => F i ∨ i = k) := by
  intro k' ty' val' hk' hF'
  rcases hF' with hF' | rfl
  · exact h k' ty' val' hk' hF'
  · rw [hk] at hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
    exact ⟨hty, hval⟩

theorem LocalsScoped.add {nodes : scope_backend.Storage} {L : List (U32 × Option U32)}
    {F : Nat → Prop} {k : Nat} {ty : U32} {val : Option U32} (h : LocalsScoped nodes L F)
    (hk : L[k]? = some (ty, val)) (hty : RawScoped nodes ty (fun i => F i ∧ i < k))
    (hval : ∀ e, val = some e → RawScoped nodes e (fun i => F i ∧ i < k)) :
    LocalsScoped nodes L (fun i => F i ∨ i = k) := by
  intro k' ty' val' hk' hF'
  by_cases hFk : F k'
  · obtain ⟨h1, h2⟩ := h k' ty' val' hk' hFk
    have hm : ∀ i, (F i ∧ i < k') → (F i ∨ i = k) ∧ i < k' := fun i hi => ⟨.inl hi.1, hi.2⟩
    exact ⟨h1.mono (TermArenasExtend.refl _) hm, fun e he => (h2 e he).mono (TermArenasExtend.refl _) hm⟩
  · obtain rfl := hF'.resolve_left hFk
    rw [hk] at hk'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
    have hm : ∀ i, (F i ∧ i < k') → (F i ∨ i = k') ∧ i < k' := fun i hi => ⟨.inl hi.1, hi.2⟩
    exact ⟨hty.mono (TermArenasExtend.refl _) hm, fun e he => (hval e he).mono (TermArenasExtend.refl _) hm⟩
theorem LocalsNamed.mono {nodes : scope_backend.Storage} {L : List (U32 × Option U32)}
    {S : U32 → Bool} {F F' : Nat → Prop} (h : LocalsNamed nodes L S F) (hF : ∀ i, F' i → F i) :
    LocalsNamed nodes L S F' := fun k ty val hk hFk => h k ty val hk (hF k hFk)

theorem NamesFresh.none {en : nbe.Engine} {ctx : synthetic.Context} (hE : EnvOK en.t en.env ctx rows) :
    NamesFresh (engineWorld en) (fun _ => false) :=
  ⟨(worldSubClosed_engine hE).masked, knownClean_none _, stringKnownClean_none _⟩

/-- The world of an engine keeps its closure without `S` while its node arena grows over closed rows. -/
theorem NamesFresh.engine {en en' : nbe.Engine} {S : U32 → Bool} {ctx : synthetic.Context}
    (h : NamesFresh (engineWorld en) S) (hE : EnvOK en.t en.env ctx rows) (henv : en'.env = en.env)
    (hkn : en'.known = en.known) (hx : TermArenasExtend en.t.scope en'.t.scope) :
    NamesFresh (engineWorld en') S := by

  have hv : nbe.View.decl (engineView en') = nbe.View.decl (engineView en) := by
    funext n
    simp only [nbe.View.decl, engineView, henv]
  have hdeclE : (engineWorld en').decl = (engineWorld en).decl := by
    simp only [engineWorld]
    rw [hv]
  have hdecl : (maskWorld (engineWorld en') S).decl = (maskWorld (engineWorld en) S).decl := by
    simp only [maskWorld, hdeclE]
  have hun : ∀ n d, (maskWorld (engineWorld en) S).decl n = some d → (engineWorld en).decl n = some d := by
    intro n d hd
    simp only [maskWorld] at hd
    split at hd
    · cases hd
    · exact hd
  have hk : (engineWorld en').known = (engineWorld en).known := by simp only [engineWorld, hkn]
  have hxn : ∀ e n, (engineWorld en).node e = some n → (engineWorld en').node e = some n :=
    fun e n hc => hx.cells _ _ hc
  obtain ⟨hW, ⟨k1, k2, k3, k4, k5⟩, hstr⟩ := h
  have hcl : ∀ e raw, RawTermDenotes (termCell en.t.scope) e raw →
      CleanTerm (engineWorld en) S (fun _ => False) e → CleanTerm (engineWorld en') S (fun _ => False) e :=
    fun e raw hr hc => hc.mono_nodes hxn (fun _ => rfl) hr hk
  have hrty : ∀ n d, (maskWorld (engineWorld en) S).decl n = some d →
      ∃ raw, RawTermDenotes (termCell en.t.scope) d.ty raw :=
    fun n d hd => by
      obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table (hun n d hd)
      obtain ⟨raw, hraw, -⟩ := hE.tyClosed n d' hr
      exact ⟨raw, hraw⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl, fun n hn => by simp [maskWorld, hn], fun n hn => by simp [maskWorld, hn],
      fun n d m hd he => ?_, fun n d hd => ?_, fun n d val hints hd hs hk' => ?_,
      fun n d np ni nm nmin rules k ind r hd hk' hm => ?_⟩, ?_, ?_⟩
  · rw [hdecl] at hd
    refine hW.row_closed n d m hd ?_
    cases he with
    | ty hd' hc =>
      rw [hdecl] at hd'
      obtain ⟨raw, hr⟩ := hrty _ _ hd'
      exact .ty hd' (cTermNames_back hxn (fun _ => rfl) hc hr)
    | defVal hd' hs hk'' hc =>
      rw [hdecl] at hd'
      obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table (hun _ _ hd')
      obtain ⟨raw, hraw, -⟩ := hE.valueClosed _ d' _ _ hr hk''
      exact .defVal hd' hs hk'' (cTermNames_back hxn (fun _ => rfl) hc hraw)
    | recRuleCtor hd' hk'' hm => rw [hdecl] at hd'; exact .recRuleCtor hd' hk'' hm
    | recRuleRhs hd' hk'' hm hc =>
      rw [hdecl] at hd'
      obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table (hun _ _ hd')
      obtain ⟨raw, hraw, -⟩ := hE.rhsClosed _ d' _ _ _ _ _ _ _ _ hr hk'' hm
      exact .recRuleRhs hd' hk'' hm (cTermNames_back hxn (fun _ => rfl) hc hraw)
    | ctorInduct hd' hk'' => rw [hdecl] at hd'; exact .ctorInduct hd' hk''
    | recInduct hd' hk'' => rw [hdecl] at hd'; exact .recInduct hd' hk''
    | indCtor hd' hk'' hc => rw [hdecl] at hd'; exact .indCtor hd' hk'' hc
    | indAll hd' hk'' hc => rw [hdecl] at hd'; exact .indAll hd' hk'' hc
  · rw [hdecl] at hd
    obtain ⟨raw, hr⟩ := hrty _ _ hd
    exact hcl _ raw hr (hW.decl_ty_clean n d hd)
  · rw [hdecl] at hd
    have hc := hW.decl_def_clean n d val hints hd hs hk'
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table (hun _ _ hd)
    obtain ⟨raw, hraw, -⟩ := hE.valueClosed _ d' _ _ hr hk'
    exact hcl _ raw hraw hc
  · rw [hdecl] at hd
    have hc := hW.decl_rec_clean n d np ni nm nmin rules k ind r hd hk' hm
    obtain ⟨d', hr, rfl⟩ := engineWorld_decl_some hE.table (hun _ _ hd)
    obtain ⟨raw, hraw, -⟩ := hE.rhsClosed _ d' _ _ _ _ _ _ _ _ hr hk' hm
    exact hcl _ raw hraw hc
  · unfold KnownClean; rw [hk]; exact ⟨k1, k2, k3, k4, k5⟩
  · exact StringKnownClean.of_known_eq hk hstr


/-- A physical row edge survives a world with more rows and nodes. -/
theorem _root_.Layered.Nbe.CRowEdge.transfer {W W' : World} {n m : U32} (hdecl : ∀ d, W.decl n = some d → W'.decl n = some d)
    (hxn : ∀ e x, W.node e = some x → W'.node e = some x) (h : CRowEdge W n m) : CRowEdge W' n m := by
  cases h with
  | ty hd hc => exact .ty (hdecl _ hd) (cTermNames_sub hxn hc)
  | defVal hd hs hk hc => exact .defVal (hdecl _ hd) hs hk (cTermNames_sub hxn hc)
  | recRuleCtor hd hk hm => exact .recRuleCtor (hdecl _ hd) hk hm
  | recRuleRhs hd hk hm hc => exact .recRuleRhs (hdecl _ hd) hk hm (cTermNames_sub hxn hc)
  | ctorInduct hd hk => exact .ctorInduct (hdecl _ hd) hk
  | recInduct hd hk => exact .recInduct (hdecl _ hd) hk
  | indCtor hd hk hc => exact .indCtor (hdecl _ hd) hk hc
  | indAll hd hk hc => exact .indAll (hdecl _ hd) hk hc

theorem maskWorld_decl_some {W : World} {S : U32 → Bool} {n : U32} {d : DeclInfo}
    (h : (maskWorld W S).decl n = some d) : S n = false ∧ W.decl n = some d := by
  simp only [maskWorld] at h
  split at h
  · cases h
  · rename_i hs; exact ⟨by simpa using hs, h⟩

/-- A world with closed rows whose rows outside `S` only reach rows outside `S`, and whose builtins avoid
`S`, is fresh for `S` (its `S`-masked world is closed). -/
theorem NamesFresh.of_closed {W : World} {S : U32 → Bool}
    (hW0 : WorldSubClosed W W (fun _ => false))
    (hRow : ∀ n d m, W.decl n = some d → S n = false → CRowEdge W n m → S m = false)
    (hKn : KnownClean W S) (hStr : StringKnownClean W S) :
    NamesFresh W S := by
  have hun : ∀ n d, (maskWorld W S).decl n = some d → W.decl n = some d :=
    fun n d h => (maskWorld_decl_some h).2
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => Iff.rfl, fun n hn => by simp [maskWorld, hn], fun n hn => by simp [maskWorld, hn],
      fun n d m hd he => ?_, fun n d hd => ?_, fun n d val hints hd hs hk' => ?_,
      fun n d np ni nm nmin rules k ind r hd hk' hm => ?_⟩, hKn, hStr⟩
  · obtain ⟨hsn, hd'⟩ := maskWorld_decl_some hd
    exact hRow n d m hd' hsn (he.transfer (hun n) (fun _ _ h => h))
  · obtain ⟨hsn, hd'⟩ := maskWorld_decl_some hd
    exact ⟨fun c hc => hRow n d c hd' hsn (.ty hd' hc), (hW0.decl_ty_clean n d hd').2.1, fun {kind} _ => hStr.literal kind⟩
  · obtain ⟨hsn, hd'⟩ := maskWorld_decl_some hd
    exact ⟨fun c hc => hRow n d c hd' hsn (.defVal hd' hs hk' hc),
      (hW0.decl_def_clean n d val hints hd' hs hk').2.1, fun {kind} _ => hStr.literal kind⟩
  · obtain ⟨hsn, hd'⟩ := maskWorld_decl_some hd
    exact ⟨fun c hc => hRow n d c hd' hsn (.recRuleRhs hd' hk' hm hc),
      (hW0.decl_rec_clean n d np ni nm nmin rules k ind r hd' hk' hm).2.1, fun {kind} _ => hStr.literal kind⟩

/-- Freshness for `S` passes back from an extension to an engine's world with closed rows. -/
theorem NamesFresh.back {en : nbe.Engine} {W' : World} {S : U32 → Bool} {ctx : synthetic.Context}
    (h : NamesFresh W' S) (hE : EnvOK en.t en.env ctx rows) (hX : WorldExtends (engineWorld en) W') :
    NamesFresh (engineWorld en) S := by
  have hk : W'.known = (engineWorld en).known := hX.known
  obtain ⟨hW, hKn, hStr⟩ := h
  have hKn' : KnownClean (engineWorld en) S := by unfold KnownClean at hKn ⊢; rw [hk] at hKn; exact hKn
  have hStr' : StringKnownClean (engineWorld en) S := by
    exact StringKnownClean.of_known_eq hk.symm hStr
  refine NamesFresh.of_closed (worldSubClosed_engine hE) (fun n d m hd hsn he => ?_) hKn' hStr'
  have hd' : (maskWorld W' S).decl n = some d := by
    simp only [maskWorld, hsn]; exact hX.decl n d hd
  exact hW.row_closed n d m hd' (he.transfer (fun d0 h0 => by
    simp only [maskWorld, hsn]; exact hX.decl n d0 h0) (fun e x h0 => hX.node e x h0))

/-- A scoped term avoiding `S` is clean in an engine's world whose string builtins avoid `S`. -/
theorem RawConstIn.clean {en : nbe.Engine} {e : U32} {S : U32 → Bool} {F : Nat → Prop}
    (hs : StringKnownClean (engineWorld en) S) (hR : RawScoped en.t.scope e F)
    (hN : RawConstIn en.t.scope e (fun c => S c = false)) : CleanTerm (engineWorld en) S F e := by
  obtain ⟨raw, hr, hf⟩ := hR
  refine ⟨fun c hc => hN.of_raw hr c (constIn_of_cTermNames (fun _ => rfl) hc hr), fun i hi => ?_, fun {kind} _ => hs.literal kind⟩
  obtain ⟨v, rfl, hv⟩ := freeIn_of_cTermFrees (fun _ => rfl) hi hr
  exact hf v hv

/-- A clean term of an engine's world that decodes avoids `S`. -/
theorem RawConstIn.of_clean {en : nbe.Engine} {e : U32} {raw : RawTerm} {S : U32 → Bool} {F : Nat → Prop}
    (hr : RawTermDenotes (termCell en.t.scope) e raw) (h : CleanTerm (engineWorld en) S F e) :
    RawConstIn en.t.scope e (fun c => S c = false) :=
  ⟨raw, hr, fun c hc => h.1 c (cTermNames_of_constIn (fun _ => rfl) hr hc)⟩

/-- The world of an engine whose locals are scoped and avoid `S`, which does not declare `S` and whose
builtins avoid it, is clean for its ghost locals. -/
theorem cleanWorld_of_named {G : Ghost} {Δ : Ctx} {en : nbe.Engine} {S : U32 → Bool} {F : Nat → Prop}
    (hinv : Inv (engineWorld en) G Δ en) (hfr : NamesFresh (engineWorld en) S)
    (hs : LocalsScoped en.t.scope en.locals.val F) (hn : LocalsNamed en.t.scope en.locals.val S F) :
    CleanWorld (engineWorld en) G.locals Δ.context S F := by
  have hsub := hfr.1
  have hk : ∀ k, ∀ lid l, G.locals Δ.context lid = some l → l.index = k → F k →
      CleanVal (engineWorld en) S (fun i => F i ∧ i < k) l.ty ∧
        ∀ e, l.value = some e → CleanTerm (engineWorld en) S (fun i => F i ∧ i < k) e := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro lid l hl hlk hFk
      obtain ⟨tyExpr, hget, hev⟩ := hinv.extra.openLocals lid l hl
      rw [hlk] at hget
      obtain ⟨hty, hval⟩ := hs k tyExpr l.value hget hFk
      obtain ⟨nty, nval⟩ := hn k tyExpr l.value hget hFk
      have hW : CleanWorld (engineWorld en) G.locals Δ.context S (fun i => F i ∧ i < k) := by
        refine ⟨hsub, hfr.2.1, fun lid' l' hl' hF' => ?_⟩
        obtain ⟨h1, h2⟩ := ih l'.index hF'.2 lid' l' hl' rfl hF'.1
        have hm : ∀ i, (F i ∧ i < l'.index) → F i ∧ i < k := fun i hi => ⟨hi.1, by omega⟩
        exact ⟨CleanVal.mono_free hm h1, fun e he => (h2 e he).mono_free hm⟩
      exact ⟨clean_out hW (Evidence.replays hev rfl) ⟨cleanEnvFor_empty _ _ _ _, nty.clean hfr.2.2 hty⟩,
        fun e he => (nval e he).clean hfr.2.2 (hval e he)⟩
  refine ⟨hsub, hfr.2.1, fun lid l hl hF => ?_⟩
  obtain ⟨h1, h2⟩ := hk _ lid l hl rfl hF
  exact ⟨CleanVal.mono_free (fun i hi => hi.1) h1, fun e he => (h2 e he).mono_free (fun i hi => hi.1)⟩

/-- A checker step whose result is clean wherever its input is keeps a scoped term's avoidance of `S`. -/
theorem QuotePost.named {G G' : Ghost} {Δ : Ctx} {en en' : nbe.Engine} (hq : QuotePost scope rows G Δ en en' G')
    {e w : U32} (hcl : ∀ W T S F, WorldExtends (scopedEngineWorld scope en') W → LocalTable.Grows G'.locals T →
      CleanWorld W T Δ.context S F → CleanTerm W S F e → CleanTerm W S F w)
    (hw : w.val < termLen en'.t.scope) {S : U32 → Bool} {F : Nat → Prop} (ho : OuterOK rows en)
    (hfr : NamesFresh (engineWorld en) S) (hFlt : ∀ i, F i → i < en.locals.val.length)
    (hLS : LocalsScoped en.t.scope en.locals.val F) (hLN : LocalsNamed en.t.scope en.locals.val S F)
    (hRS : RawScoped en.t.scope e F) (hRN : RawConstIn en.t.scope e (fun c => S c = false)) :
    RawConstIn en'.t.scope w (fun c => S c = false) := by
  obtain ⟨raw, hr⟩ := hq.outer.decodes hw
  have hfr' := hfr.engine ho.env hq.env hq.known hq.xN
  exact RawConstIn.of_clean (F := F) hr (hcl _ _ _ F (scope.extends _) (fun _ _ _ h => h)
    (cleanWorld_of_named hq.wideInv hfr' (hLS.grow hq.xN hq.locals hFlt) (hLN.grow hq.xN hq.locals hFlt))
    (RawConstIn.clean hfr'.2.2 (hRS.mono hq.xN fun _ h => h) (hRN.mono hq.xN)))


end Layered.Check
