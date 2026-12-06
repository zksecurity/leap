import Layered.Check.EntryPointsSoundness
import Layered.Check.FootprintRestrict

/-!
# An Empty Inductive Through the Typed Inductive Admission

`Empty : Type`, one family without parameters, indices or constructors, admitted by the typed
`declare` entry point: its admission obligations (`M1EntryStep.declareInductive`'s `hIndAdmit`) hold over every
run of `inductive.add_typed` on the block, so the step is a `M1EntryStep`.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- `Empty : Type`: one family, no parameters, indices or constructors. -/
@[reducible] def emptyBlockI {ζ : Sigs} : Inductive ζ False.sig where
  params := .nil
  indices _ := .nil
  level := .succ .zero
  ctors _ c := Fin.elim0 c
  auxSorts a := Fin.elim0 a

theorem emptyBlockI_wf {ζ : Sigs} (E : Env ζ) : InductiveBlockWF E emptyBlockI :=
  ⟨.nil, fun _ => .nil, fun _ c => Fin.elim0 c, fun a => Fin.elim0 a⟩

/-- A one-family block without constructors does not eliminate only into `Prop`. -/
theorem eliminates_only_into_prop_empty {ck ck' : check.Checker} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {res : U32} {b : Bool}
    (hi : inds.val.length = 1) (hc : ctors.val = [])
    (h : inductive.eliminates_only_into_prop ck inds ctors params res = Result.ok (.Ok b, ck')) : b = false := by
  unfold inductive.eliminates_only_into_prop at h
  obtain ⟨p, -, h⟩ := bind_eq_ok h
  have hi' : Slice.len inds = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hi]
  have hc' : Slice.len ctors = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, hc]
  cases p <;> simp [hi', hc'] at h <;> obtain ⟨h1, -⟩ := h <;> exact h1

#print axioms eliminates_only_into_prop_empty

/-- Without constructors the nested pass maps nothing: `Nested::new` starts with an empty mapping and
`replace_ctors` visits no constructor. -/
theorem nested_mapping_nil_of_no_ctors {input inp1' inp2 : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {nst nst1 : inductive.Nested} (hc : ctors.val = [])
    (hn : inductive.Nested.new input inds ctors = Result.ok (.Ok nst, inp1'))
    (hr : inductive.Nested.replace_ctors nst inp1' = Result.ok (.Ok (), nst1, inp2)) :
    nst1.mapping.val = [] := by
  have hv : ∀ v, alloc.slice.Slice.to_vec inductive.Ctor.Insts.CoreCloneClone ctors = Result.ok v → v.val = [] := by
    intro v h
    have hsp := alloc.slice.Slice.to_vec_spec inductive.Ctor.Insts.CoreCloneClone ctors
      (fun x hx => by rw [hc] at hx; cases hx)
    rw [h, WP.spec_ok] at hsp
    change v.slice.val = []
    rw [← hsp, hc]
  have hnst : nst.mapping.val = [] ∧ nst.ctors.val = [] := by
    unfold inductive.Nested.new at hn
    unwind hn
    all_goals cases Result.ok_injective hn
    exact ⟨rfl, hv _ (by assumption)⟩
  unfold inductive.Nested.replace_ctors inductive.Nested.replace_ctors_loop at hr
  have hlen : alloc.vec.Vec.len nst.ctors = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hnst.2]
  simp only [hlen] at hr
  have h0 : ¬ (0#usize < 0#usize) := by decide
  simp only [h0, ↓reduceIte] at hr
  have hr' := Result.ok_injective hr
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨-, rfl, -⟩ := hr'
  exact hnst.1

/-- `inductive::reserved_recursor_names` over one name whose recursor name is already interned: the recursor name,
and the input unchanged. -/
theorem reserved_recursor_names_single {inp inp' : parse.Input} {names : Slice U32} {recnames : alloc.vec.Vec U32}
    {n nRec : U32} (hn : names.val = [n])
    (hs : env.Environment.str_name inp.env n (toStr "rec") = Result.ok (nRec, inp.env))
    (h : inductive.reserved_recursor_names inp names = Result.ok (recnames, inp')) :
    recnames.val = [nRec] ∧ inp' = inp := by
  unfold inductive.reserved_recursor_names at h
  obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  have hr0 : sliceRest (⟨names, 0⟩ : core.slice.iter.Iter U32) = [n] := by simp [sliceRest, hn]
  unfold inductive.reserved_recursor_names_loop at h1
  obtain ⟨⟨o, iter1⟩, hnext, h2⟩ := bind_eq_ok h1
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  rw [hr0] at ho hrest
  simp only [List.head?_cons, List.tail_cons] at ho hrest
  subst ho
  try simp only [Aeneas.Std.uncurry_apply_pair] at h2
  obtain ⟨⟨i, e⟩, hsn, h3⟩ := bind_eq_ok h2
  rw [hs] at hsn
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hsn).symm
  try simp only [Aeneas.Std.uncurry_apply_pair] at h3
  obtain ⟨rn1, hpush, h4⟩ := bind_eq_ok h3
  unfold inductive.reserved_recursor_names_loop at h4
  obtain ⟨⟨o2, iter2⟩, hnext2, h5⟩ := bind_eq_ok h4
  obtain ⟨ho2, -⟩ := slice_next_rest hnext2
  rw [hrest] at ho2
  simp only [List.head?_nil] at ho2
  subst ho2
  try simp only [Aeneas.Std.uncurry_apply_pair] at h5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h5)
  refine ⟨?_, rfl⟩
  rw [Layered.Nbe.vec_push hpush]
  simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

/-- The decoration of `Empty`'s block: no constructors, eliminating into every universe. -/
def decEmpty {ζ : Sigs} {E : Env ζ} : IndBlockDecor (E.snoc (.inductive (emptyBlockI (ζ := ζ)))) .here where
  ctorPerm
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  srcFields
    | .inl _, c => Fin.elim0 c
    | .inr a, _ => Fin.elim0 a
  onlyProp := false

/-- The new rows of `Empty`'s block: the family and its recursor. -/
def emptyRows (nE nRec : U32) (dE dR : DeclInfo) (occE occRec : Occurrence) :
    List (U32 × DeclInfo × Occurrence × IndBlockRole False.sig) :=
  [(nE, dE, occE, .ind ⟨0, by decide⟩), (nRec, dR, occRec, .recr (.inl ⟨0, by decide⟩))]

theorem lookupNewOcc_emptyRows {nE nRec : U32} {dE dR : DeclInfo} {occE occRec : Occurrence} (n : U32) :
    lookupNewOcc (emptyRows nE nRec dE dR occE occRec) n =
      if n = nE then some occE else if n = nRec then some occRec else none := by
  unfold lookupNewOcc emptyRows
  by_cases h1 : n = nE
  · subst h1; simp
  · by_cases h2 : n = nRec
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem lookupNewRole_emptyRows {nE nRec : U32} {dE dR : DeclInfo} {occE occRec : Occurrence}
    (hne : occE ≠ occRec) (o : Occurrence) :
    lookupNewRole (emptyRows nE nRec dE dR occE occRec) o =
      if o = occE then some (.ind ⟨0, by decide⟩) else if o = occRec then some (.recr (.inl ⟨0, by decide⟩))
      else none := by
  unfold lookupNewRole emptyRows
  by_cases h1 : o = occE
  · subst h1; simp
  · by_cases h2 : o = occRec
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem emptyRows_roleInj {nE nRec : U32} {dE dR : DeclInfo} {occE occRec : Occurrence} (hne : occE ≠ occRec) :
    ∀ o₁ o₂ r, lookupNewRole (emptyRows nE nRec dE dR occE occRec) o₁ = some r →
      lookupNewRole (emptyRows nE nRec dE dR occE occRec) o₂ = some r → o₁ = o₂ := by
  have key : ∀ o r, lookupNewRole (emptyRows nE nRec dE dR occE occRec) o = some r →
      (o = occE ∧ r = .ind ⟨0, by decide⟩) ∨ (o = occRec ∧ r = .recr (.inl ⟨0, by decide⟩)) := by
    intro o r h
    rw [lookupNewRole_emptyRows hne] at h
    by_cases a : o = occE
    · simp only [a, ↓reduceIte, Option.some.injEq] at h; exact .inl ⟨a, h.symm⟩
    · by_cases b : o = occRec
      · subst b; simp only [a, ↓reduceIte, Option.some.injEq] at h; exact .inr ⟨rfl, h.symm⟩
      · simp only [a, b, ↓reduceIte] at h; cases h
  intro o₁ o₂ r h1 h2
  rcases key o₁ r h1 with ⟨e1, r1⟩ | ⟨e1, r1⟩ <;> rcases key o₂ r h2 with ⟨e2, r2⟩ | ⟨e2, r2⟩
  · exact e1.trans e2.symm
  · rw [r1] at r2; cases r2
  · rw [r1] at r2; cases r2
  · exact e1.trans e2.symm

theorem foldl_update_of_ne {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32), (∀ x ∈ xs, key x ≠ n) →
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = base n
  | [], _, _, _ => rfl
  | x :: xs, base, n, h => by
    rw [List.foldl_cons, foldl_update_of_ne key val xs _ n (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      Function.update_of_ne (Ne.symm (h x (List.mem_cons_self ..)))]

theorem forall₂_singleton_right {α β : Type} {R : α → β → Prop} {l : List α} {b : β}
    (h : List.Forall₂ R l ([b])) : ∃ a, l = [a] ∧ R a b := by
  cases h with
  | cons hab hrest => cases hrest; exact ⟨_, rfl, hab⟩

theorem forall₂_singleton_left {α β : Type} {R : α → β → Prop} {a : α} {l : List β}
    (h : List.Forall₂ R ([a]) l) : ∃ b, l = [b] ∧ R a b := by
  cases h with
  | cons hab hrest => cases hrest; exact ⟨_, rfl, hab⟩

theorem ctx_pi_sort_zero {ζ : Sigs} {ℓ : Nat} : ∀ {m : Nat} (Γ : Metalean.Ctx ζ ℓ 0 m), m = 0 →
    ∀ u : Level ℓ, Γ.pi (.sort u) = .sort u := by
  intro m Γ hm u
  subst hm
  cases Γ
  rfl

theorem ctxEquiv_len_zero {ζ : Sigs} {E : Env ζ} {ℓ : Nat} : ∀ {m : Nat} (Γ Γ' : Metalean.Ctx ζ ℓ 0 m), m = 0 →
    CtxEquiv E Γ Γ' := by
  intro m Γ Γ' hm
  subst hm
  cases Γ; cases Γ'
  exact CtxEquiv.nil

theorem cast_level_succ_zero : ∀ {a b : Nat} (h : a = b), (h ▸ (Level.succ Level.zero : Level a)) = Level.succ Level.zero := by
  intro a b h; subst h; rfl

private theorem exprDenotes_unique_defeq_nil {ζ : Sigs} {E : Env ζ} (hE : EnvWF E)
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {srcLevels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {e : U32} {e₁ e₂ T : Expr ζ ps.length 0}
    (h1 : ExprDenotes E .all B nodes srcLevels ps hnd .nil (fun _ => none) e e₁)
    (h2 : ExprDenotes E .all B nodes srcLevels ps hnd .nil (fun _ => none) e e₂)
    (hty : E[.nil] ⊢ e₁ : T) :
    E[.nil] ⊢ e₁ ≡ e₂ : T := by
  let L := LogicalWorld.mk ζ E hE pre B nodes srcLevels ps hnd false false
  have hSubElim : ∀ x : Expr ζ ps.length 0, x.subst Fin.elim0 = x := fun x => by
    have hEq : (Fin.elim0 : Subst ζ ps.length 0 0) = Subst.id := funext fun v => v.elim0
    rw [hEq, Expr.subst_id]
  have h := exprDenotes_unique_defeq (L := L) (Γ := .nil) (Ξ := .nil) (sub := Fin.elim0)
    .nil CtxEquiv.nil (fun v => v.elim0) h1 h2 (by rwa [hSubElim])
  rwa [hSubElim, hSubElim] at h

/-- A row edge of a later world from a row the earlier world already has is an edge of the earlier world: its
terms read in the earlier arena, which the later one extends. -/
theorem cRowEdge_back_static {t₀ : term.Terms} {ev₀ : env.Environment} {ctx₀ : synthetic.Context} {kn₀ : nbe.Known}
    {rows : U32 → Option env.Decl} {W₁ : World} (hE₀ : EnvOK t₀ ev₀ ctx₀ rows)
    (hxNode : ∀ e nd, arenaCell t₀.scope.nodes e.val = some nd → W₁.node e = some nd)
    {n m : U32} (hdecl : W₁.decl n = (rows n).map declInfo) (he : CRowEdge W₁ n m) :
    CRowEdge (staticWorld t₀ ev₀ ctx₀ kn₀) n m := by
  have hdecl₀ : (staticWorld t₀ ev₀ ctx₀ kn₀).decl n = (rows n).map declInfo := staticWorld_decl_eq_rows hE₀ n
  have hRowOf : ∀ d, W₁.decl n = some d → ∃ dRaw, rows n = some dRaw ∧ d = declInfo dRaw := fun d hd => by
    rw [hdecl] at hd; obtain ⟨dRaw, hr, rfl⟩ := Option.map_eq_some_iff.mp hd; exact ⟨dRaw, hr, rfl⟩
  have hd₀ : ∀ d, W₁.decl n = some d → (staticWorld t₀ ev₀ ctx₀ kn₀).decl n = some d := fun d hd => by
    rw [hdecl₀, ← hdecl]; exact hd
  cases he with
  | ty hd htm =>
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd
    obtain ⟨raw, hraw, _⟩ := hE₀.tyClosed n dRaw hr
    exact .ty (hd₀ _ hd) (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | defVal hd hs hk htm =>
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd
    obtain ⟨raw, hraw, _⟩ := hE₀.valueClosed n dRaw _ _ hr hk
    exact .defVal (hd₀ _ hd) hs hk (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | recRuleCtor hd hk hmem => exact .recRuleCtor (hd₀ _ hd) hk hmem
  | recRuleRhs hd hk hmem htm =>
    obtain ⟨dRaw, hr, rfl⟩ := hRowOf _ hd
    obtain ⟨raw, hraw, _⟩ := hE₀.rhsClosed n dRaw _ _ _ _ _ _ _ _ hr hk hmem
    exact .recRuleRhs (hd₀ _ hd) hk hmem (cTermNames_back hxNode (fun _ => rfl) htm hraw)
  | ctorInduct hd hk => exact .ctorInduct (hd₀ _ hd) hk
  | recInduct hd hk => exact .recInduct (hd₀ _ hd) hk
  | indCtor hd hk hmem => exact .indCtor (hd₀ _ hd) hk hmem
  | indAll hd hk hmem => exact .indAll (hd₀ _ hd) hk hmem

/-- The literal check finds an occurrence only through a literal name that resolves. -/
theorem literal_has_occ_loop_true (names : Slice U32) (ev : env.Environment) (ctx : synthetic.Context) :
    ∀ (iter : core.slice.iter.Iter Str), inductive.literal_has_occ_loop names iter ev ctx = Result.ok true →
      ∃ t ∈ sliceRest iter, ∃ n, synthetic.resolve ev ctx t = Result.ok (some n) := by
  partial_induct inductive.literal_has_occ_loop
  intro loop ih iter h
  obtain ⟨⟨o, iter1⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  cases o with
  | none => simp at h1
  | some t =>
    have ht : t ∈ sliceRest iter := by
      cases hr : sliceRest iter with
      | nil => rw [hr] at ho; simp at ho
      | cons x xs => rw [hr] at ho; simp at ho; subst ho; exact List.mem_cons_self ..
    obtain ⟨o1, hres, h2⟩ := bind_eq_ok h1
    cases o1 with
    | none =>
      obtain ⟨t', ht', n, hr⟩ := ih iter1 h2
      rw [hrest] at ht'
      exact ⟨t', List.mem_of_mem_tail ht', n, hr⟩
    | some n => exact ⟨t, ht, n, hres⟩

/-- The rows a block adds define nothing: a definition among the final rows is an old row. -/
theorem rowsFinal_definition_old {rows : U32 → Option env.Decl} {ds decls dsMeta : List env.Decl}
    {ctors : List inductive.Ctor} {np : Usize}
    (hds : ∀ d ∈ ds, classOf (some (declInfo d)) ≠ .Definition)
    (hdecls : ∀ d ∈ decls, classOf (some (declInfo d)) ≠ .Definition)
    (hmeta : ∀ d ∈ dsMeta, classOf (some (declInfo d)) ≠ .Definition) {n : U32} {d : env.Decl}
    (h : (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow np c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              rows)))) n = some d)
    (hk : classOf (some (declInfo d)) = .Definition) : rows n = some d := by
  rcases foldl_update_mem_or (·.name) (fun x => x) dsMeta _ n d h with ⟨x, hx, -, rfl⟩ | ⟨h1, -⟩
  · exact absurd hk (hmeta _ hx)
  rcases foldl_update_mem_or (·.name) (fun x => x) decls _ n d h1 with ⟨x, hx, -, rfl⟩ | ⟨h2, -⟩
  · exact absurd hk (hdecls _ hx)
  rcases foldl_update_mem_or (·.d.name) (ctorRow np) ctors _ n d h2 with ⟨x, -, -, rfl⟩ | ⟨h3, -⟩
  · simp [classOf, declInfo, ctorRow] at hk
  rcases foldl_update_mem_or (·.name) (fun x => x) ds _ n d h3 with ⟨x, hx, -, rfl⟩ | ⟨h4, -⟩
  · exact absurd hk (hds _ hx)
  exact h4

theorem gkm_of_known_eq {W W' : World} {g : GenContextC} (hk : W'.known = W.known) (h : GenKnownMatch W g) :
    GenKnownMatch W' g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  rw [← hk] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

/-- A block with one type and no constructors runs with one family, read from that type, and no constructor. -/
theorem empty_block_shape {inp : parse.Input} {block : declaration.InductiveBlock} {tyb : declaration.Inductive}
    {inds : List inductive.Ind} {ctors : List inductive.Ctor} {i0 : inductive.Ind}
    (hTypes : block.types.val = [tyb]) (hNoCtors : tyb.constructors.val = [])
    (hIndsB : ∀ ind ∈ inds, ∃ t ∈ block.types.val, IndFromBlock inp block.params t ind)
    (hCtorsB : ∀ c ∈ ctors, ∃ t ∈ block.types.val, ∃ cb ∈ t.constructors.val,
      CtorFromBlock inp block.params t.signature.name cb c)
    (hNodup : (blockNames inds ctors ([])).Nodup) (hi0 : inds[0]? = some i0) :
    inds = [i0] ∧ ctors = [] ∧ IndFromBlock inp block.params tyb i0 := by
  have hctors : ctors = [] := by
    cases ctors with
    | nil => rfl
    | cons c cs =>
      obtain ⟨t, ht, cb, hcb, -⟩ := hCtorsB c (List.mem_cons_self ..)
      rw [hTypes, List.mem_singleton] at ht; subst ht
      rw [hNoCtors] at hcb; cases hcb
  have hfrom : ∀ ind ∈ inds, IndFromBlock inp block.params tyb ind := fun ind hind => by
    obtain ⟨t, ht, hf⟩ := hIndsB ind hind
    rw [hTypes, List.mem_singleton] at ht; subst ht; exact hf
  have hname : ∀ ind ∈ inds, ind.d.name = tyb.signature.name := fun ind hind => (hfrom ind hind).1.1
  refine ⟨?_, hctors, hfrom i0 (List.mem_of_getElem? hi0)⟩
  match inds, hi0, hNodup, hname with
  | [x], hi0, _, _ => simp at hi0; rw [hi0]
  | x :: y :: rest, _, hNodup, hname =>
    exfalso
    have hx := hname x (by simp)
    have hy := hname y (by simp)
    simp only [blockNames, List.map_cons, List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append,
      List.mem_map] at hNodup
    exact hNodup.1 (.inl (hx.trans hy.symm))

/-- **`Empty : Type` through the typed `declare` entry point.** From a coupled input over a target without
spellings or known names, whose rows define nothing, declaring the block `Empty : Type` (one type, no parameters,
indices or constructors, recursor name `Empty.rec` already interned) is a `M1EntryStep` to the target extended by
`Empty`'s block, binding `Empty` and its recursor at fresh occurrences. -/
theorem m1_step_declare_empty
    (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hbv : BuiltinsValidateFrame)
    (hccr : ComputationRulesFrame) (hNR : AuthorizedNatReserved)
    {inp inp' : parse.Input} {block : declaration.InductiveBlock} {tyb : declaration.Inductive}
    {B₀ : BindingTable Metalean.Checker.Value.punitEnv Env.Prefix.refl}
    {knLive0 knLive1 : nbe.Known} {nRec l0 l1 : U32} {occE occRec : Occurrence} (dE dR : DeclInfo)
    (hE₀ : EnvWF Metalean.Checker.Value.punitEnv)
    (hC₀ : M1InputCoupled inp ⟨emptyGen, fun _ => False, Metalean.Checker.Value.punitSigs, Metalean.Checker.Value.punitEnv,
        Env.Prefix.refl, B₀, [], .nil, false, false⟩)
    (hWA₀ : WorldAgreesC (staticWorld inp.t inp.env inp.context inp.context.known) emptyGen (fun _ => False)
      (M1Target.toLogicalWorld ⟨emptyGen, fun _ => False, Metalean.Checker.Value.punitSigs, Metalean.Checker.Value.punitEnv,
        Env.Prefix.refl, B₀, [], .nil, false, false⟩ inp hE₀))
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok knLive0)
    (hKOut : nbe.Known.new inp'.env synthetic.Context.LIVE = Result.ok knLive1)
    (hNoKnown : ∀ K ∈ knownTexts, nameGet inp.env (toStr K) = Result.ok none)
    (hNoKnown' : ∀ K ∈ knownTexts, nameGet inp'.env (toStr K) = Result.ok none)
    (hNoDef : ∀ n, ¬ (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs n .Definition)
    (hNoNatOp : ∀ n op, (staticWorld inp.t inp.env inp.context inp.context.known).natOp n ≠ some op)
    (hB₀Supp : ∀ sp, B₀.support sp = none)
    (hStoresEmpty : inp.stores.val = []) (hNoJobs : inp.jobs.val = [])
    (hOccFresh : ∀ o, B₀.coord o ≠ none → o ≠ occE ∧ o ≠ occRec) (hOccNe : occE ≠ occRec)
    (hNoMention : ∀ n d, (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d →
      ¬ CRowEdge (staticWorld inp.t inp.env inp.context inp.context.known) n tyb.signature.name)
    (hTypes : block.types.val = [tyb]) (hNp : block.params = 0#u32) (hIdx : tyb.indices = 0#u32)
    (hNoCtors : tyb.constructors.val = []) (hTybSafe : tyb.unsafe_ = false)
    (hSigPs : tyb.signature.params.val = [])
    (hTyCell : arenaCell inp.t.scope.nodes tyb.signature.ty.val = some (.«Sort» l1))
    (hL1 : arenaCell inp.t.u.levels l1.val = some (.Succ l0))
    (hL0 : arenaCell inp.t.u.levels l0.val = some .Zero)
    (hRecNm : env.Environment.str_name inp.env tyb.signature.name (toStr "rec") = Result.ok (nRec, inp.env))
    (hFresh : declaration.identical.Input.identical_redeclaration inp (.Inductive block) = Result.ok (.Ok false))
    (hRust : declaration.Input.declare inp (.Inductive block) = Result.ok (.Ok (), inp')) :
    Nonempty (M1EntryStep (inp, ⟨emptyGen, fun _ => False, Metalean.Checker.Value.punitSigs, Metalean.Checker.Value.punitEnv,
        Env.Prefix.refl, B₀, [], .nil, false, false⟩)
      (inp', ⟨emptyGen, fun _ => False, _, Metalean.Checker.Value.punitEnv.snoc (.inductive (emptyBlockI (ζ := Metalean.Checker.Value.punitSigs))),
        Env.Prefix.refl.step,
        extendBindingSnocInd B₀ emptyBlockI decEmpty emptyGen
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
          (emptyRows tyb.signature.name nRec dE dR occE occRec) (emptyRows_roleInj hOccNe),
        [], .nil, false, false⟩)) := by
  have hSafeBlock : (∀ t ∈ block.types.val, t.unsafe_ = false) ∧
      (∀ t ∈ block.types.val, ∀ cb ∈ t.constructors.val, cb.unsafe_ = false) := by
    rw [hTypes]
    refine ⟨fun t ht => ?_, fun t ht cb hcb => ?_⟩
    · rw [List.mem_singleton] at ht; subst ht; exact hTybSafe
    · rw [List.mem_singleton] at ht; subst ht; rw [hNoCtors] at hcb; cases hcb
  obtain ⟨rows, hok, hlw, hinst, hnt, hE, hlive, _, _, hvwCur, _, _, _, _, hChkInv, _, _, hCov⟩ := hC₀
  -- no known name is interned, so `Known::new` finds none
  have hKnownNoneOfEnv : ∀ (ev : env.Environment) (kn : nbe.Known),
      (∀ K ∈ knownTexts, nameGet ev (toStr K) = Result.ok none) →
      nbe.Known.new ev synthetic.Context.LIVE = Result.ok kn → GenKnownMatch (W := ⟨fun _ => none,
        fun _ => none, fun _ => none, fun _ => none, kn, fun _ => none, fun _ => False⟩) emptyGen := by
    intro ev kn hNo hkn
    have hcall : ∀ K ∈ knownTexts,
        synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call ev (toStr K) =
          Result.ok none := by
      intro K hK
      have h0 := hNo K hK
      unfold nameGet at h0
      unfold synthetic.known.closure.Insts.CoreOpsFunctionFnTupleShared1StrOptionU32.call
        env.Environment.impl.name_map
      simp only [bind_ok]
      rw [h0]
      simp only [core.option.OptionShared0T.copied, bind_ok]
    unfold nbe.Known.new synthetic.known nbe.Known.resolved at hkn
    simp only [synthetic.Context.LIVE, ↓reduceIte, nbe.EAGER_REDUCE_NAME,
      hcall "Nat" (by simp [knownTexts]), hcall "Nat.zero" (by simp [knownTexts]),
      hcall "Nat.succ" (by simp [knownTexts]), hcall "String" (by simp [knownTexts]),
      hcall "String.ofList" (by simp [knownTexts]), hcall "Char" (by simp [knownTexts]),
      hcall "Char.ofNat" (by simp [knownTexts]), hcall "List" (by simp [knownTexts]),
      hcall "List.nil" (by simp [knownTexts]), hcall "List.cons" (by simp [knownTexts]),
      hcall "Bool.true" (by simp [knownTexts]), hcall "Bool.false" (by simp [knownTexts]),
      hcall "eagerReduce" (by simp [knownTexts]), hcall "And" (by simp [knownTexts]),
      bind_ok] at hkn
    cases Result.ok_injective hkn
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hGkmOf : ∀ {W : World} {kn : nbe.Known}, W.known = kn →
      GenKnownMatch (W := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none, kn, fun _ => none,
        fun _ => False⟩) emptyGen → GenKnownMatch W emptyGen := by
    intro W kn hk h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    subst hk
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  have hEL : EnvOK inp.t inp.env synthetic.Context.LIVE rows := envOK_live_of_nameTablesOK hE hnt
  have hNoDefLive : ∀ n, ¬ (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs n .Definition := by
    intro n h
    apply hNoDef n
    unfold World.ClassIs World.cls at h ⊢
    rw [staticWorld_decl_eq_rows hEL] at h
    rw [staticWorld_decl_eq_rows hE]
    exact h
  have hFootEmpty : ∀ {W : World} {n : U32}, CFootprint W emptyGen (fun _ => False) n → False := by
    intro W n h
    induction h with
    | ofKey hk => exact hk
    | ofSpelling hs => obtain ⟨_, _, hres⟩ := hs; cases hres
    | step _ _ ih => exact ih
  have hGkm0 : GenKnownMatch (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) emptyGen :=
    hGkmOf rfl (hKnownNoneOfEnv inp.env knLive0 hNoKnown hKI)
  have hres1 : ∀ n, (extendBindingSnocInd B₀ emptyBlockI decEmpty emptyGen
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      (emptyRows tyb.signature.name nRec dE dR occE occRec) (emptyRows_roleInj hOccNe)).resolve n =
      if n = tyb.signature.name then some occE else if n = nRec then some occRec else B₀.resolve n := by
    intro n
    change (match lookupNewOcc (emptyRows tyb.signature.name nRec dE dR occE occRec) n with
      | some o => some o | none => B₀.resolve n) = _
    rw [lookupNewOcc_emptyRows]
    split_ifs <;> rfl
  have hcoord1 : ∀ o, (extendBindingSnocInd B₀ emptyBlockI decEmpty emptyGen
      (staticWorld inp'.t inp'.env inp'.context inp'.context.known)
      (emptyRows tyb.signature.name nRec dE dR occE occRec) (emptyRows_roleInj hOccNe)).coord o =
      if o = occE then some (.ind .here ⟨0, by decide⟩) else if o = occRec then some (.recr .here (.inl ⟨0, by decide⟩))
      else (B₀.coord o).map (RoleCoord.map (.step .refl)) := by
    intro o
    simp only [extendBindingSnocInd]
    rw [lookupNewRole_emptyRows hOccNe]
    split_ifs <;> rfl
  have hWALive0 : WorldAgreesC (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) emptyGen (fun _ => False)
      (M1Target.toLogicalWorld ⟨emptyGen, fun _ => False, Metalean.Checker.Value.punitSigs,
        Metalean.Checker.Value.punitEnv, Env.Prefix.refl, B₀, [], .nil, false, false⟩ inp hE₀) :=
    worldAgreesC_retarget hWA₀ (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
      List.nil .nil false false (fun _ _ h => h) (fun _ _ h => h)
      (fun n _ _ hd _ => hd) (fun n occ hres => hWA₀.resolveSafe n occ hres)
      (fun _ _ hf => (hFootEmpty hf).elim) (fun sp _ => hB₀Supp sp) hGkm0
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) staticWorld_levels_eval
      ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      (fun cname _ _ _ _ _ _ hCls => (hNoDefLive cname hCls).elim)
  -- the run of the block, and the freshness of its names
  obtain ⟨inp1, -, -, htEq, hevEq, -, -, -, -, -, -, -, hctx', -, -, hEnvCtx, -, inds, ctors, header, input1, input3,
    recnames, nst1, i0, -, hIndsB, hCtorsB, hHdrNames, -, hInp1Eq, -, -, hi0At, -, -, hNodupB, hTakenB, -, -, -,
    hRecTakenB, -, -, -, -, -, hrrn, hNstProv, hGenInner⟩ :=
    inductive_declare_entry_sound hNP hRA hbv hccr hNR hok hlw hinst hnt hE hlive hKI
      (fun en _ henv _ _ => ⟨Ghost.init, by rw [← henv]; exact hChkInv _ _⟩)
      hSafeBlock hvwCur hFresh hRust hKOut hWALive0 rfl rfl
  obtain ⟨hindsEq, hctorsEq, ⟨⟨hi0Name, -⟩, -⟩⟩ := empty_block_shape hTypes hNoCtors hIndsB hCtorsB hNodupB hi0At
  have henv1 : input1.env = inp.env := by rw [hInp1Eq]
  obtain ⟨input1', -, h1'env, -, hrr⟩ := hrrn
  have hHdr1 : (alloc.vec.Vec.deref header.names).val = [tyb.signature.name] := by
    rw [vec_deref_val, hHdrNames, hindsEq]; simp [hi0Name]
  obtain ⟨hrecV, hin3⟩ := reserved_recursor_names_single hHdr1 (by rw [h1'env, henv1]; exact hRecNm) hrr
  have henv3 : input3.env = inp.env := by rw [hin3, h1'env, henv1]
  have hB₀E : ∀ occ, B₀.resolve tyb.signature.name ≠ some occ := by
    intro occ h
    obtain ⟨d, hd, -⟩ := hWA₀.resolveSafe _ occ h
    change (staticWorld inp.t inp.env inp.context inp.context.known).decl tyb.signature.name = some d at hd
    have hr : rows tyb.signature.name = none := by
      refine taken_false_rows hE.table ?_
      rw [← henv1]
      exact hTakenB _ (by simp [blockNames, hindsEq, hi0Name])
    rw [staticWorld_decl_eq_rows hE, hr] at hd; cases hd
  have hB₀R : ∀ occ, B₀.resolve nRec ≠ some occ := by
    intro occ h
    obtain ⟨d, hd, -⟩ := hWA₀.resolveSafe _ occ h
    change (staticWorld inp.t inp.env inp.context inp.context.known).decl nRec = some d at hd
    have hr : rows nRec = none := by
      refine taken_false_rows hE.table ?_
      rw [← henv3]
      exact (hRecTakenB nRec (by rw [hrecV]; exact List.mem_singleton_self _)).1
    rw [staticWorld_decl_eq_rows hE, hr] at hd; cases hd
  refine ⟨.declareInductive hNP hRA hbv hccr hNR hKI hKOut hSafeBlock hFresh hRust
    (fun s hs => by rw [hStoresEmpty] at hs; cases hs)
    emptyGen emptyGen emptyGen (fun _ => False) (fun _ => False) (fun _ => False) False.sig emptyBlockI
    List.nil .nil false false _ ?hext ?bridge0 ?bridge1 ?admit⟩
  case bridge0 =>
    refine ⟨fun _ _ hf => (hFootEmpty hf).elim, fun sp _ => hB₀Supp sp, hGkm0, ⟨?_, ?_, ?_, ?_⟩,
      fun cname _ _ _ _ _ _ hCls => (hNoDefLive cname hCls).elim⟩ <;>
    (intro _ _ h; cases h)
  case hext =>
    exact { pre_sigs := rfl
            resolve_mono := fun n occ h => by
              have h1 : n ≠ tyb.signature.name := fun he => hB₀E occ (he ▸ h)
              have h2 : n ≠ nRec := fun he => hB₀R occ (he ▸ h)
              rw [hres1]; simp only [h1, h2, ↓reduceIte]; exact h
            coord_mono := fun o rc h => by
              obtain ⟨h1, h2⟩ := hOccFresh o (by rw [h]; simp)
              rw [hcoord1]; simp only [h1, h2, ↓reduceIte]; rw [h]; rfl
            support_mono := fun sp occ h => by rw [hB₀Supp] at h; cases h
            indDecor_mono := fun η d hd => by
              change (B₀.indDecor η).map _ = _
              rw [hd]; rfl }
  case bridge1 =>
    have hnil : nst1.mapping.val = [] := by
      obtain ⟨nst, inp1', inp2_0, hnew, hrep⟩ := hNstProv
      exact nested_mapping_nil_of_no_ctors (ctors := alloc.vec.Vec.deref ctors)
        (by rw [vec_deref_val]; exact hctorsEq) hnew hrep
    obtain ⟨inp2, out4, decls, recursive, reflexive, nested, res, ils, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hMeta2⟩ := hGenInner hnil
    obtain ⟨ck1, G1, Δ1, ul, params, pqs, names, levels, ds, ck3, G3, Δ3, shapes, ck5, G5, Δ5, b, t7,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hDs1, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, hMeta7⟩ := hMeta2
    obtain ⟨ck7, G7, Δ7, ck8, recps, kLike, elim, selfRec, Pv, Mv, Miv, Rs, Is,
      -, -, -, -, -, -, -, -, -, hDeclOut, -, -, -,
      dsMeta, -, hMetaRow, -, -, -, -, -, -, hxNm1, -, -, -, -, hELive1, -, -, -⟩ := hMeta7
    have hEL' := hEnvCtx _ (by rw [hevEq]; exact hxNm1) (by rw [htEq, hevEq]; exact hELive1)
    have hNoDef' : ∀ n, ¬ (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs n .Definition := by
      intro n h
      obtain ⟨hcls, -⟩ := h
      unfold World.cls at hcls
      rw [staticWorld_decl_eq_rows hEL'] at hcls
      cases hr : (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
            (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
                Function.update r c.d.name (some (ctorRow i0.params c)))
              (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
                rows)))) n with
      | none => rw [hr] at hcls; simp [classOf] at hcls
      | some d =>
        rw [hr] at hcls
        have hold := rowsFinal_definition_old
          (fun d hd => by
            obtain ⟨_, _, hrow⟩ := forall₂_mem_exists_left hDs1 hd
            obtain ⟨_, _, _, rfl⟩ := hrow
            simp [classOf, declInfo])
          (fun d hd => by
            obtain ⟨_, _, hdo⟩ := forall₂_left_exists hDeclOut d hd
            obtain ⟨_, _, _, _, _, _, _, rules, hk, _⟩ := hdo
            simp [classOf, declInfo, hk])
          (fun d hd => by
            obtain ⟨_, _, hrow⟩ := forall₂_mem_exists_left hMetaRow hd
            obtain ⟨_, rfl⟩ := hrow
            simp [classOf, declInfo]) hr hcls
        apply hNoDef n
        refine ⟨?_, by intro h; cases h⟩
        unfold World.cls
        rw [staticWorld_decl_eq_rows hE, hold]
        exact hcls
    refine ⟨fun _ _ hf => (hFootEmpty hf).elim, fun sp _ => rfl,
      gkm_of_known_eq (W := staticWorld inp.t inp.env inp.context inp.context.known)
        (by simp only [staticWorld]; rw [hctx']) hWA₀.knownMatch, ⟨?_, ?_, ?_, ?_⟩,
      fun cname _ _ _ _ _ _ hCls => (hNoDef' cname hCls).elim⟩ <;> (intro _ _ h; cases h)
  case admit =>
    intro hE₀' rows' hEr L₀ inp1 inds ctors header input1 input3 recnames nst1 i0 hadd hcb htEq hevEq hIndsB hCtorsB
      hHdrNames hInp1Eq hxN01 hxL01 ⟨hi0At, hNodupB, hTakenB, hRecTakenB, hE3, hK3⟩ ht3Eq hchk3Eq hrrn hNstProv
    obtain ⟨hindsEq, hctorsEq, hi0From⟩ := empty_block_shape hTypes hNoCtors hIndsB hCtorsB hNodupB hi0At
    refine ⟨?_, ?_⟩
    · obtain ⟨nst, inp1', inp2_0, hnew, hrep⟩ := hNstProv
      exact nested_mapping_nil_of_no_ctors (ctors := alloc.vec.Vec.deref ctors)
        (by rw [vec_deref_val]; exact hctorsEq) hnew hrep
    intro inp2 out4 decls recursive reflexive res ils hgn hNst2 hgi ⟨hEnv2, hxN2, hxL2⟩ hok2 hlw2 hinst2 ck1 G1 Δ1 ul params pqs
      names levels ds ck3 G3 Δ3 shapes ck5 G5 Δ5 b t7 hInv1 hWExt1 hECk1 ⟨hck1env, hck3map⟩ hLvl1 hLvls1 hRun1 hPlen1 hDs1 hIlsLen1
      hck3 hWExt3 hInv5 hWExt5 ht7Sc ht7Ip ht7Lv hNamesMap hGenProv ck7 G7 Δ7 ck8 recps kLike elim selfRec Pv Mv Miv
      Rs Is dsMeta hInv7 hWExt7 hCk7T hCk7Prov hRecDecl hSrNames hSrUniv hSrK hCerts hDeclOut hkEq hbt hbf
      ⟨hMetaRow, hELive⟩
    obtain ⟨⟨hi0Name, hi0Ps, hi0Ty, hi0Kind, hi0Uns, hi0Part, -, -, -, -⟩, hi0Np, hi0Idx⟩ := hi0From
    have henv1 : input1.env = inp.env := by rw [hInp1Eq]
    obtain ⟨input1', -, h1'env, -, hrr⟩ := hrrn
    have hHdr1 : (alloc.vec.Vec.deref header.names).val = [tyb.signature.name] := by
      rw [vec_deref_val, hHdrNames, hindsEq]; simp [hi0Name]
    obtain ⟨hrecV, hin3⟩ := reserved_recursor_names_single hHdr1 (by rw [h1'env, henv1]; exact hRecNm) hrr
    have henv3 : input3.env = inp.env := by rw [hin3, h1'env, henv1]
    have hzip : (inds.val.zipIdx 0) = [(i0, 0)] := by rw [hindsEq]; rfl
    rw [hzip] at hDeclOut
    obtain ⟨dRec, hdecls, iq, hIs0, hdRecName, hdRecPs, hdRecUns, hdRecPart, hdRecTy, rules, hdRecKind, hRules⟩ :=
      forall₂_singleton_right hDeclOut
    have hdRecName' : dRec.name = nRec := by
      rw [hSrNames] at hdRecName
      change recnames.val[0]? = some dRec.name at hdRecName
      rw [hrecV] at hdRecName; simp at hdRecName; exact hdRecName.symm
    obtain ⟨il0, hils⟩ : ∃ il0, ils.val = [il0] := by
      match h : ils.val, hIlsLen1 with
      | [x], _ => exact ⟨x, rfl⟩
      | [], hl => rw [hindsEq] at hl; simp at hl
      | _ :: _ :: _, hl => rw [hindsEq] at hl; simp at hl
    have hzip2 : inds.val.zip ils.val = [(i0, il0)] := by rw [hindsEq, hils]; rfl
    rw [hzip2] at hDs1 hMetaRow
    obtain ⟨d0, hds, hd0⟩ := forall₂_singleton_left hDs1
    obtain ⟨m0, hdsMeta, hm0⟩ := forall₂_singleton_left hMetaRow
    have hd0Name : d0.name = tyb.signature.name := by
      obtain ⟨_, _, _, rfl⟩ := hd0; exact hi0Name
    have hm0Name : m0.name = tyb.signature.name := by
      obtain ⟨_, rfl⟩ := hm0; exact hi0Name
    have hbF : b = false := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, helim⟩ := hGenProv
      exact eliminates_only_into_prop_empty (by change inds.val.length = 1; rw [hindsEq]; rfl) hctorsEq helim
    -- the new names are fresh
    have hrowsE : rows' tyb.signature.name = none := by
      refine taken_false_rows hEr.table ?_
      rw [← henv1]
      exact hTakenB _ (by simp [blockNames, hindsEq, hi0Name])
    have hrowsR : rows' nRec = none := by
      refine taken_false_rows hEr.table ?_
      rw [← henv3]
      exact (hRecTakenB nRec (by rw [hrecV]; exact List.mem_singleton_self _)).1
    have hneER : tyb.signature.name ≠ nRec := by
      have h := (hRecTakenB nRec (by rw [hrecV]; exact List.mem_singleton_self _)).2.1
      rw [hHdrNames, hindsEq] at h
      intro heq; apply h; simp [hi0Name, heq]
    -- the final rows: the old rows, the family's row, its recursor's row and its metadata row
    have hFinal : ∀ n, (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
              rows')))) n =
        if n = tyb.signature.name then some m0 else if n = nRec then some dRec else rows' n := by
      intro n
      rw [hdsMeta, hdecls, hctorsEq, hds]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [hm0Name, hdRecName', hd0Name]
      by_cases h1 : n = tyb.signature.name
      · subst h1; simp
      · by_cases h2 : n = nRec
        · subst h2; simp [h1]
        · simp [h1, h2, Function.update_of_ne]
    refine ⟨fun n d hd hnone _ _ => ?_, fun n d hd => ?_, emptyGen, ?_, rfl, ?_, ?_, ?_, ?_, decEmpty, ?_⟩
    · rw [hFinal] at hd
      rw [hres1]
      split_ifs at hd ⊢ with h1 h2
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · rw [hnone] at hd; cases hd
    · have h1 : n ≠ tyb.signature.name := fun h => by rw [h, hrowsE] at hd; cases hd
      have h2 : n ≠ nRec := fun h => by rw [h, hrowsR] at hd; cases hd
      rw [hFinal]; simp [h1, h2, hd]
    · rw [hi0Ps, hSigPs]; exact List.nodup_nil
    · rw [hindsEq]; rfl
    · rw [hi0Np, hNp]; rfl
    · rw [hi0Ps, hSigPs]; rfl
    · intro s
      obtain ⟨s, hs⟩ := s
      have hs0 : s = 0 := by change s < 1 at hs; omega
      subst hs0
      simp only [hindsEq, List.getElem_cons_zero]
      rw [hi0Idx, hIdx]; rfl
    have hrowsEq : ∀ n, rows' n = rows n := fun n =>
      Result.ok_injective ((hEr.table.map n).symm.trans (hE.table.map n))
    have hTyCk1 : (engineWorld ck1.en).node i0.d.ty = some (.«Sort» l1) := by
      have h2 := hxN2 _ _ hTyCell
      rw [← hi0Ty] at h2
      exact hWExt1.node _ _ h2
    have hTyNoNames : ∀ c, ¬ CTermNames (engineWorld ck1.en).node i0.d.ty c := by
      intro c hc
      cases hc with
      | const h | projOwner h | projRecv h _ | appL h _ | appR h _ | lamDom h _ | lamBody h _
      | piDom h _ | piBody h _ | letTy h _ | letVal h _ | letBody h _ => rw [hTyCk1] at h; cases h
    refine ⟨hGkmOf hWExt1.known (hKnownNoneOfEnv inp.env knLive0 hNoKnown hKI), fun n d _ hd hs => ?_,
      fun ind hind c hc => ?_, ?_⟩
    · rw [engineWorld_decl_rows hECk1.table] at hd
      obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.mp hd
      rw [hrowsEq] at hd'
      rcases hCov n d' hd' hs.1 hs.2 with h | ⟨job, hjob, -⟩
      · exact h
      · rw [hNoJobs] at hjob; cases hjob
    · rw [hindsEq, List.mem_singleton] at hind; subst hind
      exact (hTyNoNames c hc).elim
    have hNoDefCk1 : ∀ n, ¬ (engineWorld ck1.en).ClassIs n .Definition := by
      intro n h
      apply hNoDef n
      unfold World.ClassIs World.cls at h ⊢
      rw [engineWorld_decl_rows hECk1.table, hrowsEq] at h
      rw [staticWorld_decl_eq_rows hE]
      exact h
    refine ⟨fun sp _ => hB₀Supp sp, ⟨?_, ?_, ?_, ?_⟩, fun cname _ _ _ _ _ _ hCls => (hNoDefCk1 cname hCls).elim,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · rw [hctorsEq]; rfl
    · intro _ _ _; rfl
    · intro _ c _ hc; rw [hctorsEq] at hc; cases hc
    · intro _ _ _ _ hc; rw [hctorsEq] at hc; cases hc
    have hP0 : i0.params.val = 0 := by rw [hi0Np, hNp]; rfl
    have hnd0' : i0.d.params.val.Nodup := by rw [hi0Ps, hSigPs]; exact List.nodup_nil
    have hFirst : ∀ (h : 0 < inds.val.length), inds.val[0]'h = i0 := by intro h; simp [hindsEq]
    have hCellCk1 : ∀ (l : U32) (u : level_ast.Univ), arenaCell inp.t.u.levels l.val = some u →
        arenaCell ck1.en.t.u.levels l.val = some u := fun l u h => hWExt1.srcLevel l u (hxL2 _ _ h)
    refine ⟨?_, ?_⟩
    · intro Δp lv hWFp _ hAll
      obtain ⟨Δ_idx, ty', -, hTyD, -, hTyEq⟩ := hAll ⟨0, by rw [hindsEq]; exact Nat.zero_lt_one⟩
      rw [hFirst] at hTyD
      have hU : Leap.EndStatement.UnivDenotes (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0' l1
          (.succ .zero) := ⟨.succ .zero, .succ (hCellCk1 _ _ hL1) (.zero (hCellCk1 _ _ hL0)), rfl⟩
      have hSortD : ExprDenotes (Metalean.Checker.Value.punitEnv) .all B₀ (arenaCell ck1.en.t.scope.nodes)
          (arenaCell ck1.en.t.u.levels) i0.d.params.val hnd0' .nil (fun _ => none) i0.d.ty (.sort (.succ .zero)) :=
        .sort hTyCk1 hU
      have hdf := exprDenotes_unique_defeq_nil hE₀ hSortD hTyD .sortDF
      rw [ctx_pi_sort_zero _ (by simp [hP0, hindsEq, hi0Idx, hIdx]) lv] at hTyEq
      have hEq : Level.succ Level.zero = lv :=
        TypeEq.sort_inj hE₀ .nil ((TypeEq.ofDefEq hdf).trans hTyEq)
      subst hEq
      refine ⟨fun ν => by rw [cast_level_succ_zero], ctxEquiv_len_zero _ _ hP0, fun s => ?_⟩
      intro _ _ _ _ _ _
      exact ⟨ctxEquiv_len_zero _ _ (by simp [hP0, hindsEq, hi0Idx, hIdx]), .nil⟩
    have hB₀E : ∀ occ, B₀.resolve tyb.signature.name ≠ some occ := by
      intro occ h
      obtain ⟨d, hd, -⟩ := hWA₀.resolveSafe _ occ h
      change (staticWorld inp.t inp.env inp.context inp.context.known).decl tyb.signature.name = some d at hd
      rw [staticWorld_decl_eq_rows hE, ← hrowsEq, hrowsE] at hd; cases hd
    have hNodeCk1 : ∀ e nd, arenaCell inp.t.scope.nodes e.val = some nd → (engineWorld ck1.en).node e = some nd :=
      fun e nd h => hWExt1.node e nd (hxN2 _ _ h)
    have hctx3 : ck3.en.context = synthetic.Context.LIVE := hck3.2.2.1
    have hnames3 : ck3.en.env.names = inp.env.names := by
      rw [hck3.2.2.2.2.1, hck1env, hEnv2, henv3]
    refine ⟨?_, .inr ⟨fun _ c => c.elim0, fun _ c => c.elim0, fun _ c => c.elim0, fun _ c => c.elim0,
      fun _ c => c.elim0⟩, ?_, ?_, ?_, ?_, ?_⟩
    · -- the family's name is fresh
      intro m hm
      rw [hindsEq] at hm
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
      rw [hm, hi0Name]
      refine ⟨fun ⟨occ, h⟩ => hB₀E occ h, fun n d hd he => ?_, fun ind hind hc => ?_⟩
      · have hdecl : (engineWorld ck1.en).decl n = (rows n).map declInfo := by
          rw [engineWorld_decl_rows hECk1.table, hrowsEq]
        have he₀ := cRowEdge_back_static (kn₀ := inp.context.known) hE hNodeCk1 hdecl he
        rw [hdecl] at hd
        exact hNoMention n d (by rw [staticWorld_decl_eq_rows hE]; exact hd) he₀
      · rw [hindsEq, List.mem_singleton] at hind; subst hind
        exact hTyNoNames _ (by rw [← hi0Name] at hc; exact hc)
    · -- no name is a native operation
      intro m occ _ hauth
      exfalso
      obtain ⟨hop, -⟩ := hauth
      have hnat : (engineWorld ck3.en).natOp m ≠ none := by
        simp only [engineWorld]
        rw [dite_eq_left_of_eq_true (eq_true hop)]; simp
      let e0 : nbe.Engine :=
        { ck3.en with t := inp.t, env := inp.env, context := inp.context, known := inp.context.known }
      have hEq : (engineWorld ck3.en).natOp = (staticWorld inp.t inp.env inp.context inp.context.known).natOp := by
        rw [engineWorld_natOp_of_names (e₀ := e0) hnames3]
        exact congrArg World.natOp (engineWorld_eq_staticWorld rfl rfl rfl rfl)
      rw [hEq] at hnat
      obtain ⟨op', hop'⟩ := Option.ne_none_iff_exists'.mp hnat
      exact hNoNatOp m op' hop'
    · intro ct hct; rw [hctorsEq] at hct; cases hct
    · intro ct hct; rw [hctorsEq] at hct; cases hct
    · -- no literal name resolves
      intro _ nm _
      have hlit : ∀ lits : Slice Str, (∀ t ∈ lits.val, ∃ K ∈ knownTexts, t = toStr K) →
          inductive.literal_has_occ ck3.en.env ck3.en.context lits (alloc.vec.Vec.deref nm) ≠ Result.ok true := by
        intro lits hlits h
        unfold inductive.literal_has_occ at h
        obtain ⟨iter, hiter, h1⟩ := bind_eq_ok h
        unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
        cases Result.ok_injective hiter
        obtain ⟨t, ht, n, hr⟩ := literal_has_occ_loop_true _ _ _ _ h1
        obtain ⟨K, hK, rfl⟩ := hlits t (by simpa [sliceRest] using ht)
        rw [hctx3, resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hr
        have hng : nameGet ck3.en.env (toStr K) = nameGet inp.env (toStr K) := by
          unfold nameGet; rw [hck3map, hEnv2, henv3]
        rw [hng, hNoKnown K hK] at hr
        simp at hr
      refine ⟨hlit _ ?_, hlit _ ?_⟩ <;> intro t ht <;>
        simp [term.NAT_LITERAL_NAMES, term.STRING_LITERAL_NAMES, Array.to_slice, Array.make] at ht <;>
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, by simp [knownTexts], rfl⟩
    have hIndAll : ∀ k (hk : k < inds.val.length), inds.val[k]'hk = i0 := by
      intro k hk
      have hk0 : k = 0 := by rw [hindsEq] at hk; simpa using hk
      subst hk0; simp [hindsEq]
    have hDeclAll : ∀ k (hk : k < decls.val.length), decls.val[k]'hk = dRec := by
      intro k hk
      have hk0 : k = 0 := by rw [hdecls] at hk; simpa using hk
      subst hk0; simp [hdecls]
    -- the binding table's coordinates and the final rows' declarations
    have hDeclFinal : ∀ n, (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).decl n =
        (if n = tyb.signature.name then some m0 else if n = nRec then some dRec else rows' n).map declInfo := by
      intro n; rw [staticWorld_decl_eq_rows hELive, hFinal]
    have hm0Safe : (declInfo m0).Safe := by
      obtain ⟨_, rfl⟩ := hm0
      exact ⟨by simp [declInfo]; rw [hi0Uns, hTybSafe], by simp [declInfo]; exact hi0Part⟩
    have hdRecSafe : (declInfo dRec).Safe :=
      ⟨by simp [declInfo]; rw [hdRecUns, hi0Uns, hTybSafe], by simp [declInfo]; exact hdRecPart⟩
    have hm0Kind : ∃ np ni cs r rf ns all res il, m0.kind = .Inductive np ni cs r rf ns all res il := by
      obtain ⟨_, rfl⟩ := hm0; exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    have hNoDefFinal : ∀ n, ¬ (staticWorld inp1.t inp1.env synthetic.Context.LIVE knLive1).ClassIs n .Definition := by
      intro n h
      unfold World.ClassIs World.cls at h
      rw [hDeclFinal] at h
      split_ifs at h with h1 h2
      · obtain ⟨_, _, _, _, _, _, _, _, _, hk⟩ := hm0Kind
        simp [classOf, declInfo, hk] at h
      · simp [classOf, declInfo, hdRecKind] at h
      · apply hNoDef n
        unfold World.ClassIs World.cls
        rw [staticWorld_decl_eq_rows hE, ← hrowsEq]
        exact h
    refine ⟨fun _ c => c.elim0, rfl, hbF.symm, ?_, ⟨fun s occ h => ?_, fun hc => (hc hctorsEq).elim⟩,
      fun j hj => absurd hj (by rw [hctorsEq]; exact Nat.not_lt_zero _), ⟨fun s hsD occ h => ?_, fun s => ?_, ?_,
      fun hc => (hc hctorsEq).elim⟩, fun n dRaw occ hr h => ?_, fun n occ h => ?_,
      fun _ _ hf => (hFootEmpty hf).elim, fun sp _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the earlier blocks' decorations
      intro ι' η dec₁ hd
      change (B₀.indDecor η).map _ = some dec₁ at hd
      cases h0 : B₀.indDecor η with
      | none => rw [h0] at hd; cases hd
      | some dec₀ =>
        rw [h0] at hd
        exact ⟨dec₀, rfl, (Option.some.inj hd).symm⟩
    · -- the family's coordinate
      have hs0 : s = ⟨0, by decide⟩ := Subsingleton.elim _ _
      subst hs0
      rw [hIndAll, hi0Name, hres1] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      rw [hcoord1]; simp
    · -- the recursor's coordinate
      have hs0 : s = ⟨0, by decide⟩ := Subsingleton.elim _ _
      subst hs0
      rw [hDeclAll, hdRecName', hres1] at h
      simp only [Ne.symm hneER, ↓reduceIte, Option.some.injEq] at h
      subst h
      rw [hcoord1]; simp [Ne.symm hOccNe]
    · -- the family's name resolves
      exact ⟨occE, by rw [hIndAll, hi0Name, hres1]; simp⟩
    · -- the former is a literal `Sort`
      intro i hi
      rw [hindsEq, List.mem_singleton] at hi; subst hi
      exact ⟨_, .sort hTyCk1, fun j hj => absurd hj (by simp [hP0, hi0Idx, hIdx])⟩
    · -- the old rows keep their occurrences
      have h1 : n ≠ tyb.signature.name := fun he => by rw [he, hrowsE] at hr; cases hr
      have h2 : n ≠ nRec := fun he => by rw [he, hrowsR] at hr; cases hr
      rw [hres1] at h; simpa [h1, h2] using h
    · -- every resolved name has a safe row
      rw [hres1] at h
      split_ifs at h with h1 h2
      · exact ⟨declInfo m0, by rw [hDeclFinal]; simp [h1], hm0Safe⟩
      · exact ⟨declInfo dRec, by rw [hDeclFinal]; simp only [eq_false h1, eq_true h2, ↓reduceIte]; rfl, hdRecSafe⟩
      · obtain ⟨d, hd, hsafe⟩ := hWA₀.resolveSafe n occ h
        change (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d at hd
        rw [staticWorld_decl_eq_rows hE, ← hrowsEq] at hd
        exact ⟨d, by rw [hDeclFinal]; simp only [h1, h2, ↓reduceIte]; exact hd, hsafe⟩
    · -- no known name after the block
      exact hGkmOf rfl (hKnownNoneOfEnv inp1.env knLive1 (by rw [← hevEq]; exact hNoKnown')
        (by rw [← hevEq]; exact hKOut))
    · -- a constructor coordinate is an old one
      intro n d occ ι' η sSort c hd h hco hnot
      rw [hres1] at h
      split_ifs at h with h1 h2
      · cases Option.some.inj h; rw [hcoord1] at hco; simp at hco
      · cases Option.some.inj h; rw [hcoord1] at hco; simp [Ne.symm hOccNe] at hco
      · exfalso
        apply hnot
        refine ⟨?_, h⟩
        rw [hDeclFinal] at hd; simp only [h1, h2, ↓reduceIte] at hd
        rw [staticWorld_decl_eq_rows hEL, ← hrowsEq]
        exact hd
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · -- no spelling is supported
      intro ofL h
      exfalso
      revert h
      simp [litC, extendBindingSnocInd, supportOf, emptyGen]
    · -- nothing is a definition
      intro cname _ _ _ _ _ _ hCls
      exact (hNoDefFinal cname hCls).elim
    · -- the earlier blocks' projections: `PUnit`'s constructor has no fields
      intro ι' η₀ sSort c hi ℓ ls j
      cases η₀ with
      | here => exact j.elim0
      | there η' => cases η'
    · -- no constructor
      dsimp only [NewIndPropProjOblig]
      intro sSort c
      exact c.elim0

#print axioms m1_step_declare_empty

end Layered.Check
