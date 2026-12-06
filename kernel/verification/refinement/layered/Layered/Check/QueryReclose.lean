import Layered.Check.Query

/-!
# Reclosing Opened Queries (`check.rs:266-302`)

`Input::whnf_under` and `Input::infer_under` close their result over the opened locals again with
`Checker::bind`, as λs or Πs, dropping let values. Each reclosed domain is the opened local's type
closed over the locals before it, so it reads as the corresponding source binder's type in the source
telescope before that binder; the reclosed body reads in the whole source telescope as the result read
under the opened locals.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms

namespace Layered.Check

/-- Binders of one kind (λ for `lam`, Π otherwise) from `e` with domains `ds`, outermost first, and
body `body`. -/
inductive ReclosedBinders (nodes : Nat → Option expr_ast.Node) (lam : Bool) : U32 → List U32 → U32 → Prop
  | nil {e : U32} : ReclosedBinders nodes lam e List.nil e
  | cons {e d b body : U32} {ds : List U32} :
      nodes e.val = some (if lam then .Lam d b else .Pi d b) → ReclosedBinders nodes lam b ds body →
      ReclosedBinders nodes lam e (d :: ds) body

/-- A term denoting `bindRaw lam xs rb` under the closing stack `clos` has a binder per pair of `xs`:
the `i`-th domain denotes the pair's type closed over the variables of the pairs before it, and the body
denotes `rb` closed over all of them. -/
theorem bindRaw_reclosed (lam : Bool) {nodes : Nat → Option expr_ast.Node} {rb : RawTerm} :
    ∀ (xs : List (U32 × RawTerm)) (clos : List U32) {e : U32},
      RawTermDenotes nodes e (closeStack (bindRaw lam xs rb) clos 0) →
      ∃ ds body, ReclosedBinders nodes lam e ds body ∧ ds.length = xs.length ∧
        (∀ i (hi : i < ds.length) (hx : i < xs.length),
          RawTermDenotes nodes ds[i] (closeStack xs[i].2 (((xs.take i).map Prod.fst).reverse ++ clos) 0)) ∧
        RawTermDenotes nodes body (closeStack rb ((xs.map Prod.fst).reverse ++ clos) 0)
  | [], clos, e, h => ⟨[], e, .nil, rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by simpa [bindRaw] using h⟩
  | x :: xs, clos, e, h => by
    rw [show bindRaw lam (x :: xs) rb = binderRaw lam x.2 ((bindRaw lam xs rb).close x.1 0) from rfl,
      closeStack_binderRaw] at h
    have hB : closeStack ((bindRaw lam xs rb).close x.1 0) clos 1 =
        closeStack (bindRaw lam xs rb) (x.1 :: clos) 0 := rfl
    rw [hB] at h
    have key : ∀ {d b : U32}, nodes e.val = some (if lam then .Lam d b else .Pi d b) →
        RawTermDenotes nodes d (closeStack x.2 clos 0) →
        RawTermDenotes nodes b (closeStack (bindRaw lam xs rb) (x.1 :: clos) 0) →
        ∃ ds body, ReclosedBinders nodes lam e ds body ∧ ds.length = (x :: xs).length ∧
          (∀ i (hi : i < ds.length) (hx : i < (x :: xs).length),
            RawTermDenotes nodes ds[i]
              (closeStack (x :: xs)[i].2 ((((x :: xs).take i).map Prod.fst).reverse ++ clos) 0)) ∧
          RawTermDenotes nodes body (closeStack rb (((x :: xs).map Prod.fst).reverse ++ clos) 0) := by
      intro d b hc hd hb
      obtain ⟨ds, body, hR, hlen, hds, hbody⟩ := bindRaw_reclosed lam xs (x.1 :: clos) hb
      refine ⟨d :: ds, body, .cons hc hR, by simp [hlen], fun i hi hx => ?_, by simpa using hbody⟩
      cases i with
      | zero => simpa using hd
      | succ i =>
        simpa [List.take_succ_cons, List.append_assoc] using
          hds i (by simp at hi; omega) (by simp at hx; omega)
    cases lam with
    | true =>
      simp only [binderRaw] at h
      cases h with | lam hc hd hb => exact key (by simpa using hc) hd hb
    | false =>
      simp only [binderRaw] at h
      cases h with | pi hc hd hb => exact key (by simpa using hc) hd hb

#print axioms bindRaw_reclosed

/-- An opened local's type has a raw denotation. -/
theorem OpenedBinder.raw {nodes : Nat → Option expr_ast.Node} {args : List RawTerm}
    {b : U32 ⊕ (U32 × U32)} {z : U32 × Option U32} (h : OpenedBinder nodes args b z) :
    ∃ r, RawTermDenotes nodes z.1 r := by
  rcases b with t | ⟨t, v⟩
  · obtain ⟨-, rt, -, hz⟩ := h
    exact ⟨_, hz⟩
  · obtain ⟨rt, -, -, -, -, hz, -⟩ := h
    exact ⟨_, hz⟩

/-- The `j`-th local opened from slot `p` has the free identity `p + j`. -/
theorem OpenedBinders.ids_val {nodes : Nat → Option expr_ast.Node} :
    ∀ {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))} {ids : List U32}
      {zs : List (U32 × Option U32)}, OpenedBinders nodes args p bs ids zs →
      ∀ j (hj : j < ids.length), ids[j].val = p + j
  | _, _, [], [], [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _, _, _ :: _, _ :: _, _ :: _, ⟨hi, _, h⟩, j, hj => by
    cases j with
    | zero => simpa using hi
    | succ j =>
      have := OpenedBinders.ids_val h j (by simp at hj; omega)
      simp only [List.getElem_cons_succ]
      omega

/-- The handles of the opened locals are bound variable handles of the checker's locals, typed by the
opened locals' types. -/
theorem opened_varOK {a : verified_arena.Arena expr_ast.Node} {locals : alloc.vec.Vec (U32 × Option U32)} :
    ∀ {xs ids : List U32} {args : List RawTerm} {p : Nat} {bs : List (U32 ⊕ (U32 × U32))}
      {zs pre : List (U32 × Option U32)},
      List.Forall₂ (fun (x i : U32) => arenaCell a x.val = some (.Free i)) xs ids →
      OpenedBinders (arenaCell a) args p bs ids zs → locals.val = pre ++ zs → pre.length = p →
      ∃ ys : List (U32 × RawTerm), List.Forall₂ (VarOK a locals) xs ys ∧ ys.map Prod.fst = ids ∧
        ∀ j (h1 : j < ys.length) (h2 : j < zs.length), RawTermDenotes (arenaCell a) zs[j].1 ys[j].2
  | [], [], _, _, [], [], _, .nil, _, _, _ => ⟨[], .nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: xs, i :: ids, args, p, b :: bs, z :: zs, pre, .cons hx hxs, ⟨hi, hb, hob⟩, hloc, hpre => by
    obtain ⟨r, hr⟩ := hb.raw
    obtain ⟨ys, hys, hfst, hraw⟩ := opened_varOK (pre := pre ++ [z]) hxs hob (by rw [hloc]; simp) (by simp [hpre])
    refine ⟨(i, r) :: ys, .cons ⟨z.1, z.2, hx, ?_, hr⟩ hys, by simp [hfst], fun j h1 h2 => ?_⟩
    · rw [hloc, hi, ← hpre]
      simp
    · cases j with
      | zero => exact hr
      | succ j => exact hraw j (by simp at h1; omega) (by simp at h2; omega)
  | [], _ :: _, _, _, _, _, _, h, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h, _, _, _ => by cases h
  | [], [], _, _, _ :: _, _, _, _, h, _, _ => by cases h
  | [], [], _, _, [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, _ :: _, _, _, [], _, _, _, h, _, _ => by cases h
  | _ :: _, _ :: _, _, _, _ :: _, [], _, _, h, _, _ => by cases h

/-- A list of distinct `U32`s has at most `2 ^ 32` elements. -/
theorem u32_nodup_length_le {l : List U32} (h : l.Nodup) : l.length ≤ 2 ^ 32 := by
  have hm : (l.map (fun x : U32 => x.val)).Nodup :=
    h.map (fun a b hab => UScalar.eq_of_val_eq hab)
  have hsub : (l.map (fun x : U32 => x.val)).toFinset ⊆ Finset.range (2 ^ 32) := by
    intro v hv
    simp only [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨x, -, rfl⟩ := hv
    simp only [Finset.mem_range]
    have := x.hBounds
    simpa using this
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hm, Finset.card_range, List.length_map] at this

#print axioms opened_varOK

theorem ReclosedBinders.peelLams {nodes : Nat → Option expr_ast.Node} {e body : U32} {ds : List U32}
    (h : ReclosedBinders nodes true e ds body) : peelWrittenLams nodes ds.length e = some (ds, body) := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp [peelWrittenLams, hc, ih]

theorem ReclosedBinders.peelPis {nodes : Nat → Option expr_ast.Node} {e body : U32} {ds : List U32}
    (h : ReclosedBinders nodes false e ds body) : peelWrittenPis nodes ds.length e = some (ds, body) := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp [peelWrittenPis, hc, ih]

/-- `open` pushes one local handle per binder it opens on the first operand. -/
theorem openSteps_locals {q : Usize} {c c' : check.Checker} {ls ls' : alloc.vec.Vec U32} {e body : U32} {k : Nat}
    (h : OpenSteps q c ls e k c' ls' body) : ∃ ys, ls'.val = ls.val ++ ys ∧ (q = 0#usize → ys.length = k) := by
  induction h with
  | done => exact ⟨[], by simp, fun _ => rfl⟩
  | @lamFirst c ls e ty b ty1 t1 x c1 ls1 k c' ls' body _ _ _ _ hpush _ ih =>
    obtain ⟨ys, hys, hl⟩ := ih
    exact ⟨x :: ys, by rw [hys, vec_push_val hpush]; simp, fun hq => by simp [hl hq]⟩
  | @letFirst c ls e ty v b ty1 t1 v1 t2 x c1 ls1 k c' ls' body _ _ _ _ _ hpush _ ih =>
    obtain ⟨ys, hys, hl⟩ := ih
    exact ⟨x :: ys, by rw [hys, vec_push_val hpush]; simp, fun hq => by simp [hl hq]⟩
  | lamLater hq _ _ ih =>
    obtain ⟨ys, hys, -⟩ := ih
    exact ⟨ys, hys, fun h0 => absurd h0 hq⟩
  | letLater hq _ _ ih =>
    obtain ⟨ys, hys, -⟩ := ih
    exact ⟨ys, hys, fun h0 => absurd h0 hq⟩

/-- Fewer than `2 ^ 32` locals are opened from a term: their handles are distinct `Free` nodes and the
term's own handle is a binder node. -/
theorem opened_vars_small {nodes : Nat → Option expr_ast.Node} {xs ids : List U32} {e : U32} {k : Nat}
    {r : List (U32 ⊕ (U32 × U32)) × U32}
    (hxs : List.Forall₂ (fun (x i : U32) => nodes x.val = some (.Free i)) xs ids) (hnd : ids.Nodup)
    (hpeel : peelWrittenBinders nodes (k + 1) e = some r) : xs.length < 2 ^ 32 := by
  have hfree : ∀ x ∈ xs, ∃ i ∈ ids, nodes x.val = some (.Free i) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨ids[j]'(hxs.length_eq ▸ hj), List.getElem_mem _, hxs.get hj (hxs.length_eq ▸ hj)⟩
  have hxnd : xs.Nodup := by
    clear hfree hpeel
    induction hxs with
    | nil => exact .nil
    | @cons x i xs ids hx hrest ih =>
      have hnd' := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd'.2⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
      have h2 := hrest.get hj (hrest.length_eq ▸ hj)
      simp only [List.get_eq_getElem] at h2
      rw [hx] at h2
      cases h2
      exact hnd'.1 (List.getElem_mem _)
  have hne : e ∉ xs := by
    intro hmem
    obtain ⟨i, -, hc⟩ := hfree e hmem
    simp [peelWrittenBinders, hc] at hpeel
  have := u32_nodup_length_le (List.nodup_cons.mpr ⟨hne, hxnd⟩)
  simp at this
  omega

section
open Metalean Metalean.Checker.Value CategoryTheory Layered.Nbe Layered.Nbe.Sound

/-- Safely scoped syntax decodes to a raw term without free variables whose loose bound variables lie
below the scoping depth. -/
theorem safeScoped_raw {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {A : CapturedArenas} {ps : List U32} {d : Nat} {e : U32} (hs : SafeScopedExpr B A ps d e) :
    ∀ {r : RawTerm}, RawTermDenotes A.nodes e r → (∀ i, ¬ FreeIn i r) ∧ r.maxBound ≤ d := by
  induction hs with
  | bound hc hlt =>
    intro r hr
    cases hr with
    | bound hc' => rw [hc] at hc'; cases hc'; exact ⟨fun _ h => h, by simp only [RawTerm.maxBound]; omega⟩
    | _ => simp_all
  | sort hc _ =>
    intro r hr
    cases hr with
    | sort _ => exact ⟨fun _ h => h, Nat.zero_le _⟩
    | _ => simp_all
  | const hc _ _ =>
    intro r hr
    cases hr with
    | const _ => exact ⟨fun _ h => h, Nat.zero_le _⟩
    | _ => simp_all
  | app hc _ _ ihf iha =>
    intro r hr
    cases hr with
    | app hc' hf ha =>
      rw [hc] at hc'; cases hc'
      obtain ⟨f1, f2⟩ := ihf hf
      obtain ⟨a1, a2⟩ := iha ha
      exact ⟨fun i h => h.elim (f1 i) (a1 i), by simp only [RawTerm.maxBound]; omega⟩
    | _ => simp_all
  | lam hc _ _ iht ihb =>
    intro r hr
    cases hr with
    | lam hc' ht hb =>
      rw [hc] at hc'; cases hc'
      obtain ⟨t1, t2⟩ := iht ht
      obtain ⟨b1, b2⟩ := ihb hb
      exact ⟨fun i h => h.elim (t1 i) (b1 i), by simp only [RawTerm.maxBound]; omega⟩
    | _ => simp_all
  | pi hc _ _ iht ihb =>
    intro r hr
    cases hr with
    | pi hc' ht hb =>
      rw [hc] at hc'; cases hc'
      obtain ⟨t1, t2⟩ := iht ht
      obtain ⟨b1, b2⟩ := ihb hb
      exact ⟨fun i h => h.elim (t1 i) (b1 i), by simp only [RawTerm.maxBound]; omega⟩
    | _ => simp_all
  | letE hc _ _ _ iht ihv ihb =>
    intro r hr
    cases hr with
    | letE hc' ht hv hb =>
      rw [hc] at hc'; cases hc'
      obtain ⟨t1, t2⟩ := iht ht
      obtain ⟨v1, v2⟩ := ihv hv
      obtain ⟨b1, b2⟩ := ihb hb
      exact ⟨fun i h => h.elim (t1 i) (fun h => h.elim (v1 i) (b1 i)), by simp only [RawTerm.maxBound]; omega⟩
    | _ => simp_all
  | proj hc _ _ ihs =>
    intro r hr
    cases hr with
    | proj hc' hs =>
      rw [hc] at hc'; cases hc'
      obtain ⟨s1, s2⟩ := ihs hs
      exact ⟨fun i h => s1 i h, by simpa only [RawTerm.maxBound] using s2⟩
    | _ => simp_all
  | natLit hc _ _ =>
    intro r hr
    cases hr with
    | natLit _ => exact ⟨fun _ h => h, Nat.zero_le _⟩
    | _ => simp_all
  | strLit hc _ =>
    intro r hr
    cases hr with
    | strLit _ => exact ⟨fun _ h => h, Nat.zero_le _⟩
    | _ => simp_all

/-- The body under peeled written binders of safely scoped syntax is safely scoped under them. -/
theorem safeScoped_peel {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {A : CapturedArenas} {ps : List U32} :
    ∀ (n : Nat) {d : Nat} {e body : U32} {bs : List (U32 ⊕ (U32 × U32))},
      SafeScopedExpr B A ps d e → peelWrittenBinders A.nodes n e = some (bs, body) →
      SafeScopedExpr B A ps (d + n) body
  | 0, d, e, body, bs, hs, h => by
    simp only [peelWrittenBinders, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa using hs
  | n + 1, d, e, body, bs, hs, h => by
    unfold peelWrittenBinders at h
    cases hs with
    | lam hc _ hb =>
      rw [hc] at h
      obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ : _ ∧ q.2 = body := by simpa using hq'
      have := safeScoped_peel n hb (bs := q.1) (by simpa using hq)
      rwa [show d + 1 + n = d + (n + 1) by omega] at this
    | letE hc _ _ hb =>
      rw [hc] at h
      obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨-, rfl⟩ : _ ∧ q.2 = body := by simpa using hq'
      have := safeScoped_peel n hb (bs := q.1) (by simpa using hq)
      rwa [show d + 1 + n = d + (n + 1) by omega] at this
    | bound hc _ | sort hc _ | const hc _ _ | app hc _ _ | pi hc _ _ | proj hc _ _ | natLit hc _ _
    | strLit hc _ =>
      rw [hc] at h
      cases h

#print axioms safeScoped_peel

/-- Closing the opened locals `ids` back over a term read under them gives the same reading in the
source telescope with no free variables. -/
theorem exprDenotes_reclose {L : LogicalWorld} {n m : Nat} {Ξ : LocalTele L.ζ L.ps.length n m}
    {ids : List U32} (hlen : ids.length = n) (hnd : ids.Nodup) {b eCl : U32}
    {b' : Expr L.ζ L.ps.length n} {rb : RawTerm}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ
      (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
        (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var n))) b b')
    (hpt : ExprProjTeleOK L.E L.B L.nodes b b') (hrb : RawTermDenotes L.nodes b rb)
    (heCl : RawTermDenotes L.nodes eCl (closeStack rb ids.reverse 0)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) eCl b' ∧
      ExprProjTeleOK L.E L.B L.nodes eCl b' := by
  have hn : n = 0 + ids.reverse.length := by simp [hlen]
  subst hn
  have hφ : (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
      (fun v => (⟨v.val, by have := v.isLt; omega⟩ : Var (0 + ids.reverse.length)))) =
      extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse := by
    funext fv
    cases extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv <;> rfl
  rw [hφ] at hden
  have h := exprDenotes_closeStack (fun _ _ => rfl) (List.nodup_reverse.mpr hnd) hden hpt hrb heCl
  have hl : liftFreeN (n := 0) ids.reverse.length (fun _ => none) = fun _ => none := by
    funext fv
    rw [liftFreeN_apply]
    rfl
  rwa [hl] at h

#print axioms exprDenotes_reclose

/-- The domains `ds` of reclosed binders read, each in the entries of `Ξ` before it, as the type of
the corresponding entry of `Ξ`. -/
inductive DomainsRead (L : LogicalWorld) :
    List U32 → {k m : Nat} → LocalTele L.ζ L.ps.length k m → Prop
  | nil : DomainsRead L List.nil .nil
  | snocVar {ds : List U32} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m} {d : U32}
      {A : Expr L.ζ L.ps.length k} :
      DomainsRead L ds Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) d A →
      ExprProjTeleOK L.E L.B L.nodes d A →
      DomainsRead L (ds ++ [d]) (Ξ.snocVar A)
  | snocLet {ds : List U32} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m} {d : U32}
      {A V : Expr L.ζ L.ps.length k} :
      DomainsRead L ds Ξ →
      ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) d A →
      ExprProjTeleOK L.E L.B L.nodes d A →
      DomainsRead L (ds ++ [d]) (Ξ.snocLet A V)

/-- An opened local's type, closed back over the locals opened before it, reads as the source binder's
type in the telescope before it. -/
theorem reclosedDomain_reads {L : LogicalWorld} {k m : Nat} {Ξ : LocalTele L.ζ L.ps.length k m}
    {ids : List U32} (hlen : ids.length = k) (hnd : ids.Nodup) {t z d : U32} {rt rz : RawTerm}
    {A : Expr L.ζ L.ps.length k}
    (hden : ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) t A)
    (hpt : ExprProjTeleOK L.E L.B L.nodes t A) (hrt : RawTermDenotes L.nodes t rt)
    (hz : RawTermDenotes L.nodes z (rt.substBlock (ids.map .free) 0)) (hrz : RawTermDenotes L.nodes z rz)
    (hd : RawTermDenotes L.nodes d (closeStack rz ids.reverse 0)) :
    ExprDenotes L.E .all L.B L.nodes L.srcLevels L.ps L.hnodup Ξ (fun _ => none) d A ∧
      ExprProjTeleOK L.E L.B L.nodes d A := by
  obtain rfl := RawTermDenotes.functional hrz hz
  have hmb := exprDenotes_maxBound hden hrt
  obtain ⟨hdz, hpz⟩ := exprDenotes_openFree_aux (k := 0) (fun _ => none) ids (fun _ _ => rfl) hnd hden hpt
    0 (by omega) (fun fv => by simp [liftFreeN, liftFreeN_apply]) hrt (by omega) hz
  exact exprDenotes_reclose hlen hnd hdz hpz hz hd

#print axioms reclosedDomain_reads

/-- The reclosed domains of the locals opened from a read telescope read as its entries' types. -/
theorem domainsRead_of_opened {L : LogicalWorld} {bs : List (U32 ⊕ (U32 × U32))} {k m : Nat}
    {Ξ : LocalTele L.ζ L.ps.length k m} (hP : PeelTeleReads L bs Ξ) :
    ∀ {ids : List U32} {zs : List (U32 × Option U32)} {ds : List U32},
      OpenedBinders L.nodes List.nil 0 bs ids zs → ds.length = bs.length →
      (∀ i (hd : i < ds.length) (hz : i < zs.length), ∃ rz, RawTermDenotes L.nodes zs[i].1 rz ∧
        RawTermDenotes L.nodes ds[i] (closeStack rz (ids.take i).reverse 0)) →
      DomainsRead L ds Ξ := by
  induction hP with
  | nil =>
    intro ids zs ds _ hlen _
    rw [List.eq_nil_of_length_eq_zero hlen]
    exact .nil
  | @snocVar bs k m Ξ t A hP' hden hpt ih =>
    intro ids zs ds hob hlen hds
    obtain ⟨hlb, hlz⟩ := hob.length
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast (by intro h; simp [h] at hlb),
        (List.dropLast_append_getLast _).symm⟩
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast (by intro h; simp [h] at hlz),
        (List.dropLast_append_getLast _).symm⟩
    obtain ⟨ds', d, rfl⟩ : ∃ ds' d, ds = ds' ++ [d] :=
      ⟨ds.dropLast, ds.getLast (by intro h; simp [h] at hlen),
        (List.dropLast_append_getLast _).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', -, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨-, rt, hrt, hz1⟩ := hb
    have hnd' := (OpenedBinders.ids_ge hob').2
    have hk : ids'.length = k := by rw [(hob'.length).1, hP'.length]
    refine .snocVar (ih hob' (by omega) fun j hj hz => ?_) ?_ ?_
    · obtain ⟨rz, h1, h2⟩ := hds j (by simp; omega) (by simp; omega)
      rw [List.getElem_append_left hz] at h1
      rw [List.getElem_append_left hj, List.take_append_of_le_length (by omega)] at h2
      exact ⟨rz, h1, h2⟩
    all_goals
      obtain ⟨rz, h1, h2⟩ := hds ds'.length (by simp) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at h1
      rw [List.getElem_append_right (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)] at h2
      simp only [show ds'.length - zs'.length = 0 by omega, show ds'.length - ds'.length = 0 by omega,
        List.getElem_singleton] at h1 h2
    · exact (reclosedDomain_reads hk hnd' hden hpt hrt hz1 h1 h2).1
    · exact (reclosedDomain_reads hk hnd' hden hpt hrt hz1 h1 h2).2
  | @snocLet bs k m Ξ t v A V hP' hden hpt _ _ ih =>
    intro ids zs ds hob hlen hds
    obtain ⟨hlb, hlz⟩ := hob.length
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨ids', i, rfl⟩ : ∃ ids' i, ids = ids' ++ [i] :=
      ⟨ids.dropLast, ids.getLast (by intro h; simp [h] at hlb),
        (List.dropLast_append_getLast _).symm⟩
    obtain ⟨zs', z, rfl⟩ : ∃ zs' z, zs = zs' ++ [z] :=
      ⟨zs.dropLast, zs.getLast (by intro h; simp [h] at hlz),
        (List.dropLast_append_getLast _).symm⟩
    obtain ⟨ds', d, rfl⟩ : ∃ ds' d, ds = ds' ++ [d] :=
      ⟨ds.dropLast, ds.getLast (by intro h; simp [h] at hlen),
        (List.dropLast_append_getLast _).symm⟩
    simp only [List.length_append, List.length_singleton] at hlb hlz hlen
    obtain ⟨hob', -, hb⟩ := OpenedBinders.of_snoc (by omega) (by omega) hob
    simp only [OpenedBinder, List.nil_append] at hb
    obtain ⟨rt, -, -, -, hrt, hz1, -⟩ := hb
    have hnd' := (OpenedBinders.ids_ge hob').2
    have hk : ids'.length = k := by rw [(hob'.length).1, hP'.length]
    refine .snocLet (ih hob' (by omega) fun j hj hz => ?_) ?_ ?_
    · obtain ⟨rz, h1, h2⟩ := hds j (by simp; omega) (by simp; omega)
      rw [List.getElem_append_left hz] at h1
      rw [List.getElem_append_left hj, List.take_append_of_le_length (by omega)] at h2
      exact ⟨rz, h1, h2⟩
    all_goals
      obtain ⟨rz, h1, h2⟩ := hds ds'.length (by simp) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at h1
      rw [List.getElem_append_right (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)] at h2
      simp only [show ds'.length - zs'.length = 0 by omega, show ds'.length - ds'.length = 0 by omega,
        List.getElem_singleton] at h1 h2
    · exact (reclosedDomain_reads hk hnd' hden hpt hrt hz1 h1 h2).1
    · exact (reclosedDomain_reads hk hnd' hden hpt hrt hz1 h1 h2).2

#print axioms domainsRead_of_opened

/-- The opened frame's free map agrees with the telescope's let substitution, and every opened local
has a reading. -/
theorem freeMapAgrees_of_opened {L : LogicalWorld} {k m : Nat} {ρ : VarMap L.ζ L.ps.length m}
    {σ : Subst L.ζ L.ps.length k m} {ids : List U32} (hlen : ids.length = k) (hnd : ids.Nodup)
    (hids : ∀ j (hj : j < ids.length), ids[j].val = j) (hfresh : ∀ i, k ≤ i → ρ.loc i = none)
    (hFree : FreeMapSound ρ.loc (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
      (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var k))) σ) :
    FreeMapAgrees ρ.loc (fun fv => (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse fv).map
      (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var k))) σ ∧
      ∀ j, j < k → ∃ e, ρ.loc j = some e := by
  have hsome : ∀ j (hj : j < ids.length), ∃ v,
      (extendFreeStack (fun _ => (none : Option (Var 0))) ids.reverse ids[j]).map
        (fun v => (⟨v.val, by have := v.isLt; have := revLen ids; omega⟩ : Var k)) = some v := by
    intro j hj
    obtain ⟨v, hv, -⟩ := extendFreeStack_none_getElem hnd j hj
    exact ⟨_, by rw [hv]; rfl⟩
  refine ⟨⟨hFree, fun fv e he => ?_⟩, fun j hj => ?_⟩
  · by_cases hk : k ≤ fv.val
    · rw [hfresh _ hk] at he
      cases he
    · obtain ⟨v, hv⟩ := hsome fv.val (by omega)
      have hfv : ids[fv.val]'(by omega) = fv := UScalar.eq_of_val_eq (hids _ _)
      rw [hfv] at hv
      have h1 := hFree fv v hv
      rw [he] at h1
      exact ⟨v, hv, (Option.some.inj h1).symm⟩
  · obtain ⟨v, hv⟩ := hsome j (by omega)
    have h1 := hFree _ v hv
    rw [hids] at h1
    exact ⟨_, h1⟩

/-- Domains reading as a well-formed telescope's entry types match them as `QueryPost` asks, in any
captured arenas with the logical world's nodes and levels. -/
theorem returnedDomainsMatch_of_domainsRead {L : LogicalWorld} {ds : List U32} {k m : Nat}
    {Ξ : LocalTele L.ζ L.ps.length k m} (hD : DomainsRead L ds Ξ) (hwf : LocalTeleWF L.E Ξ) :
    (L.E[Ξ.toCtx] ⊢ ok) ∧ ∀ A : CapturedArenas, A.nodes = L.nodes → A.levels = L.srcLevels →
      ReturnedDomainsMatch L.E L.B A L.ps L.hnodup Ξ ds := by
  induction hD with
  | nil => exact ⟨.nil, fun _ _ _ => .nil⟩
  | @snocVar ds k m Ξ d A hD' hd hp ih =>
    cases hwf with
    | snocVar hwf' hA =>
    obtain ⟨hΓ, hR⟩ := ih hwf'
    refine ⟨by simp only [LocalTele.toCtx]; exact hΓ.snoc ⟨_, hA⟩, fun Ar hn hl => ?_⟩
    obtain ⟨nc, lc, ndc, ks, lv, nd⟩ := Ar
    simp only at hn hl
    subst hn hl
    exact .snocVar (hR _ rfl rfl) ⟨hd, hA, fun r' h' =>
      exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hd h' hA⟩ hA
  | @snocLet ds k m Ξ d A V hD' hd hp ih =>
    cases hwf with
    | snocLet hwf' hA hV =>
    obtain ⟨hΓ, hR⟩ := ih hwf'
    refine ⟨by simpa only [LocalTele.toCtx] using hΓ, fun Ar hn hl => ?_⟩
    obtain ⟨nc, lc, ndc, ks, lv, nd⟩ := Ar
    simp only at hn hl
    subst hn hl
    exact .snocLet (hR _ rfl rfl) ⟨hd, hA, fun r' h' =>
      exprDenotes_unique_defeq hΓ (CtxEquiv.refl hΓ) (fun _ => .inl rfl) hd h' hA⟩ hA

#print axioms returnedDomainsMatch_of_domainsRead

end

end Layered.Check
