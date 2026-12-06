import Layered.Check.EntryPointsSoundness
import Layered.Check.DropRecs

/-!
# World Agreement Across a Rewind of the Node Arena

`commit_inner` cuts the node arena back to its checkpoint after a record (`parse.rs:681-694`). The rows the
record leaves decode below the checkpoint, so their readings in the logical world, taken over the cut arena,
are the readings over the full one.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement
open Metalean Metalean.Checker.Value Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

variable {nodes₀ nodes₁ : Nat → Option expr_ast.Node}

/-- A handle that decodes in a sub-arena has its cell and its children's decodings there. -/
theorem restrict_node (hsub : ∀ i x, nodes₁ i = some x → nodes₀ i = some x) {e : U32} {y : expr_ast.Node}
    (hc : nodes₀ e.val = some y) (hd : ∃ raw, RawTermDenotes nodes₁ e raw) :
    nodes₁ e.val = some y ∧ ∀ c ∈ nodeChildren y, ∃ raw, RawTermDenotes nodes₁ c raw := by
  obtain ⟨raw, hr⟩ := hd
  obtain ⟨x, hx, hch⟩ := rawDenotes_children hr
  have h0 := hsub _ _ hx
  rw [hc] at h0
  cases Option.some.inj h0
  exact ⟨hx, hch⟩

theorem exprDenotes_restrict {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre} {levels : Nat → Option level_ast.Univ}
    (hsub : ∀ i x, nodes₁ i = some x → nodes₀ i = some x)
    {ps : List U32} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)}
    {e : U32} {e' : Expr ζ ps.length n}
    (hden : ExprDenotes E K B nodes₀ levels ps hnodup Ξ φ e e') :
    (∃ raw, RawTermDenotes nodes₁ e raw) → ExprDenotes E K B nodes₁ levels ps hnodup Ξ φ e e' := by
  induction hden with
  | bound hlt hc => exact fun hd => .bound hlt (restrict_node hsub hc hd).1
  | free hc hfv => exact fun hd => .free (restrict_node hsub hc hd).1 hfv
  | sort hc hu => exact fun hd => .sort (restrict_node hsub hc hd).1 hu
  | const hc hres hco hls hdt => exact fun hd => .const (restrict_node hsub hc hd).1 hres hco hls hdt
  | app hc _ _ ihf iha =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .app h1 (ihf (hch _ (by simp [nodeChildren]))) (iha (hch _ (by simp [nodeChildren])))
  | lam hc _ _ iht ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .lam h1 (iht (hch _ (by simp [nodeChildren]))) (ihb (hch _ (by simp [nodeChildren])))
  | pi hc _ _ iht ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .pi h1 (iht (hch _ (by simp [nodeChildren]))) (ihb (hch _ (by simp [nodeChildren])))
  | letE hc _ _ _ iht ihv ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .letE h1 (iht (hch _ (by simp [nodeChildren]))) (ihv (hch _ (by simp [nodeChildren])))
      (ihb (hch _ (by simp [nodeChildren])))
  | natLit hc hlit => exact fun hd => .natLit (restrict_node hsub hc hd).1 hlit
  | strLit hc hlit => exact fun hd => .strLit (restrict_node hsub hc hd).1 hlit
  | proj hc hres hco hdec huniq hlt hfi _ hsty hK hgp ihs =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .proj h1 hres hco hdec huniq hlt hfi (ihs (hch _ (by simp [nodeChildren]))) hsty hK hgp

theorem exprProjTeleOK_restrict {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    (hsub : ∀ i x, nodes₁ i = some x → nodes₀ i = some x)
    {ℓ n : Nat} {e : U32} {e' : Expr ζ ℓ n}
    (hpt : ExprProjTeleOK E B nodes₀ e e') :
    (∃ raw, RawTermDenotes nodes₁ e raw) → ExprProjTeleOK E B nodes₁ e e' := by
  induction hpt with
  | bound hc => exact fun hd => .bound (restrict_node hsub hc hd).1
  | free hc => exact fun hd => .free (restrict_node hsub hc hd).1
  | sort hc => exact fun hd => .sort (restrict_node hsub hc hd).1
  | const hc => exact fun hd => .const (restrict_node hsub hc hd).1
  | app hc _ _ ihf iha =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .app h1 (ihf (hch _ (by simp [nodeChildren]))) (iha (hch _ (by simp [nodeChildren])))
  | lam hc _ _ iht ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .lam h1 (iht (hch _ (by simp [nodeChildren]))) (ihb (hch _ (by simp [nodeChildren])))
  | pi hc _ _ iht ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .pi h1 (iht (hch _ (by simp [nodeChildren]))) (ihb (hch _ (by simp [nodeChildren])))
  | letE hc _ _ _ iht ihv ihb =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .letE h1 (iht (hch _ (by simp [nodeChildren]))) (ihv (hch _ (by simp [nodeChildren])))
      (ihb (hch _ (by simp [nodeChildren])))
  | natLit hc => exact fun hd => .natLit (restrict_node hsub hc hd).1
  | strLit hc => exact fun hd => .strLit (restrict_node hsub hc hd).1
  | proj hc hres hco hdec huniq hlt hfi _ hpt ihs =>
    intro hd
    obtain ⟨h1, hch⟩ := restrict_node hsub hc hd
    exact .proj h1 hres hco hdec huniq hlt hfi (ihs (hch _ (by simp [nodeChildren]))) hpt

theorem piBodyAt_sub (hsub : ∀ i x, nodes₁ i = some x → nodes₀ i = some x) {e : U32} {k : Nat} {b : U32}
    (h : PiBodyAt nodes₁ e k b) : PiBodyAt nodes₀ e k b := by
  induction h with
  | zero hc => exact .zero (hsub _ _ hc)
  | succ hc _ ih => exact .succ (hsub _ _ hc) ih

theorem nodesAvoids_sub (hsub : ∀ i x, nodes₁ i = some x → nodes₀ i = some x) {e : U32} {i : Nat}
    (h : NodesAvoids nodes₁ e i) : NodesAvoids nodes₀ e i := by
  induction h with
  | bound hc hj => exact .bound (hsub _ _ hc) hj
  | free hc => exact .free (hsub _ _ hc)
  | sort hc => exact .sort (hsub _ _ hc)
  | const hc => exact .const (hsub _ _ hc)
  | nat hc => exact .nat (hsub _ _ hc)
  | str hc => exact .str (hsub _ _ hc)
  | app hc _ _ ihf iha => exact .app (hsub _ _ hc) ihf iha
  | lam hc _ _ ihd ihb => exact .lam (hsub _ _ hc) ihd ihb
  | pi hc _ _ ihd ihb => exact .pi (hsub _ _ hc) ihd ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hsub _ _ hc) iht ihv ihb
  | proj hc _ ihs => exact .proj (hsub _ _ hc) ihs

/-- The handles of a row: its type, a definition's value and a recursor's rule right-hand sides. -/
def RowHandles (P : U32 → Prop) (d : DeclInfo) : Prop :=
  P d.ty ∧ (∀ val hints, d.kind = .Definition val hints → P val) ∧
    ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val, P r.rhs

/-- A row reads in a logical world over a sub-arena in which its handles decode as it reads over the full
arena. -/
theorem rowReadsAsC_restrict {L : LogicalWorld} {d : DeclInfo} {occ : Occurrence}
    (nodes' : Nat → Option expr_ast.Node) (hsub : ∀ i x, nodes' i = some x → L.nodes i = some x)
    (hR : RowHandles (fun e => ∃ raw, RawTermDenotes nodes' e raw) d)
    (h : RowReadsAsC L d occ) : RowReadsAsC { L with nodes := nodes' } d occ := by
  obtain ⟨hty, hval, hrhs⟩ := hR
  obtain ⟨rc, hnd, ty₀, u, hco, hden, hpt, htyp, hcoordT, hval', hind, hctor, hrec, hquot⟩ := h
  refine ⟨rc, hnd, ty₀, u, hco, exprDenotes_restrict hsub hden hty, exprProjTeleOK_restrict hsub hpt hty,
    htyp, hcoordT, fun val hints hk hs => ?_, hind, fun ind np nf hk => ?_,
    fun np ni nm nmin rules k ind hk => ?_, hquot⟩
  · obtain ⟨v₀, hd, hp, ht, hc⟩ := hval' val hints hk hs
    exact ⟨v₀, exprDenotes_restrict hsub hd (hval val hints hk), exprProjTeleOK_restrict hsub hp (hval val hints hk),
      ht, hc⟩
  · obtain ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, h6⟩ := hctor ind np nf hk
    refine ⟨ι, η, sSort, c, occInd, h1, h2, h3, h4, h5, fun hl hall hi dec hdec => ?_⟩
    obtain ⟨hEq, hty0, hf⟩ := h6 hl hall hi dec hdec
    exact ⟨hEq, hty0, fun f hf' b hpb hsu hav => hf f hf' b (piBodyAt_sub hsub hpb) hsu (nodesAvoids_sub hsub hav)⟩
  · obtain ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, hrules⟩ := hrec np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
    intro ls l r hr
    obtain ⟨c, occC, rhs₀, a1, a2, a3, hd, hp, a6, a7⟩ := hrules r hr
    exact ⟨c, occC, rhs₀, a1, a2, a3, exprDenotes_restrict hsub hd (hrhs np ni nm nmin rules k ind hk r hr),
      exprProjTeleOK_restrict hsub hp (hrhs np ni nm nmin rules k ind hk r hr), a6, a7⟩

/-- World agreement survives cutting the node arena back to a sub-arena in which every row's handles decode,
when the rows, the universes, the known constants and the native operations stay and authorization only
narrows. -/
theorem worldAgreesC_rewind {W W' : Nbe.World} {g : GenContextC} {K : U32 → Prop} {L : LogicalWorld}
    (hL : WorldAgreesC W g K L) (nodes' : Nat → Option expr_ast.Node)
    (hnode' : ∀ e, W'.node e = nodes' e.val) (hsub : ∀ i x, nodes' i = some x → L.nodes i = some x)
    (hR : ∀ n d, W.decl n = some d → RowHandles (fun e => ∃ raw, RawTermDenotes nodes' e raw) d)
    (hdecl : W'.decl = W.decl) (hsrc : W'.srcLevel = W.srcLevel) (hlev : W'.level = W.level)
    (hknown : W'.known = W.known) (hnatOp : W'.natOp = W.natOp)
    (hauth : ∀ n, W'.authorized n → W.authorized n) :
    WorldAgreesC W' g K { L with nodes := nodes' } := by
  have hnodeSub : ∀ e x, W'.node e = some x → W.node e = some x := fun e x h => by
    rw [hnode'] at h
    exact hL.nodesAgreeInv e x (hsub _ _ h)
  have hedge : ∀ n m, CRowEdge W' n m → CRowEdge W n m := by
    intro n m h
    cases h with
    | ty hd ht => exact .ty (hdecl ▸ hd) (cTermNames_sub hnodeSub ht)
    | defVal hd hs hk ht => exact .defVal (hdecl ▸ hd) hs hk (cTermNames_sub hnodeSub ht)
    | recRuleCtor hd hk hr => exact .recRuleCtor (hdecl ▸ hd) hk hr
    | recRuleRhs hd hk hr ht => exact .recRuleRhs (hdecl ▸ hd) hk hr (cTermNames_sub hnodeSub ht)
    | ctorInduct hd hk => exact .ctorInduct (hdecl ▸ hd) hk
    | recInduct hd hk => exact .recInduct (hdecl ▸ hd) hk
    | indCtor hd hk hc => exact .indCtor (hdecl ▸ hd) hk hc
    | indAll hd hk hm => exact .indAll (hdecl ▸ hd) hk hm
  have hDeclEq : ∀ k, W'.decl k = W.decl k := fun k => by rw [hdecl]
  refine ⟨fun n d occ hd hocc => ?_, fun n occ h => by rw [hdecl]; exact hL.resolveSafe n occ h,
    fun n d hfoot hd hs => hL.resolvesSafeFoot n d (cFootprint_sub hedge hfoot) (hdecl ▸ hd) hs,
    fun sp hsp => by rw [hdecl]; exact hL.spellingsAgree sp hsp,
    ?_, fun e nd h => by rw [hnode'] at h; exact h, fun e nd h => by rw [hnode']; exact h,
    fun n d occ ι η sSort c hd hocc hco => hL.ctorCoordKind n d occ η sSort c (hdecl ▸ hd) hocc hco,
    fun l u h => hL.srcLevelsAgree l u (hsrc ▸ h), fun l u h => hL.levelsAgree l u (hlev ▸ h),
    by simpa only [hdecl] using hL.reservedBuiltins, fun cname op x y r occ rc hcl hop ha hres hocc hco => ?_,
    hL.propProjMotiveOK⟩
  · rw [hdecl] at hd
    exact rowReadsAsC_restrict nodes' hsub (hR n d hd) (hL.declSound n d occ hd hocc)
  · cases hL.knownMatch
    constructor <;> rwa [hknown]
  · have hcl' : W.ClassIs cname .Definition := by
      unfold World.ClassIs World.cls at hcl ⊢; rw [hdecl] at hcl; exact hcl
    exact hL.nativeSound cname op x y r occ rc hcl' (hnatOp ▸ hop) (hauth cname ha)
      (nativeResult_congr hDeclEq hknown hres) hocc hco

#print axioms worldAgreesC_rewind

end Layered.Check
