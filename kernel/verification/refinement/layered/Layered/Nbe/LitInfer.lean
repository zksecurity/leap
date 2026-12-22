import Layered.Nbe.LitModes

/-!
# A full inference reaches every literal of its term

`.full` inference types every subterm, so a term reaching a gated literal is inferred only in a world whose
numeral or string slot is filled.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel

namespace Layered.Nbe

/-- What a full inference of a term reaching a gated literal needs of the world: a resolved safe `Nat`, the
string schema, or the byte array schema. -/
def InferFullLit (W : World) (g : LitGate) : Form → Prop
  | .infer .full _ e _ => TermHasLit W.node g e →
      (g.nat = true ∧ ∃ n, W.ReservedSafe W.known.nat n) ∨
      (g.str = true ∧ ∃ e', W.StringTypeSchema e') ∨
      (g.byteArray = true ∧ W.ByteArrayTypeSchema)
  | _ => True

section
variable {W : World} {g : LitGate}

private theorem hasLit_leaf {e : Std.U32} {nd : expr_ast.Node} (h : W.node e = some nd)
    (hnd : ∀ a b, nd ≠ .App a b) (hl : ∀ a b, nd ≠ .Lam a b) (hp : ∀ a b, nd ≠ .Pi a b)
    (hlet : ∀ a b c, nd ≠ .Let a b c) (hpr : ∀ a b c, nd ≠ .Proj a b c)
    (hn : ∀ k, nd ≠ .Nat k) (hs : ∀ s, nd ≠ .Str s) (hb : ∀ bs, nd ≠ .ByteArray bs) :
    ¬ TermHasLit W.node g e := by
  intro ht
  cases ht with
  | nat _ h' => rw [h] at h'; exact hn _ (Option.some.inj h')
  | str _ h' => rw [h] at h'; exact hs _ (Option.some.inj h')
  | byteArray _ h' => rw [h] at h'; exact hb _ (Option.some.inj h')
  | projRecv h' _ => rw [h] at h'; exact hpr _ _ _ (Option.some.inj h')
  | appL h' _ | appR h' _ => rw [h] at h'; exact hnd _ _ (Option.some.inj h')
  | lamDom h' _ | lamBody h' _ => rw [h] at h'; exact hl _ _ (Option.some.inj h')
  | piDom h' _ | piBody h' _ => rw [h] at h'; exact hp _ _ (Option.some.inj h')
  | letTy h' _ | letVal h' _ | letBody h' _ => rw [h] at h'; exact hlet _ _ _ (Option.some.inj h')

private theorem hasLit_app {e f a : Std.U32} (h : W.node e = some (.App f a)) (ht : TermHasLit W.node g e) :
    TermHasLit W.node g f ∨ TermHasLit W.node g a := by
  cases ht with
  | appL h' ht' => rw [h] at h'; cases h'; exact .inl ht'
  | appR h' ht' => rw [h] at h'; cases h'; exact .inr ht'
  | _ => simp_all

private theorem hasLit_lam {e d b : Std.U32} (h : W.node e = some (.Lam d b)) (ht : TermHasLit W.node g e) :
    TermHasLit W.node g d ∨ TermHasLit W.node g b := by
  cases ht with
  | lamDom h' ht' => rw [h] at h'; cases h'; exact .inl ht'
  | lamBody h' ht' => rw [h] at h'; cases h'; exact .inr ht'
  | _ => simp_all

private theorem hasLit_pi {e d b : Std.U32} (h : W.node e = some (.Pi d b)) (ht : TermHasLit W.node g e) :
    TermHasLit W.node g d ∨ TermHasLit W.node g b := by
  cases ht with
  | piDom h' ht' => rw [h] at h'; cases h'; exact .inl ht'
  | piBody h' ht' => rw [h] at h'; cases h'; exact .inr ht'
  | _ => simp_all

private theorem hasLit_let {e t v b : Std.U32} (h : W.node e = some (.Let t v b)) (ht : TermHasLit W.node g e) :
    TermHasLit W.node g t ∨ TermHasLit W.node g v ∨ TermHasLit W.node g b := by
  cases ht with
  | letTy h' ht' => rw [h] at h'; cases h'; exact .inl ht'
  | letVal h' ht' => rw [h] at h'; cases h'; exact .inr (.inl ht')
  | letBody h' ht' => rw [h] at h'; cases h'; exact .inr (.inr ht')
  | _ => simp_all

private theorem hasLit_proj {e n i s : Std.U32} (h : W.node e = some (.Proj n i s)) (ht : TermHasLit W.node g e) :
    TermHasLit W.node g s := by
  cases ht with
  | projRecv h' ht' => rw [h] at h'; cases h'; exact ht'
  | _ => simp_all

theorem Derives.inferFullLit {Δ : Ctx} {f : Form} (h : Derives W Δ f) : InferFullLit W g f := by
  induction h
  all_goals try exact True.intro
  case inferBound h1 _ _ _ =>
    cases ‹Grade› with
    | full => intro ht; exact absurd ht (hasLit_leaf h1 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
    | io => trivial
  case inferFree h1 _ _ =>
    cases ‹Grade› with
    | full => intro ht; exact absurd ht (hasLit_leaf h1 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
    | io => trivial
  case inferSort h1 _ _ =>
    cases ‹Grade› with
    | full => intro ht; exact absurd ht (hasLit_leaf h1 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
    | io => trivial
  case inferConst h1 _ _ _ _ _ _ =>
    cases ‹Grade› with
    | full => intro ht; exact absurd ht (hasLit_leaf h1 (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ _ h => nomatch h)
      (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h))
    | io => trivial
  case inferNat h1 h2 _ =>
    cases ‹Grade› with
    | full =>
      intro ht
      refine .inl ⟨?_, _, h2⟩
      cases ht with
      | nat hg _ => exact hg
      | str _ h' | byteArray _ h' => rw [h1] at h'; cases h'
      | _ => simp_all
    | io => trivial
  case inferStr h1 hs _ =>
    cases ‹Grade› with
    | full =>
      intro ht
      refine .inr (.inl ⟨?_, ?_⟩)
      · cases ht with
        | str hg _ => exact hg
        | nat _ h' | byteArray _ h' => rw [h1] at h'; cases h'
        | _ => simp_all
      · cases hs with
        | stringFullSchema _ _ hsch => exact ⟨_, hsch⟩
    | io => trivial
  case inferByteArray h1 hb _ =>
    cases ‹Grade› with
    | full =>
      intro ht
      refine .inr (.inr ⟨?_, ?_⟩)
      · cases ht with
        | byteArray hg _ => exact hg
        | nat _ h' | str _ h' => rw [h1] at h'; cases h'
        | _ => simp_all
      · cases hb with
        | byteArrayTypeFull _ _ hsch => exact hsch
    | io => trivial
  case appFullUses h1 _ _ _ _ _ _ _ _ _ ih2 _ _ ih6 _ _ _ _ =>
    intro ht
    rcases hasLit_app h1 ht with hf | ha
    · exact ih2 hf
    · exact ih6 ha
  case appFullAvoids h1 _ _ _ _ _ _ _ _ _ ih2 _ _ ih6 _ _ _ =>
    intro ht
    rcases hasLit_app h1 ht with hf | ha
    · exact ih2 hf
    · exact ih6 ha
  case appFullLamClosed h1 h2 _ _ _ _ _ _ _ _ _ _ ih3 _ _ ih8 ih9 _ _ =>
    intro ht
    rcases hasLit_app h1 ht with hf | ha
    · rcases hasLit_lam h2 hf with hd | hb
      · exact ih3 hd
      · exact ih8 hb
    · exact ih9 ha
  case inferAgree _ _ _ ih =>
    cases ‹Grade› with
    | full => exact ih
    | io => trivial
  case lamFull h1 _ _ _ _ _ _ _ _ ih2 _ _ ih7 =>
    intro ht
    rcases hasLit_lam h1 ht with hd | hb
    · exact ih2 hd
    · exact ih7 hb
  case inferPi h1 _ _ _ _ _ _ _ ih2 _ _ ih7 _ =>
    cases ‹Grade› with
    | full =>
      intro ht
      rcases hasLit_pi h1 ht with hd | hb
      · exact ih2 hd
      · exact ih7 hb
    | io => trivial
  case letFull h1 _ _ _ _ _ _ _ _ ih2 _ ih4 _ _ _ _ ih9 =>
    intro ht
    rcases hasLit_let h1 ht with ht' | hv | hb
    · exact ih2 ht'
    · exact ih4 hv
    · exact ih9 hb
  case inferProj h1 _ _ _ ih2 _ _ =>
    cases ‹Grade› with
    | full => intro ht; exact ih2 (hasLit_proj h1 ht)
    | io => trivial

end

end Layered.Nbe
