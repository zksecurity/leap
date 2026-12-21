module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionDeclareComp
public import LeapRefinement.Reader.CliqueBounds
public import LeapRefinement.Reader.SessionDecl

/-!
# Declaration Backends (`parse.Input.install`, `declaration.Input.mutual_definition_block`)

Lifts whole-`views` frame preservation across `Kernel.parse.Input.install` and
`Kernel.declaration.Input.mutual_definition_block` into `SessionDeclareInv`, covering both inner
`Ok` and inner `Err` returns, and instantiates the `install` and `mutual_definition_block` backend
obligations of `parse_input_declare_inner_inv_of_backends` and
`parse_input_declare_inv_of_backends`.

Scope conditions:
- `parse_input_declare_inner_inv_of_quot_ind` and `parse_input_declare_inv_of_quot_ind` remain
  conditional on the explicit `quotient.declare` (`hquot`) and `inductive.add_typed` (`hind`)
  backend obligations, which are not discharged in this module.
- `parse_input_declare_inv_of_quot_ind` requires entry arena backing
  `SessionArenaBackingWF self.env.names`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std

/-- Lift exact preservation of the eight session frame fields (`clique`, `env.names`,
`env.name_keys`, `env.name_intern`, `env.compact_name_intern`, `names`, `views`, and
`env.written = none`) directly into all nine conjuncts of `SessionDeclareInv`. -/
theorem sessionDeclareInv_of_frame_eq
    {self self' : Kernel.parse.Input} {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hcl : self'.clique = self.clique)
    (hna : self'.env.names = self.env.names)
    (hnk : self'.env.name_keys = self.env.name_keys)
    (hni : self'.env.name_intern = self.env.name_intern)
    (hcni : self'.env.compact_name_intern = self.env.compact_name_intern)
    (hns : self'.names = self.names)
    (hviews : self'.views = self.views)
    (hwr : self.env.written = none → self'.env.written = none) :
    SessionDeclareInv self self' bounds niBounds := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcore
  have hlen : sessionArenaLen self'.env.names = sessionArenaLen self.env.names := by
    unfold sessionArenaLen; rw [hna]
  have hlenk : sessionArenaLen self'.env.name_keys = sessionArenaLen self.env.name_keys := by
    unfold sessionArenaLen; rw [hnk]
  have hcore' : SessionCoreWF self' := by
    refine ⟨hna ▸ h1, hnk ▸ h2, by rw [hlenk, hlen, h3], hlen.symm ▸ h4, ?_, ?_, ?_, ?_, ?_⟩
    · unfold SessionCliqueBoundsInv at h5 ⊢
      rw [hcl]
      cases hsc : self.clique with
      | none => trivial
      | some c =>
        rw [hsc] at h5
        exact ⟨h5.1, fun n hn => hlen.symm ▸ h5.2 n hn⟩
    · rw [hlen, hns]; exact h6
    · rw [hlen, hviews]; exact h7
    · rw [hlen, hni]; exact h8
    · rw [hlen, hcni]; exact h9
  have hinv' : SessionViewsCopiesInv self' bounds := by
    unfold SessionViewsCopiesInv at hinv ⊢
    rw [hlen, hviews]
    exact hinv
  exact ⟨hcore', congrArg Kernel.verified_arena.Arena.base hna,
    congrArg Kernel.verified_arena.Arena.base hnk, hinv', hni.symm ▸ hf,
    fun hnone => hcni.trans hnone, hcl, hwr, Nat.le_of_eq hlen.symm⟩

/-- `SessionDeclareInv` preservation across `Kernel.parse.Input.install` on every normal return
(both inner `Ok` and inner `Err`), discharging the `install` backend obligation of
`parse_input_declare_inner_inv_of_backends` and `parse_input_declare_inv_of_backends`. -/
theorem parse_input_install_declare_inv
    {self self' : Kernel.parse.Input} {d : Kernel.env.Decl}
    {value : Option Std.U32} {isThm fingerprinted : Bool}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.parse.Input.install self d value isThm fingerprinted = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩ := parse_input_install_frame_eq h
  exact sessionDeclareInv_of_frame_eq hcore hinv hf hcl hna hnk hni hcni hns hviews hwr

/-- `SessionDeclareInv` preservation across `Kernel.declaration.Input.mutual_definition_block` on
every normal return (both inner `Ok` and inner `Err`), discharging the `mutual_definition_block`
backend obligation of `parse_input_declare_inner_inv_of_backends` and
`parse_input_declare_inv_of_backends`. -/
theorem mutual_definition_block_declare_inv
    {self self' : Kernel.parse.Input}
    {defs : alloc.vec.Vec Kernel.declaration.MutualDefinition}
    {safety : Kernel.declaration.Safety}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.declaration.Input.mutual_definition_block self defs safety = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds := by
  obtain ⟨hcl, hna, hnk, hni, hcni, hns, hviews, hwr⟩ := mutual_definition_block_frame_eq h
  exact sessionDeclareInv_of_frame_eq hcore hinv hf hcl hna hnk hni hcni hns hviews hwr

/-- `declaration.Input.declare_inner` composition with the `parse.Input.install` and
`declaration.Input.mutual_definition_block` backends discharged, leaving only the explicit
`quotient.declare` and `inductive.add_typed` backend obligations. -/
theorem parse_input_declare_inner_inv_of_quot_ind
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hquot : ∀ {d kind r1 self1},
      Kernel.quotient.declare self d kind = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inner_inv_of_backends hcore hinv hf
    (fun hinst => parse_input_install_declare_inv hcore hinv hf hinst)
    (fun hmut => mutual_definition_block_declare_inv hcore hinv hf hmut)
    hquot hind h

/-- End-to-end `declaration.Input.declare` composition with the `parse.Input.install` and
`declaration.Input.mutual_definition_block` backends discharged, leaving only the explicit
`quotient.declare` and `inductive.add_typed` backend obligations. -/
theorem parse_input_declare_inv_of_quot_ind
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hbN : SessionArenaBackingWF self.env.names)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (hquot : ∀ {d kind r1 self1},
      Kernel.quotient.declare self d kind = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (hind : ∀ {block r1 self1},
      Kernel.inductive.add_typed self block = .ok (r1, self1) →
      SessionDeclareInv self self1 bounds niBounds)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inv_of_backends w64 hcore hbN hinv hf
    (fun hinst => parse_input_install_declare_inv hcore hinv hf hinst)
    (fun hmut => mutual_definition_block_declare_inv hcore hinv hf hmut)
    hquot hind h

end LeapRefinement.Reader
