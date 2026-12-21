module

public import Kernel
public import LeapRefinement.Fixpoint
public import LeapRefinement.Reader.SessionCore
public import LeapRefinement.Reader.SessionCopies
public import LeapRefinement.Reader.SessionNameIntern
public import LeapRefinement.Reader.SessionViewBounds
public import LeapRefinement.Reader.SessionDeclareComp
public import LeapRefinement.Reader.SessionDeclareBackends
public import LeapRefinement.Reader.SessionDeclareQuotient
public import LeapRefinement.Reader.SessionInductive

/-!
# Inductive Declaration Backend and End-to-End `declaration.Input.declare` Preservation

Lifts `inductive_add_typed_pres` into `SessionDeclareInv` on every normal return (both inner `Ok`
and every inner `Err`), and directly instantiates `parse_input_declare_inner_inv_of_backends` and
`parse_input_declare_inv_of_backends` with all four discharged declaration backends
(`parse.Input.install`, `declaration.Input.mutual_definition_block`, `quotient.declare`, and
`inductive.add_typed`).

Scope conditions:
- `parse_input_declare_inv` retains `w64 : System.Platform.numBits = 64` and entry arena backing
  `SessionArenaBackingWF self.env.names`.
-/

@[expose] public section

namespace LeapRefinement.Reader

open Kernel
open Aeneas Aeneas.Std

/-- `SessionDeclareInv` preservation across `Kernel.inductive.add_typed` on every normal return
(both inner `Ok` and every inner `Err`), discharging the `inductive.add_typed` backend obligation
of `parse_input_declare_inner_inv_of_backends` and `parse_input_declare_inv_of_backends`. -/
theorem inductive_add_typed_declare_inv
    (w64 : System.Platform.numBits = 64)
    {input input' : Kernel.parse.Input} {block : Kernel.declaration.InductiveBlock}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF input)
    (hinv : SessionViewsCopiesInv input bounds)
    (hf : SessionNameInternFrames input.env.name_intern niBounds)
    (h : Kernel.inductive.add_typed input block = .ok (r, input')) :
    SessionDeclareInv input input' bounds niBounds := by
  obtain ⟨hcore_step, hviews, hbaseN, hbaseK, hni_step⟩ := inductive_add_typed_pres w64 h
  obtain ⟨hcore', hcl', hwr', hle⟩ := hcore_step hcore
  obtain ⟨hf', hnone'⟩ := hni_step niBounds hf
  have hinv' : SessionViewsCopiesInv input' bounds :=
    session_views_copies_inv_mono
      (congrArg Kernel.parse.views.ModuleViews.copies hviews)
      (congrArg Kernel.parse.views.ModuleViews.copy_of hviews)
      (congrArg Kernel.parse.views.ModuleViews.minted hviews)
      hle hinv
  exact ⟨hcore', hbaseN, hbaseK, hinv', hf', hnone', hcl', hwr', hle⟩

/-- End-to-end `declaration.Input.declare_inner` invariant preservation across all seven
`Declaration` variants (both inner `Ok` and every inner `Err`), directly instantiating
`parse_input_declare_inner_inv_of_backends` with all four discharged backends
(`parse.Input.install`, `declaration.Input.mutual_definition_block`, `quotient.declare`, and
`inductive.add_typed`). -/
theorem parse_input_declare_inner_inv
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.declaration.Input.declare_inner self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inner_inv_of_backends hcore hinv hf
    (fun hi => parse_input_install_declare_inv hcore hinv hf hi)
    (fun hm => mutual_definition_block_declare_inv hcore hinv hf hm)
    (fun hq => quotient_declare_declare_inv w64 hcore hinv hf hq)
    (fun ha => inductive_add_typed_declare_inv w64 hcore hinv hf ha)
    h

/-- End-to-end `declaration.Input.declare` invariant preservation across all seven `Declaration`
variants (both inner `Ok` and every inner `Err`), directly instantiating
`parse_input_declare_inv_of_backends` with all four discharged backends while retaining `w64` and
entry arena backing `SessionArenaBackingWF self.env.names`. -/
theorem parse_input_declare_inv
    (w64 : System.Platform.numBits = 64)
    {self self' : Kernel.parse.Input} {decl : Kernel.declaration.Declaration}
    {r : core.result.Result Unit (Kernel.error_ast.Error Kernel.error.Diagnostic)}
    {bounds niBounds : List Nat}
    (hcore : SessionCoreWF self)
    (hbN : SessionArenaBackingWF self.env.names)
    (hinv : SessionViewsCopiesInv self bounds)
    (hf : SessionNameInternFrames self.env.name_intern niBounds)
    (h : Kernel.declaration.Input.declare self decl = .ok (r, self')) :
    SessionDeclareInv self self' bounds niBounds :=
  parse_input_declare_inv_of_backends w64 hcore hbN hinv hf
    (fun hi => parse_input_install_declare_inv hcore hinv hf hi)
    (fun hm => mutual_definition_block_declare_inv hcore hinv hf hm)
    (fun hq => quotient_declare_declare_inv w64 hcore hinv hf hq)
    (fun ha => inductive_add_typed_declare_inv w64 hcore hinv hf ha)
    h

end LeapRefinement.Reader
