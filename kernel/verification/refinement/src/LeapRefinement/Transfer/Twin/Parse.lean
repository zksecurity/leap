module

public import LeapRefinement.Host.Accessors
public import LeapRefinement.Transfer.Twin.ScopeBackend
public import LeapRefinement.Transfer.Twin.Env
public import LeapRefinement.Transfer.Twin.EnvIntern

/-! Transfers for the `parse` sources. Each is a `keep(a)` row: the twin body's returning run on a cache
of legal replies becomes the source equation. `parse.Input.get_level` reads the level arena through one
`Arena::index`, at the end of its run, so its premise is `ArenaWF self.t.u.levels` and it goes on
`Accessors.arena_index_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `parse::Input::get_level` on a cursor of legal replies gives the source
equation: one `Arena::index` of the level arena, at the end of the run. -/
theorem parse.Input.get_level_src {self : parse.Input} {level : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : level_ast.Univ}
    (hw : ArenaWF self.t.u.levels)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.get_level self level).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.get_level self level).entry q = ok (r, rest)) :
    parse.Input.get_level self level = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.get_level at h
  unfold parse.Input.get_level
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .Univ hw.base hq h

/-- A returning pure run of `parse::Input::name_key` on a cursor of legal replies gives the source
equation: the twin body is the `Environment::name_key` call itself. -/
theorem parse.Input.name_key_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : env.NameKey}
    (hw : ArenaWF self.env.name_keys)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.name_key self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.name_key self n).entry q = ok (r, rest)) :
    parse.Input.name_key self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.name_key at h
  unfold parse.Input.name_key
  exact Leap.Host.Transfer.env.Environment.name_key_src hw.base hq h

/-- A returning pure run of `parse::Input::name_text` on a cursor of legal replies gives the source
equation: the names accessor, the cast, one `Arena::index` of the names arena, then `Arc::deref`. -/
theorem parse.Input.name_text_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Str}
    (hw : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.name_text self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.name_text self n).entry q = ok (r, rest)) :
    parse.Input.name_text self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.name_text at h
  unfold parse.Input.name_text
  unfold env.Environment.impl.names
  obtain ⟨w, ha, h⟩ := body_bind_lift_ok h
  unfold env.Environment.impl.names at ha
  cases Result.ok_injective ha
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  obtain ⟨a1, mid, hix, h⟩ := body_bind_ok h
  have hix' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names i = ok a1 :=
    arena_index_transfer .ArcStr hw.base hq hix
  simp only [hi, hix', bind_ok]
  exact (body_lift_ok h).1

/-- A returning pure run of `parse::Input::get_decl` on a cursor of legal replies gives the source
equation. The twin body *is* the `Environment::get` call (`derive_host_bodies` flattens a one-call
source to its callee's twin), so this is an application of that transfer with the two premises threaded:
the map handle for the decls store and the names arena that the error arm's `unknown_constant` reads. -/
theorem parse.Input.get_decl_src {self : parse.Input} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.env.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.env.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.get_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.get_decl self n).entry q = ok (r, rest)) :
    parse.Input.get_decl self n = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.get_decl at h
  unfold parse.Input.get_decl
  exact Leap.Host.Transfer.env.Environment.get_src hfm hnames hq h

/-- A returning pure run of `parse::Input::get_node` gives the source equation: the twin body is the
`Terms::deref` lift followed by `Storage::unpack`. Since `deref` is a lift, `unpack`'s five `ArenaWF`
premises are stated on the *deref'd* storage, i.e. they are hypothesis-skolemised through the lift. -/
theorem parse.Input.get_node_src {self : parse.Input} {expr : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : expr_ast.Node}
    (hw : ∀ s, term.Terms.Insts.CoreOpsDerefDerefStorage.deref self.t = ok s →
      ArenaWF s.packed ∧ ArenaWF s.extra ∧ ArenaWF s.level_args ∧ ArenaWF s.nats ∧ ArenaWF s.strs ∧ ArenaWF s.byte_arrays)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.get_node self expr).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.get_node self expr).entry q = ok (r, rest)) :
    parse.Input.get_node self expr = ok r := by
  unfold Leap.Host.Twin.Body.Kernel.parse.Input.get_node at h
  unfold parse.Input.get_node
  obtain ⟨s, ha, h⟩ := body_bind_lift_ok h
  obtain ⟨hwp, hwe, hl, hn, hs, hb⟩ := hw s ha
  rw [ha, bind_ok]
  exact Leap.Host.Transfer.scope_backend.Storage.unpack_src hwp hwe hl hn hs hb hq h

/-- Transfer a string name and its updated input environment. -/
theorem parse.Input.str_name_src {self : parse.Input} {pre : U32}
    {part : Str} {own : Option InputId} {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.str_name self pre part).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.str_name self pre part).entry q = ok (r, rest)) :
    parse.Input.str_name self pre part = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.str_name.eq_body] at h
  unfold Kernel.parse.Input.str_name
  obtain ⟨out, _, internRun, h⟩ := body_bind_ok h
  have internEq := env.Environment.str_name_src hnames hkeys hintern hmap hq internRun
  rw [internEq, bind_ok]
  exact (body_lift_ok h).1

/-- Transfer a numeric name and its updated input environment. -/
theorem parse.Input.num_name_src {self : parse.Input} {pre : U32}
    {part : num_bigint.biguint.BigUint} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : U32 × parse.Input}
    (hnames : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.env.names.base)
    (hkeys : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.env.name_keys.base)
    (hintern : ∀ fm, self.env.name_intern.flat = some fm →
      FlatBaseOK PairNameKeyU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hmap : ∀ fm, (alloc.sync.Arc.deref self.env.name_map).flat = some fm →
      FlatBaseOK PairArcStrU32.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.parse.Input.num_name self pre part).eval
      (Leap.Host.Twin.Body.Kernel.parse.Input.num_name self pre part).entry q = ok (r, rest)) :
    parse.Input.num_name self pre part = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.parse.Input.num_name.eq_body] at h
  unfold Kernel.parse.Input.num_name
  obtain ⟨out, _, internRun, h⟩ := body_bind_ok h
  have internEq := env.Environment.num_name_src hnames hkeys hintern hmap hq internRun
  rw [internEq, bind_ok]
  exact (body_lift_ok h).1

end Leap.Host.Transfer
