module

public import LeapRefinement.Host.Accessors

/-! Transfers for the `env` sources. `Environment::unknown_constant` reads the names arena through
`Arena::try_get`, so its premise is `ArenaWF` and it goes on `Accessors.arena_try_get_transfer`. -/

@[expose] public section

noncomputable section

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.Host Leap.Host.Occurrence Leap.Host.PureRun
open Leap.Statement Leap.EndStatement Leap.Refinement.Terms
open Leap.Host.Accessors (arena_try_get_transfer arena_index_transfer)
open Leap.Host.Generated (PageRecordKind)

namespace Leap.Host.Transfer

/-- A returning pure run of `Environment::unknown_constant` on a cursor of legal replies gives the source equation. -/
theorem env.Environment.unknown_constant_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hw : ArenaWF self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant self n).entry q = ok (r, rest)) :
    env.Environment.unknown_constant self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.unknown_constant.eq_body] at h
  unfold env.Environment.unknown_constant
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  obtain ⟨o, mid, ht, h⟩ := body_bind_ok h
  have ht' : verified_arena.Arena.try_get alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord self.names i
      = ok o := arena_try_get_transfer .ArcStr hw.base hq ht
  rw [ht', bind_ok]
  cases o with
  | none => exact (body_lift_ok h).1
  | some nm => exact (body_lift_ok h).1

/-- A returning pure run of `Environment::name_key` on a cursor of legal replies gives the source equation: one
`Arena::index` of the name-key arena, at the end of the run. -/
theorem env.Environment.name_key_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : env.NameKey}
    (hw : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.name_key self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.name_key self n).entry q = ok (r, rest)) :
    env.Environment.name_key self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.name_key.eq_body] at h
  unfold env.Environment.name_key
  obtain ⟨i, hi, h⟩ := body_bind_lift_ok h
  rw [hi, bind_ok]
  exact arena_index_transfer .NameKey hw hq h

/-- A returning pure run of `env::format_num_display` on a cursor of legal replies gives the source equation: the
decimal's name pfx is one `Arena::index`, and both arms' tails are site-free. -/
theorem env.format_num_display_src {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {i : num_bigint.biguint.BigUint} {buf : String} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : alloc.sync.Arc Str × String}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.format_num_display names pre i buf).eval
      (Leap.Host.Twin.Body.Kernel.env.format_num_display names pre i buf).entry q = ok (r, rest)) :
    env.format_num_display names pre i buf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.format_num_display.eq_body] at h
  unfold env.format_num_display
  obtain ⟨buf1, hc, h⟩ := body_bind_lift_ok h
  rw [hc, bind_ok]
  by_cases hp : (pre != 0#u32) = true
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    obtain ⟨i1, hcast, h⟩ := body_bind_lift_ok h
    rw [hcast, bind_ok]
    obtain ⟨a, mid, hidx, h⟩ := body_bind_ok h
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names i1 = ok a :=
      arena_index_transfer .ArcStr hw hq hidx
    rw [hidx', bind_ok]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, ↓reduceIte, Bool.false_eq_true]
    exact (body_lift_ok h).1

/-- A returning pure run of `env::format_str_display` on a cursor of legal replies gives the source equation: the
non-zero pfx reads one `Arena::index`, and every other step is site-free. -/
theorem env.format_str_display_src {names : verified_arena.Arena (alloc.sync.Arc Str)} {pre : U32}
    {part : alloc.sync.Arc Str} {buf : String} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : alloc.sync.Arc Str × String}
    (hw : FlatBaseOK alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.format_str_display names pre part buf).eval
      (Leap.Host.Twin.Body.Kernel.env.format_str_display names pre part buf).entry q = ok (r, rest)) :
    env.format_str_display names pre part buf = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.format_str_display.eq_body] at h
  unfold env.format_str_display
  by_cases hp : pre = 0#u32
  · replace h := (body_dite_pos hp).symm.trans h
    simp only [hp, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hp).symm.trans h
    simp only [hp, ↓reduceIte]
    obtain ⟨i, h1, h⟩ := body_bind_lift_ok h
    rw [h1, bind_ok]
    obtain ⟨pfx, mid, hidx, h⟩ := body_bind_ok h
    have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord names i = ok pfx :=
      arena_index_transfer .ArcStr hw hq hidx
    rw [hidx', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Environment::get_opt` on a cursor of legal replies gives the source equation. The map
read is `storage.Map::get` at the `(U32, Arc Decl)` instantiation, whose premise is the map's flat form being a
well-formed flat base. -/
theorem env.Environment.get_opt_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option env.Decl}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.get_opt self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.get_opt self n).entry q = ok (r, rest)) :
    env.Environment.get_opt self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.get_opt.eq_body] at h
  unfold env.Environment.get_opt
  obtain ⟨o, h1, h⟩ := body_bind_lift_ok h
  rw [h1, bind_ok]
  obtain ⟨o1, h2, h⟩ := body_bind_lift_ok h
  rw [h2, bind_ok]
  cases o1 with
  | none =>
    dsimp only at h ⊢
    obtain ⟨m, h3, h⟩ := body_bind_lift_ok h
    rw [h3, bind_ok]
    cases Result.ok_injective h3
    obtain ⟨o2, mid, hget, h⟩ := body_bind_ok h
    have hget' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
        PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref self.decls) n = ok o2 :=
      Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hget
    rw [hget', bind_ok]
    exact (body_lift_ok h).1
  | some dense =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1


/-- A returning pure run of `get`'s error closure on a cursor of legal replies gives the source equation: the closure
destructures its captured pair and calls `Environment::unknown_constant`, so it is that transfer. -/
theorem
    env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once_src
    {c : env.Environment.get.closure} {u : Unit} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : error_ast.Error error.Diagnostic}
    (hw : ArenaWF c.1.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c u).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c u).entry q = ok (r, rest)) :
    env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once c u = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once.eq_body] at h
  unfold env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once
  exact env.Environment.unknown_constant_src hw hq h

/-- A returning pure run of `Environment::get` on a cursor of legal replies gives the source equation: `get_opt`, then
`ok_or_else`'s match, whose error arm runs the `get` closure (a second `unknown_constant` read of the names arena). -/
theorem env.Environment.get_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hnames : ArenaWF self.names)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.get self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.get self n).entry q = ok (r, rest)) :
    env.Environment.get self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.get.eq_body] at h
  unfold env.Environment.get
  obtain ⟨o, mid, hgo, h⟩ := body_bind_ok h
  have hgo' : env.Environment.get_opt self n = ok o :=
    env.Environment.get_opt_src hfm hq hgo
  obtain ⟨u, hu⟩ := body_prefix _ _ hgo
  have hq1 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu ▸ hq)
  rw [hgo', bind_ok]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or_else]
    dsimp only at h ⊢
    obtain ⟨a, mid2, hcl, h⟩ := body_bind_ok h
    have hcl' : env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once
        (self, n) () = ok a :=
      env.Environment.get.closure.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnostic.call_once_src
        hnames hq1 hcl
    rw [hcl', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    simp only [core.option.Option.ok_or_else]
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- A returning pure run of `Environment::recursor_family` on a cursor of legal replies gives the source equation.
One `Arena::index` of the name-key arena; on the `Str` arm the byte tests are site-free and the whole `s1` computation
(including `recursor_family_loop`) lifts as one step; the `inl` arm's `Map::get` is the decls map, and its whole
`Kind` match is site-free. -/
theorem env.Environment.recursor_family_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Option U32}
    (hw : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.recursor_family self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.recursor_family self n).entry q = ok (r, rest)) :
    env.Environment.recursor_family self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.recursor_family.eq_body] at h
  unfold env.Environment.recursor_family
  obtain ⟨i, hcast, h⟩ := body_bind_lift_ok h
  rw [hcast, bind_ok]
  obtain ⟨nk, mid0, hidx, h⟩ := body_bind_ok h
  have hidx' : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
      env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys i = ok nk :=
    arena_index_transfer .NameKey hw hq hidx
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hidx
  have hq0 : AllReplies (LegalReply pureClosures own) mid0 := allReplies_suffix (hu0 ▸ hq)
  rw [hidx', bind_ok]
  cases nk with
  | Root => dsimp only at h ⊢; exact (body_lift_ok h).1
  | Num a b => dsimp only at h ⊢; exact (body_lift_ok h).1
  | Str family part =>
    dsimp only at h ⊢
    obtain ⟨p1, c0, h⟩ := body_bind_lift_ok h
    rw [c0, bind_ok]
    obtain ⟨by1, c1, h⟩ := body_bind_lift_ok h
    rw [c1, bind_ok]
    by_cases d1 : by1.len < 3#usize
    · replace h := (body_dite_pos d1).symm.trans h
      simp only [d1, ↓reduceIte]
      exact (body_lift_ok h).1
    · replace h := (body_dite_neg d1).symm.trans h
      simp only [d1, ↓reduceIte]
      obtain ⟨b0, c2, h⟩ := body_bind_lift_ok h
      rw [c2, bind_ok]
      by_cases d2 : (b0 != 114#u8) = true
      · replace h := (body_dite_pos d2).symm.trans h
        simp only [d2, ↓reduceIte]
        exact (body_lift_ok h).1
      · replace h := (body_dite_neg d2).symm.trans h
        simp only [d2]
        obtain ⟨b1, c3, h⟩ := body_bind_lift_ok h
        rw [c3, bind_ok]
        by_cases d3 : (b1 != 101#u8) = true
        · replace h := (body_dite_pos d3).symm.trans h
          simp only [d3, ↓reduceIte]
          exact (body_lift_ok h).1
        · replace h := (body_dite_neg d3).symm.trans h
          simp only [d3]
          obtain ⟨b2, c4, h⟩ := body_bind_lift_ok h
          rw [c4, bind_ok]
          by_cases d4 : (b2 != 99#u8) = true
          · replace h := (body_dite_pos d4).symm.trans h
            simp only [d4, ↓reduceIte]
            exact (body_lift_ok h).1
          · replace h := (body_dite_neg d4).symm.trans h
            simp only [d4]
            obtain ⟨s1, c5, h⟩ := body_bind_lift_ok h
            rw [c5, bind_ok]
            cases s1 with
            | inl slot =>
              dsimp only at h ⊢
              obtain ⟨m, c6, h⟩ := body_bind_lift_ok h
              rw [c6, bind_ok]
              cases Result.ok_injective c6
              obtain ⟨o, mid, hget, h⟩ := body_bind_ok h
              have hget' : storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
                  PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref self.decls)
                  family = ok o :=
                Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq0 hget
              rw [hget', bind_ok]
              exact (body_lift_ok h).1
            | inr o =>
              dsimp only at h ⊢
              exact (body_lift_ok h).1

/-- A returning pure run of `Environment::taken` on a cursor of legal replies gives the source equation: the decls
map through `Map::contains_key`, then `recursor_family` on the `false` arm. -/
theorem env.Environment.taken_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hw : FlatBaseOK env.NameKey.Insts.Leap_kernelStoragePageRecord self.name_keys.base)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.taken self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.taken self n).entry q = ok (r, rest)) :
    env.Environment.taken self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.taken.eq_body] at h
  unfold env.Environment.taken
  obtain ⟨m, c0, h⟩ := body_bind_lift_ok h
  rw [c0, bind_ok]
  cases Result.ok_injective c0
  obtain ⟨b, mid, hck, h⟩ := body_bind_ok h
  have hck' : storage.Map.contains_key U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash core.cmp.EqU32
      U32.Insts.Leap_kernelStorageStableHash (core.borrow.Borrow.Blanket Std.U32)
      PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref self.decls) n = ok b :=
    Leap.Host.Accessors.mapContainsKey_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm hq hck
  obtain ⟨u0, hu0⟩ := body_prefix _ _ hck
  have hq0 : AllReplies (LegalReply pureClosures own) mid := allReplies_suffix (hu0 ▸ hq)
  rw [hck', bind_ok]
  by_cases hb : b = true
  · replace h := (body_dite_pos hb).symm.trans h
    simp only [hb, ↓reduceIte]
    exact (body_lift_ok h).1
  · replace h := (body_dite_neg hb).symm.trans h
    simp only [hb]
    obtain ⟨o, mid2, hrf, h⟩ := body_bind_ok h
    have hrf' : env.Environment.recursor_family self n = ok o :=
      env.Environment.recursor_family_src hw hfm hq0 hrf
    rw [hrf', bind_ok]
    exact (body_lift_ok h).1

/-- A returning pure run of `Environment::contains_decl` gives the source equation: two lifts, then on
an uncached name the `decls` base's `Map::contains_key`, on a cached one a slice lookup. -/
theorem env.Environment.contains_decl_src {self : env.Environment} {n : U32} {own : Option InputId}
    {q rest : Cursor pureSignature} {r : Bool}
    (hfm : ∀ fm, (alloc.sync.Arc.deref self.decls).flat = some fm →
      FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries)
    (hq : AllReplies (LegalReply pureClosures own) q)
    (h : (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl self n).eval
      (Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl self n).entry q = ok (r, rest)) :
    env.Environment.contains_decl self n = ok r := by
  rw [Leap.Host.Twin.Body.Kernel.env.Environment.contains_decl.eq_body] at h
  unfold env.Environment.contains_decl
  obtain ⟨cc, hcc, h⟩ := body_bind_lift_ok h
  rw [hcc, bind_ok]
  obtain ⟨o, ho, h⟩ := body_bind_lift_ok h
  rw [ho, bind_ok]
  cases o with
  | none =>
    dsimp only at h ⊢
    obtain ⟨d, hd, h⟩ := body_bind_lift_ok h
    have hfm' : ∀ fm, (alloc.sync.Arc.deref d).flat = some fm →
        FlatBaseOK PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord (alloc.sync.Arc.deref fm).entries := by
      rw [← Result.ok_injective hd]; exact hfm
    rw [hd, bind_ok]
    obtain ⟨o1, mid, hck, h⟩ := body_bind_ok h
    have hck' := Leap.Host.Accessors.mapGet_U32_Arc_Decl_EqU32_Blanket_PairU32ArcDecl hfm' hq hck
    unfold storage.Map.contains_key
    simp only [alloc.sync.Arc.deref] at hck' ⊢
    rw [hck', bind_ok]
    exact (body_lift_ok h).1
  | some val =>
    dsimp only at h ⊢
    exact (body_lift_ok h).1

/-- Taking the name arena exposes the input environment's name base. -/
theorem env.Environment.impl.names_base {ev : env.Environment}
    {names : verified_arena.Arena (alloc.sync.Arc Str)}
    (h : env.Environment.impl.names ev = ok names) : names.base = ev.names.base := by
  change ok ev.names = ok names at h
  cases Result.ok_injective h
  rfl

/-- Reading the display-name map exposes the input environment's map. -/
theorem env.Environment.impl.name_map_eq {ev : env.Environment}
    {names : storage.Map (alloc.sync.Arc Str) U32}
    (h : env.Environment.impl.name_map ev = ok names) : names = ev.name_map := by
  change ok ev.name_map = ok names at h
  exact (Result.ok_injective h).symm

end Leap.Host.Transfer

end
