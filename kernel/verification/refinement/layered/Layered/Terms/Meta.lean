import Layered.Terms.Poly

/-!
# Term Metadata (`scope_backend.rs`: `Storage::meta_of`)

Every term cell carries metadata computed by `Storage::meta_of` when the cell is created.
`ArenasOK L` states that every cell decodes, that its metadata is exact (`MetaExact`) for the term it
decodes to, and that a cell not marked polymorphic mentions only levels closed in the level arena
`L`; `Terms::node` keeps it.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms

namespace Layered.Terms

/-- The node and metadata arenas over the level arena `L`: in memory and in step, every node cell
decodes, its metadata is exact for its decoding, and a cell not marked polymorphic mentions only
closed levels. -/
structure ArenasOK (L : verified_arena.Arena level_ast.Univ) (nodes : verified_arena.Arena expr_ast.Node)
    (metas : verified_arena.Arena scope_backend.Meta) : Prop where
  levelsWF : InMemoryArenaWF L
  nodesWF : InMemoryArenaWF nodes
  metasWF : InMemoryArenaWF metas
  len : arenaLen metas = arenaLen nodes
  decodes : ∀ e : U32, e.val < arenaLen nodes → ∃ raw, RawTermDenotes (arenaCell nodes) e raw
  exact : ∀ (e : U32) (m : scope_backend.Meta) (raw : RawTerm), arenaCell metas e.val = some m →
    RawTermDenotes (arenaCell nodes) e raw → MetaExact m raw
  poly : ∀ (e : U32) (m : scope_backend.Meta) (raw : RawTerm), arenaCell metas e.val = some m →
    RawTermDenotes (arenaCell nodes) e raw → m.polymorphic = false →
    raw.LevelsOK (LevelClosedA (arenaCell L))
  levelsIn : ∀ (e : Nat) (n : expr_ast.Node), arenaCell nodes e = some n →
    NodeLevelsOK (fun l => l.val < arenaLen L) n

theorem ArenasOK.free {L : verified_arena.Arena level_ast.Univ}
    {nodes : verified_arena.Arena expr_ast.Node}
    {metas : verified_arena.Arena scope_backend.Meta} (h : ArenasOK L nodes metas) :
    ∀ (e : U32) (m : scope_backend.Meta) (raw : RawTerm), arenaCell metas e.val = some m →
      RawTermDenotes (arenaCell nodes) e raw → m.free.val = raw.freeBound :=
  fun e m raw hm hr => (h.exact e m raw hm hr).free

/-- `ArenasOK` for a term storage over the level arena `L`. -/
def TermStoreOK (L : verified_arena.Arena level_ast.Univ) (s : scope_backend.Storage) : Prop :=
  ArenasOK L s.nodes s.«meta»

theorem TermStoreOK.wf {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    (h : TermStoreOK L s) : StorageWF s :=
  ⟨h.nodesWF, h.metasWF, h.len⟩

/-! ### Default and leaf metadata -/

theorem meta_default_spec {m : scope_backend.Meta}
    (h : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m) :
    m.support_or_bound.val = 0 ∧ m.short_bound = 0#u16 ∧ m.key_support = .Closed ∧ m.free.val = 0 := by
  unfold scope_backend.Meta.Insts.CoreDefaultDefault.default at h
  obtain ⟨_, hks, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold scope_backend.KeySupport.Insts.CoreDefaultDefault.default at hks
  cases Result.ok_injective hks
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Default metadata with free bound `fv` is exact for a closed term without loose indices. -/
theorem exact_of_default {m : scope_backend.Meta} {raw : RawTerm}
    (hd : scope_backend.Meta.Insts.CoreDefaultDefault.default = ok m)
    (hl : raw.looseBound = 0) (ho : ∀ i, ¬ raw.Occurs i) (fv : U32) (hf : fv.val = raw.freeBound) :
    MetaExact { m with free := fv } raw := by
  obtain ⟨hsob, hsb, hks, _⟩ := meta_default_spec hd
  have hne : (0#u16 : U16) ≠ core.num.U16.MAX := fun he => by
    have := congrArg UScalar.val he
    rw [u16max_val] at this
    cases this
  refine ⟨hf, fun _ => ?_, fun he => absurd (hsb ▸ he) hne, fun _ => fun _ i => ?_, ?_, ?_⟩
  · change m.short_bound.val = _; rw [hsb, hl]; rfl
  · change (i < 64 ∧ m.support_or_bound.val.testBit i = true) ↔ _
    rw [hsob, Nat.zero_testBit]
    exact ⟨fun h => (by cases h.2), fun h => absurd h (ho i)⟩
  · change m.key_support = .Closed ↔ m.short_bound = 0#u16
    exact ⟨fun _ => hsb, fun _ => hks⟩
  · change m.key_support = .Masked → _
    rw [hks]; intro h; cases h

theorem MetaExact.withPoly {m : scope_backend.Meta} {raw : RawTerm} (h : MetaExact m raw) (p : Bool) :
    MetaExact { m with polymorphic := p } raw :=
  ⟨h.free, h.sbound, h.lbound, h.mask, h.closed, h.masked⟩

private theorem max_free_val {a b c : U32} (h : verified_metadata.max_free a b = ok c) :
    c.val = max a.val b.val := by
  unfold verified_metadata.max_free at h
  split at h
  · rename_i hab
    cases Result.ok_injective h
    have : b.val ≤ a.val := hab
    exact (Nat.max_eq_left this).symm
  · rename_i hab
    cases Result.ok_injective h
    have : ¬ b.val ≤ a.val := hab
    exact (Nat.max_eq_right (by omega)).symm

private theorem meta_child {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {a : U32} {m : scope_backend.Meta} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call s a =
      ok m) : arenaCell s.«meta» a.val = some m := by
  unfold scope_backend.Storage.meta_of.closure.Insts.CoreOpsFunctionFnTupleShared1U32Meta.call at h
  simp only [lift, bind_ok] at h
  have := arena_index_cell hok.metasWF h
  rwa [cast_usize_val] at this

/-- `Storage::meta_of` (`scope_backend.rs:368-402`): a new cell's metadata is exact for the term
the node decodes to over the existing cells. -/
theorem meta_of_exact {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool}
    {m : scope_backend.Meta} {raw : RawTerm} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (arenaCell s.nodes) node raw) : MetaExact m raw := by
  unfold scope_backend.Storage.meta_of at h
  cases node <;> simp only [RawOfNode] at hr
  case Bound i =>
    subst hr
    obtain ⟨lo, hlo, h⟩ := bind_eq_ok h
    have hlv : lo.val = (RawTerm.bound i.val).looseBound := variable_bound_val hlo
    split at h
    · rename_i hi
      have hi' : i.val < 64 := hi
      obtain ⟨mk, hmk, h⟩ := bind_eq_ok h
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine meta_new_exact hm' hlv (fun _ k => ?_) rfl
      rw [u64_shl_one hi' hmk, Nat.testBit_two_pow]
      simp only [RawTerm.Occurs, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      exact meta_new_exact hm' hlv (MaskP.all _) rfl
  case Free i =>
    subst hr
    simp only [lift, bind_ok] at h
    split at h
    · rename_i val hval
      obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      refine exact_of_default hm' ?_ ?_ val ?_
      · rfl
      · intro _ h; exact h
      have := U32.checked_add_bv_spec i 1#u32
      rw [hval] at this
      obtain ⟨_, hv, _⟩ := this
      exact hv
    · cases Result.ok_injective h
  case App a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact _ _ _ (meta_child hok ha1) ha)
      (hok.exact _ _ _ (meta_child hok hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Lam a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact _ _ _ (meta_child hok ha1) ha)
      (hok.exact _ _ _ (meta_child hok hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Pi a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine meta_combine_exact hm' (hok.exact _ _ _ (meta_child hok ha1) ha)
      (hok.exact _ _ _ (meta_child hok hb1) hb) (by simp [RawTerm.looseBound])
      (fun _ => by simp [RawTerm.Occurs]) ?_
    rw [max_free_val hi, hok.free _ _ _ (meta_child hok ha1) ha,
      hok.free _ _ _ (meta_child hok hb1) hb]
    rfl
  case Let a v b =>
    obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    have ea := hok.exact _ _ _ (meta_child hok ha1) ha
    have ev := hok.exact _ _ _ (meta_child hok hv1) hv
    have eb := hok.exact _ _ _ (meta_child hok hb1) hb
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
    obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
    obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
    obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
    obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
    obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
    obtain ⟨i11, hi11, h⟩ := bind_eq_ok h
    have hl : i3.val = (RawTerm.letE ra rv rb).looseBound := by
      rw [let_bound_val hi3, ea.loose_ok hi, ev.loose_ok hi1, eb.loose_ok hi2]
      rfl
    have hmk : MaskP i9 (RawTerm.letE ra rv rb).Occurs :=
      (union_maskP hi9 (union_maskP hi6 (ea.mask_ok hi4) (ev.mask_ok hi5))
        (under_maskP hi8 (eb.mask_ok hi7))).congr (fun _ => by simp [RawTerm.Occurs, or_assoc])
    have hfree : i11.val = (RawTerm.letE ra rv rb).freeBound := by
      rw [max_free_val hi11, max_free_val hi10, ea.free, ev.free, eb.free]
      rfl
    split at h
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
    · split at h
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; exact meta_new_exact hm' hl hmk hfree
  case Proj n i a =>
    obtain ⟨ra, rfl, ha⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (hok.exact _ _ _ (meta_child hok ha1) ha).congr rfl rfl (fun _ => Iff.rfl)
  case Nat k =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine exact_of_default hm' ?_ ?_ _ ?_
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case Str t =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine exact_of_default hm' ?_ ?_ _ ?_
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case «Sort» l =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine (exact_of_default hm' ?_ ?_ _ ?_).withPoly leaf
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2
  case Const n us =>
    subst hr
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    refine (exact_of_default hm' ?_ ?_ _ ?_).withPoly leaf
    · rfl
    · intro _ h; exact h
    · exact (meta_default_spec hm').2.2.2

theorem meta_new_poly {l mk : U64} {f : U32} {p : Bool} {m : scope_backend.Meta}
    (h : scope_backend.Meta.new l mk f p = ok m) : m.polymorphic = p := by
  unfold scope_backend.Meta.new at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h; rfl

theorem meta_combine_poly {a b : scope_backend.Meta} {binder : Bool} {f : U32}
    {m : scope_backend.Meta} (h : scope_backend.Meta.combine a b binder f = ok m) :
    m.polymorphic = (a.polymorphic || b.polymorphic) := by
  unfold scope_backend.Meta.combine at h
  obtain ⟨sm, hs, h⟩ := bind_eq_ok h
  cases sm with
  | inl _ =>
    cases binder <;>
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact meta_new_poly h
  | inr m' =>
    cases Result.ok_injective h
    split at hs
    · split at hs
      · split at hs
        · iterate 6 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
        · iterate 5 obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs; rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs

/-- `Storage::meta_of`: a new cell not marked polymorphic mentions only closed levels, given that
the caller marks a leaf mentioning an open level as polymorphic. -/
theorem meta_of_poly {L : verified_arena.Arena level_ast.Univ} {s : scope_backend.Storage}
    {node : expr_ast.Node} {leaf : Bool} {m : scope_backend.Meta} {raw : RawTerm}
    (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (h : scope_backend.Storage.meta_of s node leaf = ok (some m))
    (hr : RawOfNode (arenaCell s.nodes) node raw) :
    m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L)) := by
  intro hp
  unfold scope_backend.Storage.meta_of at h
  cases node <;> simp only [RawOfNode] at hr
  case Bound i => subst hr; trivial
  case Free i => subst hr; trivial
  case Nat k => subst hr; trivial
  case Str t => subst hr; trivial
  case «Sort» l =>
    subst hr
    obtain ⟨m', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hleaf hp
  case Const n us =>
    subst hr
    obtain ⟨m', _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hleaf hp
  case App a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly _ _ _ (meta_child hok ha1) ha hp.1, hok.poly _ _ _ (meta_child hok hb1) hb hp.2⟩
  case Lam a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly _ _ _ (meta_child hok ha1) ha hp.1, hok.poly _ _ _ (meta_child hok hb1) hb hp.2⟩
  case Pi a b =>
    obtain ⟨ra, rb, rfl, ha, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨m', hm', h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [meta_combine_poly hm', Bool.or_eq_false_iff] at hp
    exact ⟨hok.poly _ _ _ (meta_child hok ha1) ha hp.1, hok.poly _ _ _ (meta_child hok hb1) hb hp.2⟩
  case Let a v b =>
    obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
    iterate 12 obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨m', hm', h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rw [meta_new_poly hm'] at hp; cases hp
    · rename_i ha0
      split at h
      · obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h; rw [meta_new_poly hm'] at hp; cases hp
      · rename_i hv0
        obtain ⟨m', hm', h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        rw [meta_new_poly hm'] at hp
        exact ⟨hok.poly _ _ _ (meta_child hok ha1) ha (by simpa using ha0),
          hok.poly _ _ _ (meta_child hok hv1) hv (by simpa using hv0),
          hok.poly _ _ _ (meta_child hok hb1) hb hp⟩
  case Proj n i a =>
    obtain ⟨ra, rfl, ha⟩ := hr
    obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact hok.poly _ _ ra (meta_child hok ha1) ha hp

/-! ### `ArenasOK` is kept by `Terms::node` -/

theorem rawOfNode_exists {nodes : Nat → Option expr_ast.Node} {node : expr_ast.Node} {len : Nat}
    (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes nodes e raw) :
    ∃ raw, RawOfNode nodes node raw := by
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode]
  all_goals first
    | exact ⟨_, rfl⟩
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2
       exact ⟨_, ra, rb, rfl, ha, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb.1
       obtain ⟨rv, hv⟩ := hdec _ hcb.2.1
       obtain ⟨rb, hb⟩ := hdec _ hcb.2.2
       exact ⟨_, ra, rv, rb, rfl, ha, hv, hb⟩)
    | (obtain ⟨ra, ha⟩ := hdec _ hcb
       exact ⟨_, ra, rfl, ha⟩)

theorem rawOfNode_back {a b : verified_arena.Arena expr_ast.Node} {node : expr_ast.Node}
    {len : Nat} {raw : RawTerm} (hx : ArenaExtends a b) (hcb : NodeChildrenBefore node len)
    (hdec : ∀ e : U32, e.val < len → ∃ raw, RawTermDenotes (arenaCell a) e raw)
    (h : RawOfNode (arenaCell b) node raw) : RawOfNode (arenaCell a) node raw := by
  have back : ∀ (e : U32) (r : RawTerm), e.val < len → RawTermDenotes (arenaCell b) e r →
      RawTermDenotes (arenaCell a) e r := fun e r he hr => by
    obtain ⟨r0, h0⟩ := hdec e he
    rw [hr.functional (h0.mono hx)]; exact h0
  cases node <;> simp only [NodeChildrenBefore] at hcb <;> simp only [RawOfNode] at h ⊢
  all_goals first
    | exact h
    | (obtain ⟨ra, rb, rfl, ha, hb⟩ := h
       exact ⟨ra, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2 hb⟩)
    | (obtain ⟨ra, rv, rb, rfl, ha, hv, hb⟩ := h
       exact ⟨ra, rv, rb, rfl, back _ _ hcb.1 ha, back _ _ hcb.2.1 hv, back _ _ hcb.2.2 hb⟩)
    | (obtain ⟨ra, rfl, ha⟩ := h
       exact ⟨ra, rfl, back _ _ hcb ha⟩)

/-- Pushing a node whose children precede it, with metadata exact for its decoding, keeps
`ArenasOK`. -/
theorem push_ok {L : verified_arena.Arena level_ast.Univ}
    {nodes nodes' : verified_arena.Arena expr_ast.Node}
    {metas metas' : verified_arena.Arena scope_backend.Meta} {node : expr_ast.Node}
    {m : scope_backend.Meta} {len : Usize} (hok : ArenasOK L nodes metas)
    (hlen : verified_arena.Arena.len nodes = ok len)
    (hcb : NodeChildrenBefore node len.val)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (hm : ∀ raw, RawOfNode (arenaCell nodes) node raw → MetaExact m raw ∧
      (m.polymorphic = false → raw.LevelsOK (LevelClosedA (arenaCell L))))
    (hn : verified_arena.Arena.push nodes node = ok nodes')
    (hmeta : verified_arena.Arena.push metas m = ok metas') :
    ArenasOK L nodes' metas' ∧ ArenaExtends nodes nodes' ∧ arenaCell nodes' len.val = some node := by
  have hl := arena_len_spec hlen
  have hb : arenaLen nodes + 1 ≤ Usize.max + 1 := by
    have := len.hBounds
    simp only [UScalarTy.numBits] at this
    have hm' : Usize.max + 1 = 2 ^ System.Platform.numBits := by
      simp [Usize.max, Usize.numBits]
    omega
  obtain ⟨hw, hx, hl', hc, hother⟩ := arena_push_spec hok.nodesWF hb hn
  obtain ⟨hw1, _, hl1', hc1, hother1⟩ := arena_push_spec hok.metasWF (by rw [hok.len]; exact hb) hmeta
  rw [← hl] at hc hother
  rw [hok.len, ← hl] at hc1 hother1
  have hdec0 : ∀ e : U32, e.val < len.val → ∃ raw, RawTermDenotes (arenaCell nodes) e raw :=
    fun e he => hok.decodes e (by rw [← hl]; exact he)
  have hcell : arenaCell nodes' len.val = some node := hc
  refine ⟨⟨hok.levelsWF, hw, hw1, by rw [hl1', hl', hok.len], ?_, ?_, ?_, ?_⟩, hx, hcell⟩
  · intro e he
    by_cases heq : e.val = len.val
    · obtain ⟨raw, hraw⟩ := rawOfNode_exists hcb hdec0
      refine ⟨raw, ?_⟩
      have := found_raw (nodes := nodes') (i := e) ⟨node, heq ▸ hcell, NodeSame.refl _⟩
        (RawOfNode.mono hx hraw)
      exact this
    · obtain ⟨raw, hraw⟩ := hok.decodes e (by rw [hl'] at he; omega)
      exact ⟨raw, hraw.mono hx⟩
  · intro e mt raw hmt hraw
    by_cases heq : e.val = len.val
    · rw [heq, hc1] at hmt
      cases hmt
      have hr := raw_inv (heq ▸ hcell) hraw
      exact (hm raw (rawOfNode_back hx hcb hdec0 hr)).1
    · rw [hother1 _ heq] at hmt
      have hlt : e.val < len.val := by
        have := arenaCell_some_lt hok.metasWF hmt
        rw [hok.len, ← hl] at this; exact this
      obtain ⟨raw0, h0⟩ := hdec0 e hlt
      rw [hraw.functional (h0.mono hx)]
      exact hok.exact e mt raw0 hmt h0
  · intro e mt raw hmt hraw
    by_cases heq : e.val = len.val
    · rw [heq, hc1] at hmt
      cases hmt
      have hr := raw_inv (heq ▸ hcell) hraw
      exact (hm raw (rawOfNode_back hx hcb hdec0 hr)).2
    · rw [hother1 _ heq] at hmt
      have hlt : e.val < len.val := by
        have := arenaCell_some_lt hok.metasWF hmt
        rw [hok.len, ← hl] at this; exact this
      obtain ⟨raw0, h0⟩ := hdec0 e hlt
      rw [hraw.functional (h0.mono hx)]
      exact hok.poly e mt raw0 hmt h0
  · intro e n hn'
    by_cases heq : e = len.val
    · rw [heq, hcell] at hn'
      cases hn'
      exact hin
    · rw [hother _ heq] at hn'
      exact hok.levelsIn e n hn'

#print axioms meta_of_exact
#print axioms push_ok

theorem free_variable_ok {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {var i : U32} (hok : TermStoreOK L s)
    (h : scope_backend.Storage.free_variable s var = ok (some i, s')) :
    TermStoreOK L s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨_, hx, _⟩ := free_variable_spec hok.wf h
  unfold scope_backend.Storage.free_variable at h
  obtain ⟨o, _, h⟩ := bind_eq_ok h
  obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
  cases sm with
  | inr p =>
    have hp : p.2 = s := by
      cases o with
      | none => cases Result.ok_injective hsm
      | some idx =>
        simp only [lift, bind_ok] at hsm
        obtain ⟨o1, _, hsm⟩ := bind_eq_ok hsm
        obtain ⟨s1, hs1, hsm⟩ := bind_eq_ok hsm
        split at hs1
        · cases Result.ok_injective hs1; cases Result.ok_injective hsm
        · obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          split at hs2
          · split at hs2
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm; rfl
            · cases Result.ok_injective hs2; cases Result.ok_injective hs1
              cases Result.ok_injective hsm
          · cases Result.ok_injective hs2; cases Result.ok_injective hs1
            cases Result.ok_injective hsm
    have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
    rw [hs', hp]
    exact ⟨hok, ArenaExtends.refl _⟩
  | inl _ =>
    simp only [lift, bind_ok] at h
    split at h
    · rename_i val hval
      obtain ⟨len, hlen, h⟩ := bind_eq_ok h
      obtain ⟨o2, _, h⟩ := bind_eq_ok h
      cases o2 with
      | none => cases Result.ok_injective h
      | some val1 =>
        obtain ⟨a, ha, h⟩ := bind_eq_ok h
        obtain ⟨m, hm, h⟩ := bind_eq_ok h
        obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
        obtain ⟨c, _, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        have hfree : ∀ raw, RawOfNode (arenaCell s.nodes) (.Free var) raw →
            MetaExact { m with free := val } raw ∧
              (({ m with free := val } : scope_backend.Meta).polymorphic = false →
                raw.LevelsOK (LevelClosedA (arenaCell L))) := by
          intro raw hr
          simp only [RawOfNode] at hr
          subst hr
          refine ⟨?_, fun _ => trivial⟩
          refine exact_of_default hm ?_ ?_ val ?_
          · rfl
          · intro _ h; exact h
          have := U32.checked_add_bv_spec var 1#u32
          rw [hval] at this
          obtain ⟨_, hv, _⟩ := this
          exact hv
        obtain ⟨hok', _, _⟩ := push_ok (node := .Free var) hok hlen trivial trivial hfree ha ha1
        exact ⟨hok', hx⟩
    · cases Result.ok_injective h

theorem storage_node_ok {L : verified_arena.Arena level_ast.Univ} {s s' : scope_backend.Storage}
    {node : expr_ast.Node} {leaf uh : Bool} {i : U32} (hok : TermStoreOK L s)
    (hleaf : leaf = false → NodeLevelsOK (LevelClosedA (arenaCell L)) node)
    (hin : NodeLevelsOK (fun l => l.val < arenaLen L) node)
    (h : scope_backend.Storage.node s node leaf uh = ok (some i, s')) :
    TermStoreOK L s' ∧ ArenaExtends s.nodes s'.nodes := by
  obtain ⟨_, hx, _⟩ := storage_node_spec hok.wf h
  unfold scope_backend.Storage.node at h
  split at h
  · exact free_variable_ok hok h
  · obtain ⟨len, hlen, h⟩ := bind_eq_ok h
    obtain ⟨b, hb, h⟩ := bind_eq_ok h
    split at h
    · rename_i hbt
      subst hbt
      have hcb := children_before_spec hb
      obtain ⟨hash, _, h⟩ := bind_eq_ok h
      obtain ⟨sm, hsm, h⟩ := bind_eq_ok h
      cases sm with
      | inr p =>
        have hp : p.2 = s := by
          split at hsm
          · obtain ⟨ib, _, hsm⟩ := bind_eq_ok hsm
            obtain ⟨o, _, hsm⟩ := bind_eq_ok hsm
            cases o with
            | none => cases Result.ok_injective hsm
            | some _ => cases Result.ok_injective hsm; rfl
          · cases Result.ok_injective hsm
        have hs' : s' = p.2 := by cases Result.ok_injective h; rfl
        rw [hs', hp]
        exact ⟨hok, ArenaExtends.refl _⟩
      | inl _ =>
        obtain ⟨o, _, h⟩ := bind_eq_ok h
        cases o with
        | none => cases Result.ok_injective h
        | some val =>
          obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
          cases o1 with
          | none => cases Result.ok_injective h
          | some m =>
            obtain ⟨a, ha, h⟩ := bind_eq_ok h
            obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
            obtain ⟨hok', _, _⟩ := push_ok hok hlen hcb hin (fun raw hr => ⟨meta_of_exact hok ho1 hr, meta_of_poly hok hleaf ho1 hr⟩) ha ha1
            split at h
            · obtain ⟨_, _, h⟩ := bind_eq_ok h
              obtain ⟨_, _, h⟩ := bind_eq_ok h
              cases Result.ok_injective h
              exact ⟨hok', hx⟩
            · cases Result.ok_injective h
              exact ⟨hok', hx⟩
    · cases Result.ok_injective h

/-- `Terms::node` keeps `TermStoreOK`, and the new handle decodes to the expected raw term. -/
theorem terms_node_ok {t t' : term.Terms} {node : expr_ast.Node} {i : U32} {r : RawTerm}
    (hok : TermStoreOK t.u.levels t.scope) (hr : RawOfNode (arenaCell t.scope.nodes) node r)
    (h : term.Terms.node t node = ok (i, t')) :
    TermStoreOK t'.u.levels t'.scope ∧ ArenaExtends t.scope.nodes t'.scope.nodes ∧ t'.u = t.u ∧
      RawTermDenotes (arenaCell t'.scope.nodes) i r := by
  obtain ⟨_, hx, hu, hraw⟩ := node_raw hok.wf hr h
  refine ⟨?_, hx, hu, hraw⟩
  unfold term.Terms.node at h
  obtain ⟨⟨o, s⟩, hc, h⟩ := bind_eq_ok h
  obtain ⟨i', hi', h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  cases o with
  | none => simp [core.option.Option.expect] at hi'
  | some j =>
    simp only [core.option.Option.expect] at hi'
    cases Result.ok_injective hi'
    unfold scope_backend.Storage.construct at hc
    obtain ⟨len, hlen, hc⟩ := bind_eq_ok hc
    obtain ⟨b, hb, hc⟩ := bind_eq_ok hc
    split at hc
    · rename_i hbt
      obtain ⟨leaf, hleaf, hc⟩ := bind_eq_ok hc
      have hin := levels_before_true (hbt ▸ hb)
      rw [arena_len_spec hlen] at hin
      exact (storage_node_ok hok (fun hf => parameters_false hok.levelsWF (hf ▸ hleaf)) hin hc).1
    · cases Result.ok_injective hc

#print axioms terms_node_ok

end Layered.Terms
