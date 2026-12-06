import Layered.Check.NdjsonBuilders

/-!
# NDJSON Fast Lines (`parse.rs:649-744`)

`fast_line` commits the common layouts of application, binder, constant and name lines directly. It
looks the children up densely, checks that the line's index is the next dense one, builds the node with
`import_compound` or `import_node` (or interns the name) and pushes the handle onto the dense part of
the map. Every other line is left alone. So a fast line keeps the invariants a builder record keeps.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.Refinement.Fixpoint
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms

namespace Layered.Check

/-- What a fast line keeps: the input changes only in its terms, environment, name and expression maps
and the copy-component flag of its views, which it only sets, and the invariants hold. -/
abbrev FastLinePost (inp inp' : parse.Input) (ctx : synthetic.Context) (rows : U32 → Option env.Decl) : Prop :=
  (∃ (tt : term.Terms) (ev : env.Environment) (nm xm : parse.IndexMap) (b : Bool),
    (inp.views.read_copy_component = true → b = true) ∧
    inp' = { inp with t := tt, env := ev, exprs := xm, names := nm, views := { inp.views with read_copy_component := b } }) ∧
  StoreOK inp'.t.u.levels inp'.t.scope ∧ LevelArenaWF inp'.t.u.levels ∧ InstOK inp'.t ∧
  NameTablesOK inp'.env ∧ EnvOK inp'.t inp'.env ctx rows ∧ IngestTablesOK inp' ∧
  ArenaExtends inp.t.scope.nodes inp'.t.scope.nodes ∧ ArenaExtends inp.t.u.levels inp'.t.u.levels ∧
  DeclsKept inp.env inp'.env ∧ NamesKeep inp.env inp'.env

section
variable {inp : parse.Input} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
  (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
  (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
include hok hlw hinst hnt hE hT

theorem fastLinePost_refl : FastLinePost inp inp ctx rows :=
  ⟨⟨inp.t, inp.env, inp.names, inp.exprs, inp.views.read_copy_component, id, rfl⟩, hok, hlw, hinst, hnt, hE, hT,
    ArenaExtends.refl _, ArenaExtends.refl _, DeclsKept.refl _, NamesKeep.refl _⟩

/-- A node imported over handles of the expression map, pushed onto its dense part. -/
theorem fast_node_leaf {n : expr_ast.Node} {r : RawTerm} {e : U32} {t' : term.Terms} {d : alloc.vec.Vec U32}
    (hr : RawOfNode (arenaCell inp.t.scope.nodes) n r) (hf : r.freeBound = 0)
    (himp : term.Terms.import_node inp.t n = ok (e, t') ∨ term.Terms.import_compound inp.t n = ok (e, t'))
    (hp : alloc.vec.Vec.push inp.exprs.dense e = ok d) :
    FastLinePost inp { inp with t := t', exprs := { inp.exprs with dense := d } } ctx rows := by
  obtain ⟨hsc, hok', hxN, hxM, hden⟩ : t' = { inp.t with scope := t'.scope } ∧ StoreOK t'.u.levels t'.scope ∧
      ArenaExtends inp.t.scope.nodes t'.scope.nodes ∧ ArenaExtends inp.t.scope.«meta» t'.scope.«meta» ∧
      RawTermDenotes (arenaCell t'.scope.nodes) e r := by
    rcases himp with himp | himp
    · exact terms_import_node_store_ok hok hr himp
    · exact terms_import_compound_store_ok hok hr hf himp
  have hu : t'.u = inp.t.u := by rw [hsc]
  have hinst' : InstOK t' := by
    obtain ⟨vals, hv, hc⟩ := hinst
    refine ⟨vals, ?_, ?_⟩
    · rw [hsc]; exact hv
    · rw [hsc]; exact hc.mono hxN (ArenaExtends.refl _)
  refine ⟨⟨t', inp.env, inp.names, _, inp.views.read_copy_component, id, rfl⟩, hok', by rw [hu]; exact hlw, hinst', hnt,
    hE.grow hxN hlw.mem (by rw [hu]; exact hlw.mem) (by rw [hu]; exact ArenaExtends.refl _),
    ⟨hT.1, hT.2.1.mono fun _ ⟨u, hc⟩ => ⟨u, by rw [hu]; exact hc⟩,
      indexMap_push_ok (hT.2.2.mono fun _ ⟨raw, hraw, h0⟩ => ⟨raw, hraw.mono hxN, h0⟩) ⟨r, hden, hf⟩ hp⟩,
    hxN, by rw [hu]; exact ArenaExtends.refl _, DeclsKept.refl _, NamesKeep.refl _⟩

/-- A string name interned under a prefix, pushed onto the dense part of the name map. -/
theorem fast_str_name_leaf {self1 : parse.Input} {pre n : U32} {part : Str} {e : env.Environment}
    {d : alloc.vec.Vec U32}
    (hs1 : parse.views.Input.read_name_part inp part = ok self1)
    (hs : env.Environment.str_name self1.env pre part = ok (n, e))
    (hp : alloc.vec.Vec.push self1.names.dense n = ok d) :
    FastLinePost inp { self1 with env := e, names := { self1.names with dense := d } } ctx rows := by
  have hself1 : ∃ b, (inp.views.read_copy_component = true → b = true) ∧
      self1 = { inp with views := { inp.views with read_copy_component := b } } := by
    unfold parse.views.Input.read_name_part at hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    obtain ⟨_, -, hs1⟩ := bind_eq_ok hs1
    split at hs1
    · obtain ⟨c, -, hs1⟩ := bind_eq_ok hs1
      split at hs1
      · cases Result.ok_injective hs1; exact ⟨true, fun _ => rfl, rfl⟩
      · cases Result.ok_injective hs1; exact ⟨inp.views.read_copy_component, id, rfl⟩
    · cases Result.ok_injective hs1; exact ⟨inp.views.read_copy_component, id, rfl⟩
  obtain ⟨bv, hbv, rfl⟩ := hself1
  obtain ⟨hnt', _, hcell, hxk⟩ := str_name_tables hnt hs
  obtain ⟨hk, hg, hkeep, hc⟩ := str_name_interns hs
  exact ⟨⟨inp.t, e, _, inp.exprs, bv, hbv, rfl⟩, hok, hlw, hinst, hnt', hE.intern hk hg hkeep hc,
    ⟨indexMap_push_ok (hT.1.mono fun _ hv => hv.mono hxk) ⟨_, hcell⟩ hp, hT.2.1, hT.2.2⟩,
    ArenaExtends.refl _, ArenaExtends.refl _, hk, hkeep⟩

/-- A numeric name interned under a prefix, pushed onto the dense part of the name map. -/
theorem fast_num_name_leaf {pre n : U32} {i : num_bigint.biguint.BigUint} {e : env.Environment}
    {d : alloc.vec.Vec U32}
    (hs : env.Environment.num_name inp.env pre i = ok (n, e))
    (hp : alloc.vec.Vec.push inp.names.dense n = ok d) :
    FastLinePost inp { inp with env := e, names := { inp.names with dense := d } } ctx rows := by
  unfold env.Environment.num_name at hs
  obtain ⟨hnt', _, hcell, hxk⟩ := intern_name_tables hnt hs
  have hk := intern_name_kept hs
  have hg := intern_name_grow hs
  have hkeep := intern_name_keep hs
  have hc := intern_name_cells hs
  exact ⟨⟨inp.t, e, _, inp.exprs, inp.views.read_copy_component, id, rfl⟩, hok, hlw, hinst, hnt',
    hE.intern hk hg hkeep hc,
    ⟨indexMap_push_ok (hT.1.mono fun _ hv => hv.mono hxk) ⟨_, hcell⟩ hp, hT.2.1, hT.2.2⟩,
    ArenaExtends.refl _, ArenaExtends.refl _, hk, hkeep⟩

end

#print axioms fast_node_leaf
#print axioms fast_str_name_leaf
#print axioms fast_num_name_leaf


/-- Close a branch returning a different first component. -/
local macro "fl_absurd" : tactic => `(tactic| cases (Prod.mk.inj (Result.ok_injective ‹_›)).1)

/-- `binder_fields` reads a binder's type and body as dense expression indices. -/
theorem binder_fields_ok {self : parse.Input} {c c' : ingest.Exact} {d b : U32}
    (h : parse.Input.binder_fields self c = ok (some (d, b), c')) :
    (∃ x, parse.IndexMap.next self.exprs x = ok (some d)) ∧ ∃ y, parse.IndexMap.next self.exprs y = ok (some b) := by
  unfold parse.Input.binder_fields at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o, c1⟩, -, h⟩ := bind_eq_ok h
  rcases o with _ | _
  · fl_absurd
  obtain ⟨⟨o1, c2⟩, -, h⟩ := bind_eq_ok h
  rcases o1 with _ | x1
  · fl_absurd
  obtain ⟨o2, hn2, h⟩ := bind_eq_ok h
  rcases o2 with _ | v2
  · fl_absurd
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o3, c3⟩, -, h⟩ := bind_eq_ok h
  rcases o3 with _ | _
  · fl_absurd
  obtain ⟨⟨o4, c4⟩, -, h⟩ := bind_eq_ok h
  rcases o4 with _ | x4
  · fl_absurd
  obtain ⟨o5, -, h⟩ := bind_eq_ok h
  rcases o5 with _ | _
  · fl_absurd
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o6, c5⟩, -, h⟩ := bind_eq_ok h
  rcases o6 with _ | _
  · fl_absurd
  obtain ⟨⟨o7, c6⟩, -, h⟩ := bind_eq_ok h
  rcases o7 with _ | x7
  · fl_absurd
  obtain ⟨o8, hn8, h⟩ := bind_eq_ok h
  rcases o8 with _ | v8
  · fl_absurd
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨o9, c7⟩, -, h⟩ := bind_eq_ok h
  rcases o9 with _ | _
  · fl_absurd
  obtain ⟨hdb, -⟩ := Prod.mk.inj (Result.ok_injective h)
  cases hdb
  exact ⟨⟨_, hn8⟩, ⟨_, hn2⟩⟩

#print axioms binder_fields_ok


/-- The universe list loop of a constant fast line keeps the input: when it stops the line, it hands
the input back. -/
theorem fast_line_loop_input :
    ∀ (i : parse.Input) (c : ingest.Exact) (val : U8) (val1 : U32) (us : alloc.vec.Vec U32)
      (a : Array U8 17#usize) (a1 : Array U8 7#usize) (a2 : Array U8 1#usize) (s s1 s2 s3 : Slice U8) out,
      parse.Input.fast_line_loop i c val val1 us a a1 a2 s s1 s2 s3 = ok out → ∀ p, out = .inl p → p.2 = i := by
  partial_induct parse.Input.fast_line_loop
  intro loop ih i c val val1 us a a1 a2 s s1 s2 s3 out h p hp
  obtain ⟨⟨o, c1⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨s4, hs4, h⟩ := bind_eq_ok h
  have hrec : ∀ t, s4 = .inr (.inl t) → t.1 = i := by
    intro t ht
    subst ht
    rcases o with _ | v
    · cases Result.ok_injective hs4
    obtain ⟨o1, -, hs4⟩ := bind_eq_ok hs4
    rcases o1 with _ | v3
    · cases Result.ok_injective hs4
    obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
    obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
    obtain ⟨⟨o2, c2⟩, -, hs4⟩ := bind_eq_ok hs4
    change (if core.option.Option.is_some o2 = true then _ else _) = ok _ at hs4
    split at hs4
    · cases Result.ok_injective hs4
    · obtain ⟨_, -, hs4⟩ := bind_eq_ok hs4
      obtain ⟨⟨o3, c3⟩, -, hs4⟩ := bind_eq_ok hs4
      rcases o3 with _ | _
      · cases Result.ok_injective hs4
      · cases Result.ok_injective hs4; rfl
  rcases s4 with ⟨o1, _⟩ | (t | q)
  · cases Result.ok_injective h
    cases hp
    rfl
  · obtain ⟨i1, e, i2, i3, v, a3, a4, a5, s6, s7, s8, s9⟩ := t
    have := hrec _ rfl
    simp only at this
    subst this
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ h p hp
  · cases Result.ok_injective h
    cases hp

#print axioms fast_line_loop_input


set_option hygiene false in
/-- Close a branch handing the input back unchanged. -/
local macro "fl_none" : tactic =>
  `(tactic| (obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact fastLinePost_refl hok hlw hinst hnt hE hT))

/-- `fast_line` (`parse.rs:649-744`) either hands the input back or commits one application, binder,
constant or name line, keeping the builder invariants. -/
theorem fast_line_sound {inp inp' : parse.Input} {rest : Slice U8} {o : Option Usize}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hnt : NameTablesOK inp.env) (hE : EnvOK inp.t inp.env ctx rows) (hT : IngestTablesOK inp)
    (h : parse.Input.fast_line inp rest = ok (o, inp')) : FastLinePost inp inp' ctx rows := by
  have hex : ∀ {x v : U32}, parse.IndexMap.next inp.exprs (UScalar.cast .U64 x) = ok (some v) →
      ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) v raw ∧ raw.freeBound = 0 := fun hn =>
    indexMap_next_ok hT.2.2 hn
  have hex' : ∀ {x : U64} {v : U32}, parse.IndexMap.next inp.exprs x = ok (some v) →
      ∃ raw, RawTermDenotes (arenaCell inp.t.scope.nodes) v raw ∧ raw.freeBound = 0 := fun hn =>
    indexMap_next_ok hT.2.2 hn
  clear hex
  unfold parse.Input.fast_line at h
  obtain ⟨c, -, h⟩ := bind_eq_ok h
  obtain ⟨ob, -, h⟩ := bind_eq_ok h
  split at h
  swap
  · fl_none
  split at h
  · -- an application line
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, c1⟩, -, h⟩ := bind_eq_ok h
    rcases o1 with _ | _
    · fl_none
    obtain ⟨⟨o2, c2⟩, -, h⟩ := bind_eq_ok h
    rcases o2 with _ | val1
    · fl_none
    obtain ⟨o3, hn3, h⟩ := bind_eq_ok h
    rcases o3 with _ | val2
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o4, c3⟩, -, h⟩ := bind_eq_ok h
    rcases o4 with _ | _
    · fl_none
    obtain ⟨⟨o5, c4⟩, -, h⟩ := bind_eq_ok h
    rcases o5 with _ | val3
    · fl_none
    obtain ⟨o6, hn6, h⟩ := bind_eq_ok h
    rcases o6 with _ | val4
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o7, c5⟩, -, h⟩ := bind_eq_ok h
    rcases o7 with _ | _
    · fl_none
    obtain ⟨⟨o8, c6⟩, -, h⟩ := bind_eq_ok h
    rcases o8 with _ | val5
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o9, c7⟩, -, h⟩ := bind_eq_ok h
    rcases o9 with _ | _
    · fl_none
    obtain ⟨o10, -, h⟩ := bind_eq_ok h
    rcases o10 with _ | _
    · fl_none
    obtain ⟨o11, -, h⟩ := bind_eq_ok h
    rcases o11 with _ | _
    · fl_none
    obtain ⟨⟨e, t'⟩, himp, h⟩ := bind_eq_ok h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨ra, hra, hfa⟩ := hex' hn6
    obtain ⟨rb, hrb, hfb⟩ := hex' hn3
    exact fast_node_leaf hok hlw hinst hnt hE hT (n := .App val4 val2) (r := .app ra rb) ⟨ra, rb, rfl, hra, hrb⟩
      (by simp [RawTerm.freeBound, hfa, hfb]) (.inr himp) hd
  · -- a Π line
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, c1⟩, -, h⟩ := bind_eq_ok h
    rcases o1 with _ | _
    · fl_none
    obtain ⟨⟨o2, c2⟩, -, h⟩ := bind_eq_ok h
    rcases o2 with _ | _
    · fl_none
    obtain ⟨⟨o3, c3⟩, hbf, h⟩ := bind_eq_ok h
    rcases o3 with _ | ⟨dd, bb⟩
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o4, c4⟩, -, h⟩ := bind_eq_ok h
    rcases o4 with _ | _
    · fl_none
    obtain ⟨⟨o5, c5⟩, -, h⟩ := bind_eq_ok h
    rcases o5 with _ | val2
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o6, c6⟩, -, h⟩ := bind_eq_ok h
    rcases o6 with _ | _
    · fl_none
    obtain ⟨o7, -, h⟩ := bind_eq_ok h
    rcases o7 with _ | _
    · fl_none
    obtain ⟨o8, -, h⟩ := bind_eq_ok h
    rcases o8 with _ | _
    · fl_none
    obtain ⟨⟨e, t'⟩, himp, h⟩ := bind_eq_ok h
    obtain ⟨d, hd, h⟩ := bind_eq_ok h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨⟨x, hnx⟩, ⟨y, hny⟩⟩ := binder_fields_ok hbf
    obtain ⟨ra, hra, hfa⟩ := hex' hnx
    obtain ⟨rb, hrb, hfb⟩ := hex' hny
    exact fast_node_leaf hok hlw hinst hnt hE hT (n := .Pi dd bb) (r := .pi ra rb) ⟨ra, rb, rfl, hra, hrb⟩
      (by simp [RawTerm.freeBound, hfa, hfb]) (.inr himp) hd
  · -- a λ or name line
    obtain ⟨o1, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o2, c1⟩, -, h⟩ := bind_eq_ok h
      rcases o2 with _ | _
      · fl_none
      obtain ⟨⟨o3, c2⟩, -, h⟩ := bind_eq_ok h
      rcases o3 with _ | val1
      · fl_none
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o4, c3⟩, -, h⟩ := bind_eq_ok h
      rcases o4 with _ | _
      · fl_none
      obtain ⟨⟨o5, c4⟩, -, h⟩ := bind_eq_ok h
      rcases o5 with _ | _
      · fl_none
      obtain ⟨⟨o6, c5⟩, hbf, h⟩ := bind_eq_ok h
      rcases o6 with _ | ⟨dd, bb⟩
      · fl_none
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o7, c6⟩, -, h⟩ := bind_eq_ok h
      rcases o7 with _ | _
      · fl_none
      obtain ⟨o8, -, h⟩ := bind_eq_ok h
      rcases o8 with _ | _
      · fl_none
      obtain ⟨o9, -, h⟩ := bind_eq_ok h
      rcases o9 with _ | _
      · fl_none
      obtain ⟨⟨e, t'⟩, himp, h⟩ := bind_eq_ok h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨⟨x, hnx⟩, ⟨y, hny⟩⟩ := binder_fields_ok hbf
      obtain ⟨ra, hra, hfa⟩ := hex' hnx
      obtain ⟨rb, hrb, hfb⟩ := hex' hny
      exact fast_node_leaf hok hlw hinst hnt hE hT (n := .Lam dd bb) (r := .lam ra rb) ⟨ra, rb, rfl, hra, hrb⟩
        (by simp [RawTerm.freeBound, hfa, hfb]) (.inr himp) hd
    · obtain ⟨b1, -, h⟩ := bind_eq_ok h
      split at h
      · obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o2, c1⟩, -, h⟩ := bind_eq_ok h
        rcases o2 with _ | _
        · fl_none
        obtain ⟨⟨o3, c2⟩, -, h⟩ := bind_eq_ok h
        rcases o3 with _ | val1
        · fl_none
        obtain ⟨_, -, h⟩ := bind_eq_ok h
        obtain ⟨⟨o4, c3⟩, -, h⟩ := bind_eq_ok h
        change (if core.option.Option.is_some o4 = true then _ else _) = ok _ at h
        split at h
        · obtain ⟨⟨o5, c4⟩, -, h⟩ := bind_eq_ok h
          rcases o5 with _ | val2
          · fl_none
          obtain ⟨o6, -, h⟩ := bind_eq_ok h
          rcases o6 with _ | val3
          · fl_none
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨o7, c5⟩, -, h⟩ := bind_eq_ok h
          rcases o7 with _ | _
          · fl_none
          obtain ⟨⟨o8, c6⟩, -, h⟩ := bind_eq_ok h
          rcases o8 with _ | val4
          · fl_none
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨o9, c7⟩, -, h⟩ := bind_eq_ok h
          rcases o9 with _ | _
          · fl_none
          obtain ⟨o10, -, h⟩ := bind_eq_ok h
          rcases o10 with _ | _
          · fl_none
          obtain ⟨o11, -, h⟩ := bind_eq_ok h
          rcases o11 with _ | _
          · fl_none
          obtain ⟨self1, hs1, h⟩ := bind_eq_ok h
          obtain ⟨⟨n, e⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨d, hd, h⟩ := bind_eq_ok h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact fast_str_name_leaf hok hlw hinst hnt hE hT hs1 hs hd
        · obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨o5, c4⟩, -, h⟩ := bind_eq_ok h
          rcases o5 with _ | _
          · fl_none
          obtain ⟨⟨o6, c5⟩, -, h⟩ := bind_eq_ok h
          rcases o6 with _ | val2
          · fl_none
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨o7, c6⟩, -, h⟩ := bind_eq_ok h
          rcases o7 with _ | _
          · fl_none
          obtain ⟨⟨o8, c7⟩, -, h⟩ := bind_eq_ok h
          rcases o8 with _ | val3
          · fl_none
          obtain ⟨o9, -, h⟩ := bind_eq_ok h
          rcases o9 with _ | val4
          · fl_none
          obtain ⟨_, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨o10, c8⟩, -, h⟩ := bind_eq_ok h
          rcases o10 with _ | _
          · fl_none
          obtain ⟨o11, -, h⟩ := bind_eq_ok h
          rcases o11 with _ | _
          · fl_none
          obtain ⟨o12, -, h⟩ := bind_eq_ok h
          rcases o12 with _ | _
          · fl_none
          obtain ⟨bu, -, h⟩ := bind_eq_ok h
          obtain ⟨⟨n, e⟩, hs, h⟩ := bind_eq_ok h
          obtain ⟨d, hd, h⟩ := bind_eq_ok h
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
          exact fast_num_name_leaf hok hlw hinst hnt hE hT hs hd
      · fl_none
  · -- a constant line
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o1, c1⟩, -, h⟩ := bind_eq_ok h
    rcases o1 with _ | _
    · fl_none
    obtain ⟨⟨o2, c2⟩, -, h⟩ := bind_eq_ok h
    rcases o2 with _ | val1
    · fl_none
    obtain ⟨o3, -, h⟩ := bind_eq_ok h
    rcases o3 with _ | val2
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o4, c3⟩, -, h⟩ := bind_eq_ok h
    rcases o4 with _ | _
    · fl_none
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨o5, c4⟩, -, h⟩ := bind_eq_ok h
    obtain ⟨s3, hs3, h⟩ := bind_eq_ok h
    rcases s3 with ⟨c5, us⟩ | p
    · obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o6, c6⟩, -, h⟩ := bind_eq_ok h
      rcases o6 with _ | _
      · fl_none
      obtain ⟨⟨o7, c7⟩, -, h⟩ := bind_eq_ok h
      rcases o7 with _ | val3
      · fl_none
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨o8, c8⟩, -, h⟩ := bind_eq_ok h
      rcases o8 with _ | _
      · fl_none
      obtain ⟨o9, -, h⟩ := bind_eq_ok h
      rcases o9 with _ | _
      · fl_none
      obtain ⟨o10, -, h⟩ := bind_eq_ok h
      rcases o10 with _ | _
      · fl_none
      obtain ⟨n, -, h⟩ := bind_eq_ok h
      obtain ⟨ua, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨e, t'⟩, himp, h⟩ := bind_eq_ok h
      obtain ⟨d, hd, h⟩ := bind_eq_ok h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact fast_node_leaf hok hlw hinst hnt hE hT (n := .Const n ua) (r := .const n (UniverseArgs.toList ua)) rfl rfl
        (.inl himp) hd
    · have hp : p.2 = inp := by
        split at hs3
        · obtain ⟨s4, hs4, hs3⟩ := bind_eq_ok hs3
          rcases s4 with q | q
          · cases Result.ok_injective hs3
            exact fast_line_loop_input _ _ _ _ _ _ _ _ _ _ _ _ _ hs4 _ rfl
          · cases Result.ok_injective hs3
        · cases Result.ok_injective hs3
      obtain ⟨o', i'⟩ := p
      simp only at hp
      subst hp
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact fastLinePost_refl hok hlw hinst hnt hE hT
  · fl_none

#print axioms fast_line_sound

end Layered.Check
