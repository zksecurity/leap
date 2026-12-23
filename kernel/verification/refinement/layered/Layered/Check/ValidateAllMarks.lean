import Layered.Check.QuotientDecls
import Layered.Check.ValidateAllDeps
import Layered.Check.DepForLiterals

/-!
# The Roots `validate_all` Marks (`inductive.rs:981-1000`)

The dependency walk marks the root it starts from, unless the root is a leaf with nothing to check, and never
unmarks a node. So once `validate_all` has walked the type of every name of the block and the right-hand side of
every rule, each of them is marked in the table in use.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- A root the table in use marks, or a leaf with no constant, child or literal. -/
def RootMarked (a : parse.Input) (r : U32) : Prop :=
  DepMarked a r ∨ QuietLeaf (termCell a.t.scope) r

/-- The monotonic walk's loop (`parse.rs`) keeps every mark of the stream memo. -/
theorem dep_mono_loop_marks
    {out : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32}
    (todo : alloc.vec.Vec U32) (self : parse.Input)
    (h : parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out)
    (hok : out.1 = .Ok ()) :
    ∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u := by
  revert todo self out
  suffices ∀ todo self out,
      parse.Input.check_dependencies_monotonic_loop_loop todo self = Result.ok out → out.1 = .Ok () →
      ∀ u, MarkedS self.stream_memo u → MarkedS out.2.1.stream_memo u by
    intro out todo self h hok u hu
    exact this todo self out h hok u hu
  partial_induct parse.Input.check_dependencies_monotonic_loop_loop
  intro loop ih todo self out h hok u hu
  have keepBit {m m' : parse.StreamMemo} {e : U32} {old : Bool}
      (call : parse.StreamMemo.test_and_set_deps_ok m e = Result.ok (old, m')) :
      MarkedS m u → MarkedS m' u :=
    fun h => ((test_and_set_deps_ok_spec call).2.1 u).mpr (.inr h)
  have keepBytes {a b : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.byte_array_literal_support a = Result.ok (r, b)) :
      MarkedS a.stream_memo u → MarkedS b.stream_memo u := by
    obtain ⟨_, rfl⟩ := byte_array_literal_support_package call
    exact id
  have keepString {a b : parse.Input} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
      (call : parse.Input.string_literal_support a = Result.ok (r, b)) :
      MarkedS a.stream_memo u → MarkedS b.stream_memo u := by
    obtain ⟨_, _, rfl⟩ := string_literal_support_package call
    exact id
  obtain ⟨⟨o, todo1⟩, -, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hu
  | some e =>
    obtain ⟨s, -, h⟩ := bind_eq_ok h
    obtain ⟨nv, -, h⟩ := bind_eq_ok h
    obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
    obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
    have hk1 : ∀ x, s1 = .inr x → MarkedS (Sum.elim (fun p : parse.Input × alloc.vec.Vec U32 => p.1)
        (fun p : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32 => p.2.1) x).stream_memo u := by
      cases nv with
      | Const n _ =>
        obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
        cases r <;> cases Result.ok_injective hs1 <;> intro x hx <;> cases hx <;> exact hu
      | App _ _ | Lam _ _ | Pi _ _ =>
        cases Result.ok_injective hs1
        intro x hx
        cases hx
      | Let a b c =>
        obtain ⟨⟨b1, sm⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨t2, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨b2, sm1⟩, h2, hs1⟩ := bind_eq_ok hs1
        obtain ⟨t3, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨⟨b3, sm2⟩, h3, hs1⟩ := bind_eq_ok hs1
        have hm := keepBit h3 (keepBit h2 (keepBit h1 hu))
        cases b3
        · obtain ⟨t4, -, hs1⟩ := bind_eq_ok hs1
          cases Result.ok_injective hs1
          intro x hx
          cases hx
          exact hm
        · cases Result.ok_injective hs1
          intro x hx
          cases hx
          exact hm
      | Proj n _ a =>
        obtain ⟨⟨b1, sm⟩, h1, hs1⟩ := bind_eq_ok hs1
        obtain ⟨t2, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
        have hm := keepBit h1 hu
        cases r <;> cases Result.ok_injective hs1 <;> intro x hx <;> cases hx <;> exact hm
      | Nat =>
        obtain ⟨s2, -, hs1⟩ := bind_eq_ok hs1
        obtain ⟨r, -, hs1⟩ := bind_eq_ok hs1
        cases r <;> cases Result.ok_injective hs1 <;> intro x hx <;> cases hx <;> exact hu
      | Str =>
        obtain ⟨⟨r, self1⟩, h1, hs1⟩ := bind_eq_ok hs1
        have hm := keepString h1 hu
        cases r <;> cases Result.ok_injective hs1 <;> intro x hx <;> cases hx <;> exact hm
      | ByteArray =>
        obtain ⟨⟨r, self1⟩, h1, hs1⟩ := bind_eq_ok hs1
        have hm := keepBytes h1 hu
        cases r <;> cases Result.ok_injective hs1 <;> intro x hx <;> cases hx <;> exact hm
      | Bound _ | Free _ | «Sort» _ =>
        cases Result.ok_injective hs1
        intro x hx
        cases hx
        exact hu
    have hk2 : MarkedS (Sum.elim (fun p : parse.Input × alloc.vec.Vec U32 => p.1)
        (fun p : core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input × alloc.vec.Vec U32 => p.2.1) s2).stream_memo u := by
      rcases s1 with ⟨todo2, a, b⟩ | x
      · obtain ⟨⟨b1, sm⟩, h1, hs2⟩ := bind_eq_ok hs2
        obtain ⟨t3, -, hs2⟩ := bind_eq_ok hs2
        obtain ⟨⟨b2, sm1⟩, h2, hs2⟩ := bind_eq_ok hs2
        have hm := keepBit h2 (keepBit h1 hu)
        cases b2
        · obtain ⟨t4, -, hs2⟩ := bind_eq_ok hs2
          cases Result.ok_injective hs2
          exact hm
        · cases Result.ok_injective hs2
          exact hm
      · cases Result.ok_injective hs2
        exact hk1 _ rfl
    rcases s2 with ⟨self1, todo2⟩ | t
    · exact ih todo2 self1 out h hok u hk2
    · cases Result.ok_injective h
      exact hk2

/-- `check_dependencies_monotonic` (`parse.rs`) keeps every mark of the stream memo and marks its root. -/
theorem dep_mono_marks {self self' : parse.Input} {root : U32}
    (h : parse.Input.check_dependencies_monotonic self root = Result.ok (.Ok (), self')) :
    (∀ u, MarkedS self.stream_memo u → MarkedS self'.stream_memo u) ∧ MarkedS self'.stream_memo root := by
  unfold parse.Input.check_dependencies_monotonic at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨sm, hm, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨r, out, _⟩, hloop, h⟩ := bind_eq_ok h
  cases r with
  | Err _ =>
    simp only [core.result.Result.is_err, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok u =>
    cases u
    simp only [core.result.Result.is_err, bind_ok] at h
    cases Result.ok_injective h
    have keep := dep_mono_loop_marks _ _ hloop rfl
    have marked := (set_deps_ok_spec hm).1
    exact ⟨fun u hu => keep u ((marked u).mpr (.inr hu)), keep root ((marked root).mpr (.inl rfl))⟩

/-- The plain walk (`parse.rs:1529-1545`, loop `:1577-1621`) keeps every mark and marks its root. -/
theorem plain_dep_marks {a b : parse.Input} {root : U32} (plain : a.recording_deps = false)
    (wf : TermStoreWF a.t.scope) (cells : TermCellsDecode a.t.scope)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, MarkedB a.dependencies u → MarkedB b.dependencies u) ∧ MarkedB b.dependencies root := by
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, -, -, -, -, markedAt, -⟩ := mark_dependency_ok mark
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot := (markEq root).2 (.inl rfl)
  have keep : ∀ u, MarkedB a.dependencies u → MarkedB marked.dependencies u := fun u hu => (markEq u).2 (.inr hu)
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ⟨keep, atRoot⟩
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, _, call⟩ := bind_eq_ok call
    obtain ⟨todo, _, call⟩ := bind_eq_ok call
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have mono := depB_loop_induct (out := (.Ok (), visited, rest))
      (fun inp _ => ∀ u, MarkedB inp.dependencies u → MarkedB visited.dependencies u)
      (fun _ eq u hu => by subst eq; exact hu)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ marks _ _ _ ih u hu => ih u (marks.1 u hu)) todo _ walk rfl (ht ▸ wf) (ht ▸ cells)
    exact ⟨fun u hu => mono u (keep u hu), mono root atRoot⟩

/-- `check_dependencies` in either mode keeps every mark and leaves its root marked or a quiet leaf. -/
theorem dep_marks {a b : parse.Input} {root : U32} (wf : TermStoreWF a.t.scope) (cells : TermCellsDecode a.t.scope)
    (hdc : DepClosed a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    (∀ u, DepMarked a u → DepMarked b u) ∧ RootMarked b root := by
  obtain ⟨-, -, -, hr, -, -, -⟩ := dep_ok wf cells hdc call
  cases hra : a.recording_deps with
  | false =>
    obtain ⟨mono, atRoot⟩ := plain_dep_marks hra wf cells call
    have hrb : b.recording_deps = false := hr.trans hra
    refine ⟨fun u hu => ?_, .inl ?_⟩
    · simp only [DepMarked, hra, hrb, Bool.false_eq_true, ↓reduceIte] at hu ⊢
      exact mono u hu
    · simp only [DepMarked, hrb, Bool.false_eq_true, ↓reduceIte]
      exact atRoot
  | true =>
    have hrb : b.recording_deps = true := hr.trans hra
    unfold parse.Input.check_dependencies at call
    simp only [hra, ↓reduceIte] at call
    obtain ⟨hit, hhit, call⟩ := bind_eq_ok call
    cases hit with
    | true =>
      cases Result.ok_injective call
      refine ⟨fun _ h => h, .inl ?_⟩
      simpa only [DepMarked, hra, ↓reduceIte] using (deps_ok_iff hhit).mp rfl
    | false =>
      obtain ⟨mono, atRoot⟩ := dep_mono_marks call
      refine ⟨fun u hu => ?_, .inl ?_⟩
      · simp only [DepMarked, hra, hrb, ↓reduceIte] at hu ⊢
        exact mono u hu
      · simp only [DepMarked, hrb, ↓reduceIte]
        exact atRoot

theorem RootMarked.mono {a b : parse.Input} {r : U32} (h : RootMarked a r) (hm : ∀ u, DepMarked a u → DepMarked b u)
    (hx : TermArenasExtend a.t.scope b.t.scope) : RootMarked b r := by
  rcases h with h | ⟨x, hx', hc, hn, hs, hb, hk⟩
  · exact .inl (hm r h)
  · exact .inr ⟨x, hx.cells _ _ hx', hc, hn, hs, hb, hk⟩

/-- `validate_all`'s walk over a recursor's rules (`inductive.rs:988-992`): every rule right-hand side ends marked
or a quiet leaf, and every mark stays. -/
theorem validate_rules_marks {n0 : U32} {iter1 : std.collections.hash.set.IntoIter U32 alloc.alloc.Global}
    {n1 : U32} {decl : alloc.sync.Arc env.Decl} {i i1 i2 i3 : Usize} {rules : alloc.vec.Vec env.Rule} {b : Bool}
    {i4 i5 : U32} {v : alloc.vec.Vec U32} {i6 : U32} {b1 b2 : Bool} {o : Option (alloc.sync.Arc env.Identity)} :
    ∀ (iter : core.slice.iter.Iter env.Rule) (input : parse.Input) res,
      inductive.validate_all_loop0_loop0 iter input n0 iter1 n1 decl i i1 i2 i3 rules b i4 i5 v i6 b1 b2 o =
        Result.ok res → ∀ inp', res = Sum.inl inp' → TermStoreWF input.t.scope → TermCellsDecode input.t.scope →
        DepClosed input →
        DepClosed inp' ∧ inp'.t = input.t ∧ inp'.env = input.env ∧ inp'.views = input.views ∧
        (∀ u, DepMarked input u → DepMarked inp' u) ∧ ∀ r ∈ sliceRest iter, RootMarked inp' r.rhs := by
  partial_induct inductive.validate_all_loop0_loop0
  intro loop ih iter input res h inp' hres hwf hcells hdc
  obtain ⟨⟨o1, iter2⟩, hnext, h1⟩ := bind_eq_ok h
  obtain ⟨ho, hrest⟩ := slice_next_rest hnext
  simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o1 with
  | none =>
    cases Result.ok_injective h1
    cases hres
    have hnil : sliceRest iter = [] := List.head?_eq_none_iff.mp ho.symm
    exact ⟨hdc, rfl, rfl, rfl, fun _ hu => hu, by rw [hnil]; intro r hr; cases hr⟩
  | some rule =>
    simp only at h1
    have hcons : sliceRest iter = rule :: sliceRest iter2 := by
      rw [hrest]; exact (List.cons_head?_tail ho.symm).symm
    obtain ⟨⟨r, input1⟩, hcd, h2⟩ := bind_eq_ok h1
    simp only [Aeneas.Std.uncurry_apply_pair] at h2
    cases r with
    | Err _ =>
      cases Result.ok_injective h2
      cases hres
    | Ok u =>
      cases u
      obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hwf hcells hdc hcd
      obtain ⟨mono1, root1⟩ := dep_marks hwf hcells hdc hcd
      obtain ⟨hdc', ht', he', hv', mono', hall⟩ := ih iter2 input1 res h2 inp' hres (by rw [h1t]; exact hwf) (by rw [h1t]; exact hcells) hdc1
      refine ⟨hdc', ht'.trans h1t, he'.trans h1e, hv'.trans h1v, fun u hu => mono' u (mono1 u hu),
        fun r hr => ?_⟩
      rw [hcons] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact root1.mono mono' (by rw [ht']; exact TermArenasExtend.refl _)
      · exact hall r hr
/-- `inductive::validate_all`'s loop (`inductive.rs:981-1000`): the type of every name it revisits, and every rule
right-hand side of a recursor among them, ends marked or a quiet leaf. -/
theorem validate_all_loop_marks {rows : U32 → Option env.Decl} :
    ∀ (it : std.collections.hash.set.IntoIter U32 alloc.alloc.Global) (inp : parse.Input) res,
      inductive.validate_all_loop0 it inp = Result.ok res → res.1 = .Ok () →
      EnvRows inp.env rows → StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      DepClosed inp →
      (∀ u, DepMarked inp u → DepMarked res.2 u) ∧ TermArenasExtend inp.t.scope res.2.t.scope ∧
      ∀ n ∈ it.remaining, ∀ d, rows n = some d →
        RootMarked res.2 d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked res.2 r.rhs := by
  partial_induct inductive.validate_all_loop0
  intro loop ih it inp res h hok hrows hsok hlw hinst hdc
  obtain ⟨⟨o, it1⟩, hnext, h⟩ := bind_eq_ok h
  unfold std.collections.hash.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next at hnext
  split at hnext
  · rename_i hrem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    exact ⟨fun _ hu => hu, TermArenasExtend.refl _, fun n hn => by simp [hrem] at hn⟩
  rename_i x xs hrem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
  simp only [env.Environment.impl.decls, alloc.sync.Arc.deref, lift, bind_ok] at h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok h
  have hx := hrows.map x
  unfold lookupDeclInMap at hx
  rw [hx] at ho1
  cases Result.ok_injective ho1
  cases hrx : rows x with
  | none =>
    simp only [hrx, core.option.Option.ok_or_else] at h
    unwind h
    cases Result.ok_injective h; cases hok
  | some val =>
  simp only [hrx, core.option.Option.ok_or_else, bind_ok, alloc.sync.Arc.clone] at h
  obtain ⟨⟨r1, input1⟩, hdep, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  cases r1 with
  | Err e => cases Result.ok_injective h; cases hok
  | Ok u =>
  cases u
  obtain ⟨h1t, h1e, h1v, -, hdc1, -, -⟩ := dep_ok hsok.terms.store hsok.cellsDecode hdc hdep
  obtain ⟨mono1, root1⟩ := dep_marks hsok.terms.store hsok.cellsDecode hdc hdep
  dsimp only at h
  obtain ⟨sk, hsk, h⟩ := bind_eq_ok h
  have hskr : ∀ q, sk = Sum.inr q → q.1 ≠ .Ok () := by
    intro q hq
    subst hq
    split at hsk
    · obtain ⟨_, _, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
      · cases Result.ok_injective hsk
        exact (validate_rules_frame _ _ _ hs1).2 _ rfl
    · cases Result.ok_injective hsk
  have hsk' : ∀ p, sk = Sum.inl p → DepClosed p.1 ∧ p.1.t = inp.t ∧ p.1.env = inp.env ∧
      p.1.views = inp.views ∧ p.2 = ⟨xs⟩ ∧ (∀ u, DepMarked input1 u → DepMarked p.1 u) ∧
      ∀ np ni nm nmin rules k ind, val.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
        RootMarked p.1 r.rhs := by
    intro p hp
    subst hp
    split at hsk
    · rename_i i i1 i2 i3 rules b i4 hk
      obtain ⟨it2, hit2, hsk⟩ := bind_eq_ok hsk
      obtain ⟨s1, hs1, hsk⟩ := bind_eq_ok hsk
      split at hsk
      · cases Result.ok_injective hsk
        simp only [SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter, core.slice.Slice.iter]
          at hit2
        cases Result.ok_injective hit2
        obtain ⟨hdc2, ht2, he2, hv2, mono2, hall⟩ :=
          validate_rules_marks _ _ _ hs1 _ rfl (by rw [h1t]; exact hsok.terms.store)
            (by rw [h1t]; exact hsok.cellsDecode) hdc1
        refine ⟨hdc2, ht2.trans h1t, he2.trans h1e, hv2.trans h1v, rfl, mono2,
          fun np ni nm nmin rules' k ind hk' r hr => ?_⟩
        rw [hk] at hk'
        cases hk'
        exact hall r (by simp only [sliceRest, List.drop_zero]; exact hr)
      · cases Result.ok_injective hsk
    · rename_i hne
      cases Result.ok_injective hsk
      exact ⟨hdc1, h1t, h1e, h1v, rfl, fun _ hu => hu,
        fun np ni nm nmin rules k ind hk' => absurd hk' (hne _ _ _ _ _ _ _)⟩
  split at h
  · rename_i p
    obtain ⟨input2, iter2⟩ := p
    obtain ⟨hdc2, ht2, he2, hv2, hiter, mono2, hrules⟩ := hsk' _ rfl
    subst hiter
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    obtain ⟨ctx3, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨r2, t2⟩, hval, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h hval
    cases r2 with
    | Err e => cases Result.ok_injective h; cases hok
    | Ok _ =>
    dsimp only at h
    obtain ⟨hok3, hlw3, hinst3, hxN3, -⟩ :=
      builtinsValidateFrame _ _ _ _ _ _ hval (by rw [ht2]; exact hsok) (by rw [ht2]; exact hlw) (by rw [ht2]; exact hinst)
    have hsok2 : StoreOK input2.t.u.levels input2.t.scope := by rw [ht2]; exact hsok
    have hdc3 : DepClosed { input2 with t := t2 } :=
      DepClosed.grow hdc2 hxN3 (fun n hn => (declared_congr rfl rfl).mpr hn) rfl rfl rfl
    obtain ⟨monoR, xR, hrest⟩ :=
      ih _ _ _ h hok (show EnvRows input2.env rows by rw [he2]; exact hrows) hok3 hlw3 hinst3 hdc3
    have hx' : TermArenasExtend inp.t.scope t2.scope := by rw [← ht2]; exact hxN3
    have monoAll : ∀ u, DepMarked inp u → DepMarked res.2 u := fun u hu => monoR u (mono2 u (mono1 u hu))
    have x1 : TermArenasExtend input1.t.scope res.2.t.scope := by rw [h1t]; exact hx'.trans xR
    have x2 : TermArenasExtend input2.t.scope res.2.t.scope := by rw [ht2]; exact hx'.trans xR
    refine ⟨monoAll, hx'.trans xR, ?_⟩
    intro n hn d hd
    simp only [hrem, List.mem_cons] at hn
    rcases hn with rfl | hn
    · rw [hrx] at hd
      cases hd
      exact ⟨root1.mono (fun u hu => monoR u (mono2 u hu)) x1,
        fun np ni nm nmin rules k ind hk r hr => (hrules np ni nm nmin rules k ind hk r hr).mono monoR x2⟩
    · exact hrest n hn d hd
  · cases Result.ok_injective h
    exact absurd hok (hskr _ rfl)

/-- `inductive::validate_all` (`inductive.rs:981-1000`): the type of every name of `used`, and every rule right-hand
side of a recursor among them, ends marked or a quiet leaf, and every mark stays. -/
theorem validate_all_marks {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    (h : inductive.validate_all inp used = Result.ok (.Ok (), inp')) (hrows : EnvRows inp.env rows)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (hdc : DepClosed inp) :
    (∀ u, DepMarked inp u → DepMarked inp' u) ∧ TermArenasExtend inp.t.scope inp'.t.scope ∧
      ∀ n, SetMem used n → ∀ d, rows n = some d → RootMarked inp' d.ty ∧
        ∀ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind → ∀ r ∈ rules.val,
          RootMarked inp' r.rhs := by
  unfold inductive.validate_all
    std.collections.hash.set.HashSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter at h
  simp only [bind_ok] at h
  obtain ⟨mono, hx, hall⟩ := validate_all_loop_marks _ _ _ h rfl hrows hok hlw hinst hdc
  exact ⟨mono, hx, fun n hn => hall n ((KernelModel.setOrder_perm used).mem_iff.mpr hn)⟩

end Layered.Check
