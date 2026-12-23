import Layered.Check.QuotientDeclare
import Layered.Check.KnownResolutions

/-!
# Keeping the Environment Invariant

`EnvOK` survives interning names, growing the term store, and installing a quotient primitive that
is closed, safe and named.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem resolve_live_get (ev : env.Environment) (ctx : synthetic.Context) (text : Str)
    (hl : ctx.live = true) :
    synthetic.resolve ev ctx text = (do let o ← nameGet ev text; Result.ok o) := by
  obtain ⟨r, hr⟩ := position_ok text
  unfold synthetic.resolve
  rw [hr, bind_ok]
  simp only [hl, ↓reduceIte, env.Environment.impl.name_map, bind_ok, core.option.OptionShared0T.copied]
  rfl

theorem resolve_dead (ev ev' : env.Environment) (ctx : synthetic.Context) (text : Str)
    (hl : ctx.live = false) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  unfold synthetic.resolve
  simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- After interning, a name resolves as before or to a name past the earlier arena. -/
theorem resolve_grow {ev ev' : env.Environment} {ctx : synthetic.Context} {text : Str} {n : U32}
    (hg : NamesGrow ev ev') (hb : arenaLen ev'.names ≤ Usize.max) (h : synthetic.resolve ev' ctx text = Result.ok (some n)) :
    synthetic.resolve ev ctx text = Result.ok (some n) ∨ arenaLen ev.names ≤ n.val := by
  cases hl : ctx.live
  · rw [resolve_dead ev ev' ctx text hl] at h; exact .inl h
  · rw [resolve_live_get ev' ctx text hl] at h
    rw [resolve_live_get ev ctx text hl]
    rcases hg.2 hb text with e | ⟨n', e, hn'⟩
    · rw [e] at h; exact .inl h
    · rw [e, bind_ok] at h
      cases Result.ok_injective h
      exact .inr hn'

variable {t : term.Terms} {ev ev' : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl}

/-- Interning names, which keeps the rows, only adds names and cells, and maps each new answer to
its own cell, keeps the environment invariant. -/
theorem EnvOK.intern (hE : EnvOK t ev ctx rows) (hk : DeclsKept ev ev') (hg : NamesGrow ev ev')
    (hkeep : NamesKeep ev ev') (hc : NewCells ev ev')
    (hmf : ev'.name_map.flat = ev.name_map.flat) : EnvOK t ev' ctx rows where
  table := hE.table.kept hk
  tyClosed := hE.tyClosed
  valueClosed := hE.valueClosed
  rhsClosed := hE.rhsClosed
  resLevel := hE.resLevel
  ctorFields := hE.ctorFields
  reservedSafe m d text hd hc' ht := by
    obtain ⟨-, hx⟩ := hkeep hE.namesWF
    obtain ⟨x, hx0⟩ := arenaCell_of_lt hE.namesWF (hE.rowsNamed m d hd)
    obtain rfl := Option.some.inj (hc'.symm.trans (hx _ _ hx0))
    exact hE.reservedSafe m d text hd hx0 ht
  reservedNamed text m ht hr := by
    obtain ⟨-, hx⟩ := hkeep hE.namesWF
    cases hl : ctx.live
    · rw [resolve_dead ev ev' ctx text hl] at hr
      exact hx _ _ (hE.reservedNamed text m ht hr)
    · by_cases hold : nameGet ev text = Result.ok (some m)
      · have hr0 : synthetic.resolve ev ctx text = Result.ok (some m) := by
          rw [resolve_live_get ev ctx text hl, hold, bind_ok]
        exact hx _ _ (hE.reservedNamed text m ht hr0)
      · rw [resolve_live_get ev' ctx text hl] at hr
        obtain ⟨o, ho, hr⟩ := bind_eq_ok hr
        cases Result.ok_injective hr
        exact hc hE.namesWF text m ho hold
  rowsNamed m d hd := Nat.lt_of_lt_of_le (hE.rowsNamed m d hd) hg.1
  namesWF := (hkeep hE.namesWF).1
  declsFlat := by rw [hk.1]; exact hE.declsFlat
  nameMapFlat := fun fm hfm => hE.nameMapFlat fm (hmf ▸ hfm)
  quotKind := hE.quotKind

/-- Interning a name keeps the environment invariant. -/
theorem EnvOK.name (hE : EnvOK t ev ctx rows) {s : Str} {n : U32}
    (h : env.Environment.name ev s = Result.ok (n, ev')) : EnvOK t ev' ctx rows :=
  hE.intern (name_kept h) (name_grow h) (name_keep h) (name_cells h) (name_map_flat h)

/-- A larger term store keeps the environment invariant. -/
theorem EnvOK.grow {t' : term.Terms} (hE : EnvOK t ev ctx rows)
    (hn : TermArenasExtend t.scope t'.scope) (hlw : ArenaWF t.u.levels)
    (hlw' : ArenaWF t'.u.levels) (hl : ArenaExtends t.u.levels t'.u.levels) :
    EnvOK t' ev ctx rows where
  table := hE.table
  tyClosed n d hd := by
    obtain ⟨raw, hr, h0⟩ := hE.tyClosed n d hd
    exact ⟨raw, hr.mono hn.cells, h0⟩
  valueClosed n d val hints hd hk := (hE.valueClosed n d val hints hd hk).mono hn.cells
  rhsClosed n d np ni nm nmin rules k ind r hd hk hm := by
    obtain ⟨raw, hr, h0⟩ := hE.rhsClosed n d np ni nm nmin rules k ind r hd hk hm
    exact ⟨raw, hr.mono hn.cells, h0⟩
  resLevel n d np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hd hk :=
    Nat.lt_of_lt_of_le
      (hE.resLevel n d np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hd hk)
      (arenaLen_le_of_extends hlw hlw' hl)
  ctorFields := hE.ctorFields
  reservedSafe := hE.reservedSafe
  reservedNamed := hE.reservedNamed
  rowsNamed := hE.rowsNamed
  namesWF := hE.namesWF
  declsFlat := hE.declsFlat
  nameMapFlat := hE.nameMapFlat
  quotKind := hE.quotKind

/-- The per-row content of the environment invariant for a row `d` about to be installed in `ev`:
its terms are closed, its result level and field count are in range, it is safe when its name is
reserved, and its name is in the arena. -/
def RowOK (t : term.Terms) (ev : env.Environment) (d : env.Decl) : Prop :=
  TermClosed t d.ty ∧
  (∀ val hints, d.kind = .Definition val hints → ValueClosed t val) ∧
  (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
    r ∈ rules.val → TermClosed t r.rhs) ∧
  (∀ np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge,
    d.kind = .Inductive np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge →
    res.val < arenaLen t.u.levels) ∧
  (∀ parent cparams fields, d.kind = .Constructor parent cparams fields → fields.val ≤ 2 ^ 32) ∧
  (∀ text, arenaCell ev.names d.name.val = some text → text ∈ reservedTexts →
    d.unsafe_ = false ∧ d.«partial» = false) ∧
  d.name.val < arenaLen ev.names ∧
  (∀ q, d.kind = .Quot q → ∃ x, StdModel.strOfString q = Result.ok x)

/-- Installing an admissible row keeps the environment invariant. -/
theorem EnvOK.insert (hE : EnvOK t ev ctx rows) {d : env.Decl}
    (h : env.Environment.insert ev d = Result.ok (.Ok (), ev')) (hrow : RowOK t ev d) :
    EnvOK t ev' ctx (Function.update rows d.name (some d)) := by
  obtain ⟨hty, hval, hrhs, hres, hfields, hsafe, hnamed, hquot⟩ := hrow
  obtain ⟨hnone, htab, hnames, hmap, -, -⟩ := env_insert_rows hE.table h
  have hres' : ∀ text, synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
    intro text
    unfold synthetic.resolve
    simp only [env.Environment.impl.name_map, hmap]
  have row : ∀ n d', Function.update rows d.name (some d) n = some d' →
      (n = d.name ∧ d' = d) ∨ rows n = some d' := by
    intro n d' hn
    by_cases e : n = d.name
    · subst e; simp at hn; exact .inl ⟨rfl, hn.symm⟩
    · rw [Function.update_of_ne e] at hn; exact .inr hn
  refine ⟨htab, fun n d' hn => ?_, fun n d' val hints hn hk' => ?_,
    fun n d' np ni nm nmin rules k' ind r hn hk' hm => ?_,
    fun n d' np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hn hk' => ?_, fun n d' parent cparams fields hn hk' => ?_,
    fun n d' text hn hc ht => ?_, fun text n ht hr => ?_, fun n d' hn => ?_, hnames ▸ hE.namesWF,
    fun fm hfm => hE.declsFlat fm (env_insert_decls_flat_ok h ▸ hfm), hmap ▸ hE.nameMapFlat,
    fun n d' q hn hk' => ?_⟩
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hty
    · exact hE.tyClosed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hval val hints hk'
    · exact hE.valueClosed n d' val hints e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hrhs np ni nm nmin rules k' ind r hk' hm
    · exact hE.rhsClosed n d' np ni nm nmin rules k' ind r e hk' hm
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hres np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge hk'
    · exact hE.resLevel n d' np ni ctors rec nst all res idx isImp isK hasProj hasEta hasLarge e hk'
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hfields parent cparams fields hk'
    · exact hE.ctorFields n d' parent cparams fields e hk'
  · rw [hnames] at hc
    rcases row n d' hn with ⟨rfl, rfl⟩ | e
    · exact hsafe text hc ht
    · exact hE.reservedSafe n d' text e hc ht
  · rw [hres'] at hr
    rw [hnames]
    exact hE.reservedNamed text n ht hr
  · rw [hnames]
    rcases row n d' hn with ⟨rfl, -⟩ | e
    · exact hnamed
    · exact hE.rowsNamed n d' e
  · rcases row n d' hn with ⟨-, rfl⟩ | e
    · exact hquot q hk'
    · exact hE.quotKind n d' q e hk'

/-- Installing a closed, safe quotient primitive under a name of the arena keeps the environment
invariant. -/
theorem EnvOK.insert_quot (hE : EnvOK t ev ctx rows) {d : env.Decl} {k : String}
    (h : env.Environment.insert ev d = Result.ok (.Ok (), ev')) (hk : d.kind = .Quot k)
    (hty : TermClosed t d.ty) (hsafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hnamed : d.name.val < arenaLen ev.names) (hks : ∃ x, StdModel.strOfString k = Result.ok x) :
    EnvOK t ev' ctx (Function.update rows d.name (some d)) :=
  hE.insert h ⟨hty, (fun _ _ e => by rw [hk] at e; cases e), (fun _ _ _ _ _ _ _ _ e => by rw [hk] at e; cases e),
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ e => by rw [hk] at e; cases e), (fun _ _ _ e => by rw [hk] at e; cases e),
    (fun _ _ _ => hsafe), hnamed, fun q e => by rw [hk] at e; cases e; exact hks⟩

/-- An admissible row stays admissible after another row is installed. -/
theorem RowOK.insert {d d0 : env.Decl} (hrow : RowOK t ev d) (hE : EnvRows ev rows)
    (h : env.Environment.insert ev d0 = Result.ok (.Ok (), ev')) : RowOK t ev' d := by
  obtain ⟨-, -, hnames, -, -, -⟩ := env_insert_rows hE h
  obtain ⟨h1, h2, h3, h4, h5, hsafe, hnamed, hquot⟩ := hrow
  exact ⟨h1, h2, h3, h4, h5, fun text hc ht => hsafe text (by rw [← hnames]; exact hc) ht,
    by rw [hnames]; exact hnamed, hquot⟩

theorem eq_ok_of_wp {α : Type} {r : Result α} {a : α}
    (h : r ⦃ fun x => a = x ⦄) : r = Result.ok a := by
  cases r with
  | ret x =>
    have hx : a = x := (WP.spec_ok _).mp h
    subst hx; rfl
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem vec_clone_ok {α : Type} {inst : core.clone.Clone α} (hcl : ∀ x : α, inst.clone x = Result.ok x)
    (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone inst v = Result.ok v := by
  have hsp := Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x)
  have hs : Slice.clone inst.clone v.slice = Result.ok v.slice := eq_ok_of_wp hsp
  unfold alloc.vec.CloneVec.clone
  rw [hs]
  simp

theorem decl_clone_eq {d d' : env.Decl} (h : env.Decl.Insts.CoreCloneClone.clone d = Result.ok d') : d' = d := by
  have hvec : ∀ {α : Type} {inst : core.clone.Clone α}, (∀ x : α, inst.clone x = Result.ok x) →
      ∀ (v : alloc.vec.Vec α), alloc.vec.CloneVec.clone inst v = Result.ok v := by
    intro α inst hcl v
    have hsp := Slice.clone_spec (s := v.slice) (clone := inst.clone) (fun x _ => hcl x)
    have hs : Slice.clone inst.clone v.slice = Result.ok v.slice := eq_ok_of_wp hsp
    unfold alloc.vec.CloneVec.clone
    rw [hs]
    simp
  have hu32 : ∀ v : alloc.vec.Vec U32, alloc.vec.CloneVec.clone core.clone.CloneU32 v = Result.ok v :=
    hvec (fun _ => rfl)
  have hrule : ∀ v : alloc.vec.Vec env.Rule, alloc.vec.CloneVec.clone env.Rule.Insts.CoreCloneClone v = Result.ok v :=
    hvec (fun r => by cases r; simp [env.Rule.Insts.CoreCloneClone.clone, lift])
  have hkind : ∀ k : env.Kind, env.Kind.Insts.CoreCloneClone.clone k = Result.ok k := by
    intro k
    cases k with
    | Definition a hints =>
      cases hints <;> simp [env.Kind.Insts.CoreCloneClone.clone, env.Hints.Insts.CoreCloneClone.clone, lift]
    | Inductive a b c e f g i j l m n o p => simp [env.Kind.Insts.CoreCloneClone.clone, hu32, lift]
    | Recursor a b c e f g i => simp [env.Kind.Insts.CoreCloneClone.clone, hrule, lift]
    | _ => simp [env.Kind.Insts.CoreCloneClone.clone, alloc.string.String.Insts.CoreCloneClone.clone, lift]
  unfold env.Decl.Insts.CoreCloneClone.clone at h
  simp only [lift, bind_ok, hu32, hkind] at h
  cases d with
  | mk nm ps ty kd uns par ident =>
    cases ident <;>
    · simp [core.option.Option.Insts.CoreCloneClone.clone] at h
      cases h; rfl

/-- `inductive::declare` (`inductive.rs:3014-3019`) installs its rows in order; admissible rows keep
the environment invariant. -/
theorem declare_loop_envOK :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp : parse.Input) (res : core.result.Result Unit
      (error_ast.Error error.Diagnostic) × parse.Input),
      inductive.declare_loop iter inp = Result.ok res → res.1 = .Ok () →
      ∀ rows, EnvOK t inp.env ctx rows → (∀ d ∈ iter.slice.val.drop iter.i, RowOK t inp.env d) →
        EnvOK t res.2.env ctx ((iter.slice.val.drop iter.i).foldl
          (fun r d => Function.update r d.name (some d)) rows) := by
  partial_induct inductive.declare_loop
  intro loop ih iter inp res h hok rows hE hrows
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  unfold core.slice.iter.IteratorSliceIter.next at hnext
  split at hnext
  next hlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    have hlt' : iter.i < iter.slice.val.length := by simpa [Slice.len] using hlt
    have hdrop : iter.slice.val.drop iter.i =
        iter.slice.val[iter.i] :: iter.slice.val.drop (iter.i + 1) :=
      (List.cons_getElem_drop_succ (h := hlt')).symm
    obtain ⟨d1, hd1, h⟩ := bind_eq_ok h
    have := decl_clone_eq hd1
    subst this
    obtain ⟨⟨r, input1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases Result.ok_injective h; cases hok
    | Ok _ =>
      have hins' := insert_decl_env hins
      have hrow := hrows _ (by rw [hdrop]; exact .head _)
      have hE' := hE.insert hins' hrow
      rw [hdrop, List.foldl_cons]
      refine ih _ input1 res h hok _ hE' (fun d hd => ?_)
      exact (hrows d (by rw [hdrop]; exact .tail _ hd)).insert hE.table hins'
  next hnlt =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnext)
    cases Result.ok_injective h
    have hge : iter.slice.val.length ≤ iter.i := by
      have : ¬ iter.i < iter.slice.val.length := by simpa [Slice.len] using hnlt
      omega
    simp [List.drop_eq_nil_of_le hge]
    exact hE

/-- Taking the term store out of its slot yields it. -/
theorem take_terms {t t' d : term.Terms}
    (h : core.mem.take term.Terms.Insts.CoreDefaultDefault t = Result.ok (t', d)) : t' = t := by
  unfold core.mem.take at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- Taking the checking store out of its slot yields it. -/
theorem take_store {s s' d : nbe.Store}
    (h : core.mem.take nbe.Store.Insts.CoreDefaultDefault s = Result.ok (s', d)) : s' = s := by
  unfold core.mem.take at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  exact (Prod.mk.inj (Result.ok_injective h)).1.symm

/-- Resolution reads the environment only through its name map. -/
theorem resolve_congr {ev ev' : env.Environment} (hget : ∀ q, nameGet ev' q = nameGet ev q)
    (ctx : synthetic.Context) (text : Str) : synthetic.resolve ev' ctx text = synthetic.resolve ev ctx text := by
  cases hl : ctx.live
  · exact resolve_dead ev ev' ctx text hl
  · rw [resolve_live_get ev' ctx text hl, resolve_live_get ev ctx text hl, hget]

/-- Resolution keeps every name it finds over a name map that keeps its entries. -/
theorem resolve_keep {ev ev' : env.Environment} (hget : ∀ q a, nameGet ev q = Result.ok (some a) → nameGet ev' q = Result.ok (some a))
    (ctx : synthetic.Context) (text : Str) (m : U32) (h : synthetic.resolve ev ctx text = Result.ok (some m)) :
    synthetic.resolve ev' ctx text = Result.ok (some m) := by
  cases hl : ctx.live
  · rw [resolve_dead ev ev' ctx text hl]; exact h
  · rw [resolve_live_get ev ctx text hl] at h
    rw [resolve_live_get ev' ctx text hl]
    obtain ⟨o, ho, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rw [hget _ _ ho, bind_ok]

theorem arenaExtends_of_cells {α : Type} [Leap.EndStatement.ArenaRecord α] {a b : verified_arena.Arena α} (hc : ∀ k, arenaCell b k = arenaCell a k) :
    ArenaExtends a b := fun i _ h => (hc i).trans h

end Layered.Check
