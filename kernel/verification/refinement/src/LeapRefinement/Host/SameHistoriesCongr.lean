module

public import LeapRefinement.Host.SameHistories
public import LeapRefinement.Host.BodyComposition
public import LeapRefinement.Host.BodyExpand

/-! Proof rules for `Body.SameHistories`. A body's silent steps are deterministic, so what it shows after an event list
is fixed from any frame on the way. Two bodies admit the same histories when a relation of their frames, holding at
the entries, matches each frame's next step in both directions (`Body.Simulation`): a silent step by silent steps of
the other body to a related frame, any other step by silent steps to a frame showing the same, with related
resumptions. From it: equivalence, a lockstep frame map (`Body.SameHistories.of_map`), and `Body.bind` congruence. -/

@[expose] public section

namespace Leap.Host.Occurrence

variable {α β : Type}

/-! ### Observable steps -/

theorem Next.shown_translate {F G : Type} (φ : F → G) (x : Next Generated.signature F α) :
    (x.translate φ Next.done).shown = x.shown := by
  cases x <;> rfl

/-- What a first part shows inside a bind: its finish is the bind's silent step into the continuation. -/
def Shown.inFirst : Option (Shown α) → Option (Shown β)
  | some (.read k a) => some (.read k a)
  | some (.fail e) => some (.fail e)
  | some .diverge => some .diverge
  | some (.unwind e) => some (.unwind e)
  | some (.abort e) => some (.abort e)
  | some .silent => some .silent
  | some (.done _) => none
  | none => none

theorem Next.shown_translate_first {F G : Type} (φ : F → G) (ψ : α → G) (x : Next Generated.signature F α) :
    (x.translate (β := β) φ (fun v => .reduce (ψ v))).shown = Shown.inFirst x.shown := by
  cases x <;> rfl

theorem Next.shown_ne_silent {F : Type} (x : Next Generated.signature F α) : x.shown ≠ some .silent := by
  cases x <;> simp [Next.shown]

theorem Next.eq_done_of_shown {F : Type} {x : Next Generated.signature F α} {v : α}
    (h : x.shown = some (.done v)) : x = .done v := by
  cases x with
  | done w => simp only [Next.shown, Option.some.injEq, Shown.done.injEq] at h; rw [h]
  | _ => simp [Next.shown] at h

theorem Next.translate_eq_read {F G : Type} {φ : F → G} {x : Next Generated.signature F α}
    {k : Generated.signature.Site} {a : Generated.signature.Arg k} {res : Generated.signature.Reply k → G}
    (h : x.translate φ Next.done = .read k a res) : ∃ res₀, x = .read k a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | read k' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

theorem Next.translate_first_eq_read {F G : Type} {φ : F → G} {ψ : α → G} {x : Next Generated.signature F α}
    {k : Generated.signature.Site} {a : Generated.signature.Arg k} {res : Generated.signature.Reply k → G}
    (h : x.translate (β := β) φ (fun v => .reduce (ψ v)) = .read k a res) :
    ∃ res₀, x = .read k a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | read k' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

theorem Next.translate_eq_reduce {F G : Type} {φ : F → G} {x : Next Generated.signature F α} {y : G}
    (h : x.translate φ Next.done = .reduce y) : ∃ x₀, x = .reduce x₀ ∧ y = φ x₀ := by
  cases x with
  | reduce x₀ => cases h; exact ⟨x₀, rfl, rfl⟩
  | _ => cases h

theorem Next.translate_first_eq_reduce {F G : Type} {φ : F → G} {ψ : α → G} {x : Next Generated.signature F α}
    {y : G} (h : x.translate (β := β) φ (fun v => .reduce (ψ v)) = .reduce y) :
    (∃ x₀, x = .reduce x₀ ∧ y = φ x₀) ∨ (∃ v, x = .done v ∧ y = ψ v) := by
  cases x with
  | reduce x₀ => cases h; exact .inl ⟨x₀, rfl, rfl⟩
  | done v => cases h; exact .inr ⟨v, rfl, rfl⟩
  | _ => cases h

/-! ### Silent runs -/

section Silent

variable {b : Body Generated.signature α}

theorem Body.ReducesN.trans {m : Nat} {f g : b.Frame} (h₁ : Body.ReducesN b m f g) :
    ∀ {n : Nat} {h : b.Frame}, Body.ReducesN b n g h → Body.ReducesN b (n + m) f h := by
  induction h₁ with
  | refl => exact fun h₂ => h₂
  | step hf _ ih => exact fun h₂ => .step hf (ih h₂)

theorem Body.ReducesN.succ_inv {n : Nat} {f h : b.Frame} (r : Body.ReducesN b (n + 1) f h) :
    ∃ g, b.next f = .reduce g ∧ Body.ReducesN b n g h := by
  cases r with
  | step hf rest => exact ⟨_, hf, rest⟩

theorem Body.ReducesN.zero_inv {f h : b.Frame} (r : Body.ReducesN b 0 f h) : f = h := by
  cases r
  rfl

theorem Body.ReducesN.take {k : Nat} {f h : b.Frame} (r : Body.ReducesN b k f h) :
    ∀ {n : Nat}, n ≤ k → ∃ g, Body.ReducesN b n f g := by
  intro n
  induction n generalizing k f with
  | zero => exact fun _ => ⟨f, .refl f⟩
  | succ n ih =>
    intro hn
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨g, hf, rest⟩ := r.succ_inv
    obtain ⟨g', hg'⟩ := ih rest (by omega)
    exact ⟨g', .step hf hg'⟩

/-- A silent run stops at the first frame whose next step is not silent: no silent run from the same frame is
longer, and each shorter one leads there. -/
theorem Body.ReducesN.le_of_settled {m : Nat} {f h : b.Frame} (hh : Body.ReducesN b m f h) :
    ∀ {n : Nat} {g : b.Frame}, Body.ReducesN b n f g → (b.next g).shown ≠ none →
      m ≤ n ∧ Body.ReducesN b (n - m) h g := by
  induction hh with
  | refl => exact fun hg _ => ⟨Nat.zero_le _, by simpa using hg⟩
  | step hf _ ih =>
    intro n g hg hs
    cases n with
    | zero =>
      have := hg.zero_inv
      subst this
      simp [hf, Next.shown] at hs
    | succ n =>
      obtain ⟨g₁, hg₁, hgr⟩ := hg.succ_inv
      rw [hf] at hg₁
      cases hg₁
      obtain ⟨hle, hr⟩ := ih hgr hs
      exact ⟨by omega, by rw [Nat.add_sub_add_right]; exact hr⟩

theorem Body.ReducesN.settled_unique {m n : Nat} {f g h : b.Frame} (hg : Body.ReducesN b n f g)
    (hgs : (b.next g).shown ≠ none) (hh : Body.ReducesN b m f h) (hhs : (b.next h).shown ≠ none) : h = g := by
  obtain ⟨-, hr⟩ := hh.le_of_settled hg hgs
  cases hnm : n - m with
  | zero => rw [hnm] at hr; exact hr.zero_inv
  | succ k =>
    rw [hnm] at hr
    obtain ⟨_, hf, -⟩ := hr.succ_inv
    simp [hf, Next.shown] at hhs

theorem Body.settled_or_silent (f : b.Frame) :
    (∃ n g, Body.ReducesN b n f g ∧ (b.next g).shown ≠ none) ∨ ∀ n, ∃ g, Body.ReducesN b n f g := by
  classical
  by_cases hall : ∀ n, ∃ g, Body.ReducesN b n f g
  · exact .inr hall
  · left
    push Not at hall
    obtain ⟨n, hn⟩ := hall
    by_contra hno
    push Not at hno
    have hext : ∀ m, ∃ g, Body.ReducesN b m f g := by
      intro m
      induction m with
      | zero => exact ⟨f, .refl f⟩
      | succ m ih =>
        obtain ⟨g, hg⟩ := ih
        have hs := hno m g hg
        cases hnx : b.next g with
        | reduce g' => exact ⟨g', hg.snoc hnx⟩
        | _ => simp [hnx, Next.shown] at hs
    obtain ⟨g, hg⟩ := hext n
    exact hn g hg

theorem Body.not_silent_of_settled {n : Nat} {f g : b.Frame} (hg : Body.ReducesN b n f g)
    (hs : (b.next g).shown ≠ none) (hsil : ∀ m, ∃ h, Body.ReducesN b m f h) : False := by
  obtain ⟨h, hh⟩ := hsil (n + 1)
  have := (hh.le_of_settled hg hs).1
  omega

/-! ### Inverting prefixes -/

theorem BodyPrefix.nil_inv {f g : b.Frame} (h : BodyPrefix b (.running f) [] (.running g)) :
    ∃ n, Body.ReducesN b n f g := by
  have key : ∀ {i xs j}, BodyPrefix b i xs j → ∀ {f : b.Frame}, i = .running f → xs = [] → j = .running g →
      ∃ n, Body.ReducesN b n f g := by
    intro i xs j h
    induction h with
    | stop => intro f hi _ hj; subst hi; cases hj; exact ⟨0, .refl _⟩
    | reduce atBind _ ih =>
      intro f hi hx hj
      cases hi
      obtain ⟨n, hn⟩ := ih rfl hx hj
      exact ⟨n + 1, .step atBind hn⟩
    | enter => intro _ _ hx; cases hx
    | leave => intro _ hi; cases hi
  exact key h rfl rfl rfl

theorem BodyPrefix.running_cons_inv {f g : b.Frame} {e : BindEvent} {evs : List BindEvent}
    (h : BodyPrefix b (.running f) (e :: evs) (.running g)) :
    ∃ n h' k a res t v rest, Body.ReducesN b n f h' ∧ b.next h' = .read k a res ∧ e = .enter t k a ∧
      evs = .leave ⟨k, a, v, t⟩ :: rest ∧ BodyPrefix b (.running (res v)) rest (.running g) := by
  have key : ∀ {i xs j}, BodyPrefix b i xs j → ∀ {f : b.Frame}, i = .running f → xs = e :: evs →
      j = .running g →
      ∃ n h' k a res t v rest, Body.ReducesN b n f h' ∧ b.next h' = .read k a res ∧ e = .enter t k a ∧
        evs = .leave ⟨k, a, v, t⟩ :: rest ∧ BodyPrefix b (.running (res v)) rest (.running g) := by
    intro i xs j h
    induction h with
    | stop => intro _ _ hx; cases hx
    | reduce atBind _ ih =>
      intro f hi hx hj
      cases hi
      obtain ⟨n, h', k, a, res, t, v, rest, hn, hr, he, hev, hp⟩ := ih rfl hx hj
      exact ⟨n + 1, h', k, a, res, t, v, rest, .step atBind hn, hr, he, hev, hp⟩
    | enter atBind tail _ =>
      intro f hi hx hj
      cases hi
      cases hx
      subst hj
      cases tail with
      | leave atBind' tail' =>
        rw [atBind] at atBind'
        cases atBind'
        exact ⟨0, _, _, _, _, _, _, _, .refl _, atBind, rfl, rfl, tail'⟩
    | leave => intro _ hi; cases hi
  exact key h rfl rfl rfl

theorem BodyPrefix.reduce_inv {f f₁ : b.Frame} {evs : List BindEvent} {j : CursorState b.Frame}
    (hf : b.next f = .reduce f₁) (hp : BodyPrefix b (.running f) evs j) :
    (evs = [] ∧ j = .running f) ∨ BodyPrefix b (.running f₁) evs j := by
  cases hp with
  | stop => exact .inl ⟨rfl, rfl⟩
  | reduce atBind tail => rw [hf] at atBind; cases atBind; exact .inr tail
  | enter atBind => rw [hf] at atBind; cases atBind

end Silent

/-! ### What a body shows from a frame -/

/-- From frame `f`, after the event list `evs`, `b` next does `o`. -/
def Body.ShowsFrom (b : Body Generated.signature α) (f : b.Frame) (evs : List BindEvent) (o : Shown α) : Prop :=
  ∃ g, BodyPrefix b (.running f) evs (.running g) ∧
    ((∃ n h, Body.ReducesN b n g h ∧ (b.next h).shown = some o) ∨
     (o = .silent ∧ ∀ n, ∃ h, Body.ReducesN b n g h))

/-- Two frames of two bodies show the same after every event list. -/
def Body.FrameSame (b b' : Body Generated.signature α) (f : b.Frame) (f' : b'.Frame) : Prop :=
  ∀ evs o, b.ShowsFrom f evs o ↔ b'.ShowsFrom f' evs o

section ShowsFrom

variable {b : Body Generated.signature α}

theorem Body.ShowsFrom.reduce_iff {f f₁ : b.Frame} {evs : List BindEvent} {o : Shown α}
    (hf : b.next f = .reduce f₁) : b.ShowsFrom f evs o ↔ b.ShowsFrom f₁ evs o := by
  constructor
  · rintro ⟨g, hp, hs⟩
    rcases hp.reduce_inv hf with ⟨rfl, he⟩ | hp'
    · cases he
      rcases hs with ⟨n, h, hn, hsh⟩ | ⟨ho, hsil⟩
      · cases n with
        | zero =>
          have := hn.zero_inv
          subst this
          simp [hf, Next.shown] at hsh
        | succ n =>
          obtain ⟨f₂, hf₂, hn'⟩ := hn.succ_inv
          rw [hf] at hf₂
          cases hf₂
          exact ⟨f₁, .stop _, .inl ⟨n, h, hn', hsh⟩⟩
      · refine ⟨f₁, .stop _, .inr ⟨ho, fun n => ?_⟩⟩
        obtain ⟨h, hh⟩ := hsil (n + 1)
        obtain ⟨f₂, hf₂, hn'⟩ := hh.succ_inv
        rw [hf] at hf₂
        cases hf₂
        exact ⟨h, hn'⟩
    · exact ⟨g, hp', hs⟩
  · rintro ⟨g, hp, hs⟩
    exact ⟨g, .reduce hf hp, hs⟩

theorem Body.ShowsFrom.read_iff {n : Nat} {f g : b.Frame} {k : Generated.signature.Site}
    {a : Generated.signature.Arg k} {res : Generated.signature.Reply k → b.Frame} {t : Nat}
    {v : Generated.signature.Reply k} {ys : List BindEvent} {o : Shown α}
    (hn : Body.ReducesN b n f g) (hr : b.next g = .read k a res) :
    b.ShowsFrom f (.enter t k a :: .leave ⟨k, a, v, t⟩ :: ys) o ↔ b.ShowsFrom (res v) ys o := by
  constructor
  · rintro ⟨g₂, hp, hs⟩
    obtain ⟨n₁, h₁, k₁, a₁, res₁, t₁, v₁, rest, hn₁, hr₁, he, hev, hp'⟩ := hp.running_cons_inv
    have := hn.settled_unique (by simp [hr, Next.shown]) hn₁ (by simp [hr₁, Next.shown])
    subst this
    rw [hr] at hr₁
    cases hr₁
    cases he
    cases hev
    exact ⟨g₂, hp', hs⟩
  · rintro ⟨g₂, hp, hs⟩
    exact ⟨g₂, hn.toPrefix.append (.enter hr (.leave hr hp)), hs⟩

end ShowsFrom

theorem Body.FrameSame.symm {b b' : Body Generated.signature α} {f : b.Frame} {f' : b'.Frame}
    (h : Body.FrameSame b b' f f') : Body.FrameSame b' b f' f :=
  fun evs o => (h evs o).symm

/-! ### Simulations -/

/-- A relation of frames that matches each step of `b` by steps of `b'`: a silent step by silent steps to a related
frame, any other step by silent steps to a frame showing the same, whose resumptions after each reply are related. -/
structure Body.Simulation (b b' : Body Generated.signature α) (R : b.Frame → b'.Frame → Prop) : Prop where
  silent : ∀ {f f' f₁}, R f f' → b.next f = .reduce f₁ → ∃ n f₁', Body.ReducesN b' n f' f₁' ∧ R f₁ f₁'
  shown : ∀ {f f'}, R f f' → (b.next f).shown ≠ none → ∃ n g', Body.ReducesN b' n f' g' ∧
    (b'.next g').shown = (b.next f).shown ∧
    ∀ k a res res', b.next f = .read k a res → b'.next g' = .read k a res' → ∀ v, R (res v) (res' v)

section Simulation

variable {b b' : Body Generated.signature α} {R : b.Frame → b'.Frame → Prop}

theorem Body.Simulation.of_iff {R' : b.Frame → b'.Frame → Prop} (S : Body.Simulation b b' R)
    (h : ∀ f f', R' f f' ↔ R f f') : Body.Simulation b b' R' where
  silent := fun hR hf => by
    obtain ⟨n, f₁', hn, hR₁⟩ := S.silent ((h _ _).1 hR) hf
    exact ⟨n, f₁', hn, (h _ _).2 hR₁⟩
  shown := fun hR hs => by
    obtain ⟨n, g', hn, hsh, hres⟩ := S.shown ((h _ _).1 hR) hs
    exact ⟨n, g', hn, hsh, fun k a res res' h1 h2 v => (h _ _).2 (hres k a res res' h1 h2 v)⟩

theorem Body.Simulation.settle (S : Body.Simulation b b' R) {n : Nat} {f g : b.Frame}
    (hg : Body.ReducesN b n f g) : ∀ {f' : b'.Frame}, R f f' → (b.next g).shown ≠ none →
      ∃ n' g', Body.ReducesN b' n' f' g' ∧ (b'.next g').shown = (b.next g).shown ∧
        ∀ k a res res', b.next g = .read k a res → b'.next g' = .read k a res' → ∀ v, R (res v) (res' v) := by
  induction hg with
  | refl => exact fun hR hs => S.shown hR hs
  | step hf _ ih =>
    intro f' hR hs
    obtain ⟨m, f₁', hm, hR₁⟩ := S.silent hR hf
    obtain ⟨n', g', hn', hsh, hres⟩ := ih hR₁ hs
    exact ⟨n' + m, g', hm.trans hn', hsh, hres⟩

private theorem Body.Simulation.showsFrom_nil (S : Body.Simulation b b' R)
    (S' : Body.Simulation b' b fun y x => R x y) {f : b.Frame} {f' : b'.Frame} {o : Shown α} (hR : R f f')
    (hs : b.ShowsFrom f [] o) : b'.ShowsFrom f' [] o := by
  obtain ⟨g, hp, hs⟩ := hs
  obtain ⟨m, hm⟩ := hp.nil_inv
  rcases hs with ⟨n, h, hn, hsh⟩ | ⟨rfl, hsil⟩
  · obtain ⟨n', g', hn', hsh', -⟩ := S.settle (hm.trans hn) hR (by rw [hsh]; simp)
    exact ⟨f', .stop _, .inl ⟨n', g', hn', hsh'.trans hsh⟩⟩
  · refine ⟨f', .stop _, .inr ⟨rfl, ?_⟩⟩
    rcases Body.settled_or_silent (b := b') f' with ⟨n', g', hn', hs'⟩ | hsil'
    · exfalso
      obtain ⟨n, g, hn, hsh, -⟩ := S'.settle hn' hR hs'
      have hsilf : ∀ n, ∃ h, Body.ReducesN b n f h := fun n => by
        obtain ⟨h, hh⟩ := hsil n
        exact (hm.trans hh).take (by omega)
      exact Body.not_silent_of_settled hn (by rw [hsh]; exact hs') hsilf
    · exact hsil'

theorem Body.Simulation.showsFrom (S : Body.Simulation b b' R) (S' : Body.Simulation b' b fun y x => R x y)
    {evs : List BindEvent} {f : b.Frame} {f' : b'.Frame} {o : Shown α} (hR : R f f')
    (hs : b.ShowsFrom f evs o) : b'.ShowsFrom f' evs o := by
  suffices key : ∀ (N : Nat) (evs : List BindEvent) (f : b.Frame) (f' : b'.Frame), evs.length ≤ N → R f f' →
      b.ShowsFrom f evs o → b'.ShowsFrom f' evs o from key _ evs f f' (Nat.le_refl _) hR hs
  intro N
  induction N with
  | zero =>
    intro evs f f' hl hR hs
    cases evs with
    | nil => exact S.showsFrom_nil S' hR hs
    | cons => simp at hl
  | succ N ih =>
    intro evs f f' hl hR hs
    cases evs with
    | nil => exact S.showsFrom_nil S' hR hs
    | cons e evs =>
      obtain ⟨g, hp, hs⟩ := hs
      obtain ⟨n, h, k, a, res, t, v, rest, hn, hread, rfl, rfl, hp'⟩ := hp.running_cons_inv
      obtain ⟨n', g', hn', hsh, hres⟩ := S.settle hn hR (by simp [hread, Next.shown])
      rw [hread] at hsh
      cases hnx : b'.next g' with
      | read k' a' res' =>
        rw [hnx] at hsh
        simp only [Next.shown, Option.some.injEq, Shown.read.injEq] at hsh
        obtain ⟨hk, ha⟩ := hsh
        subst k'
        have ha := eq_of_heq ha
        subst a'
        have hl' : rest.length ≤ N := by simp at hl; omega
        obtain ⟨g₂, hp₂, hs₂⟩ := ih rest (res v) (res' v) hl' (hres k a res res' hread hnx v) ⟨g, hp', hs⟩
        exact ⟨g₂, hn'.toPrefix.append (.enter (t := t) hnx (.leave hnx hp₂)), hs₂⟩
      | _ => rw [hnx] at hsh; simp [Next.shown] at hsh

/-- Two bodies admit the same histories when a relation of their frames, holding at the entries, is a simulation in
both directions. -/
theorem Body.SameHistories.of_simulation (S : Body.Simulation b b' R) (S' : Body.Simulation b' b fun y x => R x y)
    (h : R b.entry b'.entry) : Body.SameHistories b b' :=
  fun _ _ => ⟨S.showsFrom S' h, S'.showsFrom S h⟩

end Simulation

/-! ### Equivalence -/

theorem Body.SameHistories.refl (b : Body Generated.signature α) : Body.SameHistories b b :=
  fun _ _ => Iff.rfl

theorem Body.SameHistories.symm {b b' : Body Generated.signature α} (h : Body.SameHistories b b') :
    Body.SameHistories b' b :=
  fun evs o => (h evs o).symm

theorem Body.SameHistories.trans {b₁ b₂ b₃ : Body Generated.signature α} (h₁ : Body.SameHistories b₁ b₂)
    (h₂ : Body.SameHistories b₂ b₃) : Body.SameHistories b₁ b₃ :=
  fun evs o => (h₁ evs o).trans (h₂ evs o)

/-! ### Frames showing the same -/

/-- Frames that show the same after every event list are a simulation. -/
theorem Body.FrameSame.simulation {b b' : Body Generated.signature α} :
    Body.Simulation b b' (Body.FrameSame b b') where
  silent := fun {_ f' _} hR hf =>
    ⟨0, f', .refl _, fun evs o => (Body.ShowsFrom.reduce_iff hf).symm.trans (hR evs o)⟩
  shown := fun {f _} hR hs => by
    obtain ⟨s, hsome⟩ := Option.ne_none_iff_exists'.mp hs
    obtain ⟨g, hp, hs'⟩ := (hR [] s).mp ⟨f, .stop _, .inl ⟨0, f, .refl f, hsome⟩⟩
    obtain ⟨m, hm⟩ := hp.nil_inv
    rcases hs' with ⟨n, h, hn, hsh⟩ | ⟨rfl, -⟩
    · refine ⟨n + m, h, hm.trans hn, hsh.trans hsome.symm, ?_⟩
      intro k a res res' h1 h2 v ys o
      exact (Body.ShowsFrom.read_iff (t := 0) (.refl f) h1).symm.trans
        ((hR _ o).trans (Body.ShowsFrom.read_iff (hm.trans hn) h2))
    · exact absurd hsome (Next.shown_ne_silent _)

theorem Body.FrameSame.simulation_symm {b b' : Body Generated.signature α} :
    Body.Simulation b' b fun f' f => Body.FrameSame b b' f f' :=
  Body.FrameSame.simulation.of_iff fun _ _ => ⟨Body.FrameSame.symm, Body.FrameSame.symm⟩

/-! ### Lockstep frame maps -/

/-- A body whose frames map into another's, step for step, admits its histories. -/
theorem Body.SameHistories.of_map {b b' : Body Generated.signature α} (F : b'.Frame → b.Frame)
    (hentry : F b'.entry = b.entry) (hnext : ∀ y, b.next (F y) = (b'.next y).translate F .done) :
    Body.SameHistories b b' := by
  refine Body.SameHistories.of_simulation (R := fun x y => x = F y) ⟨?_, ?_⟩ ⟨?_, ?_⟩ hentry.symm
  · intro x y x₁ hR hx
    subst hR
    rw [hnext] at hx
    obtain ⟨y₁, hy, rfl⟩ := Next.translate_eq_reduce hx
    exact ⟨1, y₁, .step hy (.refl _), rfl⟩
  · intro x y hR _
    subst hR
    refine ⟨0, y, .refl _, by rw [hnext, Next.shown_translate], ?_⟩
    intro k a res res' h1 h2 v
    rw [hnext, h2] at h1
    cases h1
    rfl
  · intro y x y₁ hR hy
    refine ⟨1, F y₁, .step (by rw [hR, hnext, hy]; rfl) (.refl _), rfl⟩
  · intro y x hR _
    refine ⟨0, x, .refl _, by rw [hR, hnext, Next.shown_translate], ?_⟩
    intro k a res res' h1 h2 v
    rw [hR, hnext, h1] at h2
    cases h2
    rfl

/-! ### Binds -/

section Bind

variable {b b' : Body Generated.signature α} {g g' : α → Body Generated.signature β}

theorem Body.bind_next_inl {σ : Signature} (b : Body σ α) (g : α → Body σ β) (f : b.Frame) :
    (b.bind g).next (Sum.inl f) = (b.next f).translate Sum.inl (fun v => .reduce (Sum.inr ⟨v, (g v).entry⟩)) :=
  rfl

theorem Body.bind_next_inr {σ : Signature} (b : Body σ α) (g : α → Body σ β) (v : α)
    (h : (g v).Frame) : (b.bind g).next (Sum.inr ⟨v, h⟩) = ((g v).next h).translate (fun s => Sum.inr ⟨v, s⟩) .done :=
  rfl

theorem Body.bind_shown_inl (b : Body Generated.signature α) (g : α → Body Generated.signature β) (f : b.Frame) :
    ((b.bind g).next (Sum.inl f)).shown = Shown.inFirst (b.next f).shown :=
  Next.shown_translate_first _ _ _

theorem Body.bind_shown_inr (b : Body Generated.signature α) (g : α → Body Generated.signature β) (v : α)
    (h : (g v).Frame) : ((b.bind g).next (Sum.inr ⟨v, h⟩)).shown = ((g v).next h).shown :=
  Next.shown_translate _ _

theorem Body.ReducesN.bind_inl {n : Nat} {f f₁ : b.Frame} (h : Body.ReducesN b n f f₁) :
    Body.ReducesN (b.bind g) n (Sum.inl f) (Sum.inl f₁) := by
  induction h with
  | refl => exact .refl _
  | step hf _ ih => exact .step (by rw [Body.bind_next_inl, hf]; rfl) ih

theorem Body.ReducesN.bind_inr {v : α} {n : Nat} {h h₁ : (g v).Frame} (r : Body.ReducesN (g v) n h h₁) :
    Body.ReducesN (b.bind g) n (Sum.inr ⟨v, h⟩) (Sum.inr ⟨v, h₁⟩) := by
  induction r with
  | refl => exact .refl _
  | step hf _ ih => exact .step (by rw [Body.bind_next_inr, hf]; rfl) ih

/-- Frames of two binds related in their first parts, or at one value in their continuations. -/
def Body.BindRel (R₁ : b.Frame → b'.Frame → Prop) (R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop)
    (x : (b.bind g).Frame) (x' : (b'.bind g').Frame) : Prop :=
  (∃ f f', x = Sum.inl f ∧ x' = Sum.inl f' ∧ R₁ f f') ∨
    (∃ v h h', x = Sum.inr ⟨v, h⟩ ∧ x' = Sum.inr ⟨v, h'⟩ ∧ R₂ v h h')

theorem Body.Simulation.bind {R₁ : b.Frame → b'.Frame → Prop} {R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop}
    (S₁ : Body.Simulation b b' R₁) (S₂ : ∀ v, Body.Simulation (g v) (g' v) (R₂ v))
    (hentry : ∀ v, R₂ v (g v).entry (g' v).entry) :
    Body.Simulation (b.bind g) (b'.bind g') (Body.BindRel R₁ R₂) where
  silent := by
    intro x x' x₁ hR hx
    rcases hR with ⟨f, f', rfl, rfl, hR⟩ | ⟨v, h, h', rfl, rfl, hR⟩
    · rw [Body.bind_next_inl] at hx
      rcases Next.translate_first_eq_reduce hx with ⟨f₁, hf, rfl⟩ | ⟨w, hf, rfl⟩
      · obtain ⟨n, f₁', hn, hR₁⟩ := S₁.silent hR hf
        exact ⟨n, Sum.inl f₁', hn.bind_inl, .inl ⟨f₁, f₁', rfl, rfl, hR₁⟩⟩
      · obtain ⟨n, g₀', hn, hsh, -⟩ := S₁.shown hR (by simp [hf, Next.shown])
        rw [hf] at hsh
        have hg₀' := Next.eq_done_of_shown hsh
        refine ⟨n + 1, Sum.inr ⟨w, (g' w).entry⟩, hn.bind_inl.snoc ?_, .inr ⟨w, _, _, rfl, rfl, hentry w⟩⟩
        rw [Body.bind_next_inl, hg₀']
        rfl
    · rw [Body.bind_next_inr] at hx
      obtain ⟨h₁, hh, rfl⟩ := Next.translate_eq_reduce hx
      obtain ⟨n, h₁', hn, hR₂⟩ := (S₂ v).silent hR hh
      exact ⟨n, Sum.inr ⟨v, h₁'⟩, hn.bind_inr, .inr ⟨v, h₁, h₁', rfl, rfl, hR₂⟩⟩
  shown := by
    intro x x' hR hs
    rcases hR with ⟨f, f', rfl, rfl, hR⟩ | ⟨v, h, h', rfl, rfl, hR⟩
    · have hs₁ : (b.next f).shown ≠ none := by
        intro hn
        apply hs
        simp only [Body.bind_shown_inl, hn, Shown.inFirst]
      obtain ⟨n, g₀', hn, hsh, hres⟩ := S₁.shown hR hs₁
      refine ⟨n, Sum.inl g₀', hn.bind_inl, ?_, ?_⟩
      · rw [Body.bind_shown_inl, Body.bind_shown_inl, hsh]
      · intro k a res res' h1 h2 w
        rw [Body.bind_next_inl] at h1 h2
        obtain ⟨r, hr, rfl⟩ := Next.translate_first_eq_read h1
        obtain ⟨r', hr', rfl⟩ := Next.translate_first_eq_read h2
        exact .inl ⟨_, _, rfl, rfl, hres k a r r' hr hr' w⟩
    · have hs₂ : ((g v).next h).shown ≠ none := by
        intro hn
        apply hs
        rw [Body.bind_shown_inr, hn]
      obtain ⟨n, h₀', hn, hsh, hres⟩ := (S₂ v).shown hR hs₂
      refine ⟨n, Sum.inr ⟨v, h₀'⟩, hn.bind_inr, ?_, ?_⟩
      · rw [Body.bind_shown_inr, Body.bind_shown_inr, hsh]
      · intro k a res res' h1 h2 w
        rw [Body.bind_next_inr] at h1 h2
        obtain ⟨r, hr, rfl⟩ := Next.translate_eq_read h1
        obtain ⟨r', hr', rfl⟩ := Next.translate_eq_read h2
        exact .inr ⟨v, _, _, rfl, rfl, hres k a r r' hr hr' w⟩

theorem Body.BindRel.flip_iff {R₁ : b.Frame → b'.Frame → Prop} {R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop}
    (x : (b.bind g).Frame) (x' : (b'.bind g').Frame) :
    Body.BindRel (fun f' f => R₁ f f') (fun v h' h => R₂ v h h') x' x ↔ Body.BindRel R₁ R₂ x x' := by
  constructor
  · rintro (⟨f', f, h1, h2, h3⟩ | ⟨v, h', h, h1, h2, h3⟩)
    · exact .inl ⟨f, f', h2, h1, h3⟩
    · exact .inr ⟨v, h, h', h2, h1, h3⟩
  · rintro (⟨f, f', h1, h2, h3⟩ | ⟨v, h, h', h1, h2, h3⟩)
    · exact .inl ⟨f', f, h2, h1, h3⟩
    · exact .inr ⟨v, h', h, h2, h1, h3⟩

/-- Binds of parts admitting the same histories admit the same histories. -/
theorem Body.SameHistories.bind (h : Body.SameHistories b b') (hg : ∀ v, Body.SameHistories (g v) (g' v)) :
    Body.SameHistories (b.bind g) (b'.bind g') :=
  Body.SameHistories.of_simulation
    (Body.Simulation.bind Body.FrameSame.simulation (fun _ => Body.FrameSame.simulation) hg)
    ((Body.Simulation.bind Body.FrameSame.simulation_symm (fun _ => Body.FrameSame.simulation_symm)
      (fun v => hg v)).of_iff fun _ _ => (Body.BindRel.flip_iff _ _).symm)
    (.inl ⟨_, _, rfl, rfl, h⟩)

end Bind

/-! ### Expansions -/

/-- A shown step after the first part of a bind that is not its finish is the first part's own. -/
theorem Shown.inFirst_eq_self {s : Option (Shown α)} (h : Shown.inFirst (β := α) s ≠ none) :
    Shown.inFirst (β := α) s = s := by
  cases s with
  | none => simp [Shown.inFirst] at h
  | some x => cases x <;> simp_all [Shown.inFirst]

/-- The step of an expansion at a caller frame: a read starts its operation, anything else is the caller's own. -/
def Next.expandCaller {σ : Signature} {F : Type} {R : Type} {G : Type} (enter : (k : σ.Site) → σ.Arg k →
    (σ.Reply k → F) → G) (frame : F → G) : Next σ F R → Next Generated.signature G R
  | .reduce f' => .reduce (frame f')
  | .read k a resume => .reduce (enter k a resume)
  | .done v => .done v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

section Expand

variable {σ : Signature} {R : Type} {op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)}

theorem Body.expand_next_caller (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k))
    (f : b.Frame) :
    (b.expand op).next (.caller f) =
      (b.next f).expandCaller (fun k a resume => ExpandFrame.inOp k a resume (op k a).entry) ExpandFrame.caller := by
  dsimp only [Body.expand]
  cases b.next f <;> rfl

theorem Body.expand_next_inOp (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k))
    (k : σ.Site) (a : σ.Arg k) (res : σ.Reply k → b.Frame) (g : (op k a).Frame) :
    (b.expand op).next (.inOp k a res g) =
      ((op k a).next g).translate (ExpandFrame.inOp k a res) (fun v => .reduce (ExpandFrame.caller (res v))) := by
  dsimp only [Body.expand]
  cases (op k a).next g <;> rfl

theorem Body.expand_shown_inOp (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k))
    (k : σ.Site) (a : σ.Arg k) (res : σ.Reply k → b.Frame) (g : (op k a).Frame) :
    ((b.expand op).next (.inOp k a res g)).shown = Shown.inFirst ((op k a).next g).shown := by
  rw [Body.expand_next_inOp]
  exact Next.shown_translate_first _ _ _

/-- A lifted value expanded is the value lifted. -/
theorem Body.expand_lift (v : Aeneas.Std.Result R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    Body.SameHistories ((Body.lift (σ := σ) v).expand op) (Body.lift v) := by
  refine Body.SameHistories.of_map (ExpandFrame.caller (b := Body.lift (σ := σ) v) (op := op)) rfl ?_
  intro y
  rw [Body.expand_next_caller]
  dsimp only [Body.lift]
  cases v.match with
  | ok out => rfl
  | vis e _ => cases e; rfl
  | div => rfl

theorem Body.expand_read_next_none (k : σ.Site) (a : σ.Arg k)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    ((Body.read k a).expand op).next (.caller none) = .reduce (.inOp k a some (op k a).entry) :=
  rfl

theorem Body.expand_read_next_some (k : σ.Site) (a : σ.Arg k)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) (w : σ.Reply k) :
    ((Body.read k a).expand op).next (.caller (some w)) = .done w :=
  rfl

/-- A read expanded is the operation at its site and argument. -/
theorem Body.expand_read (k : σ.Site) (a : σ.Arg k)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    Body.SameHistories ((Body.read k a).expand op) (op k a) := by
  -- From an operation frame, the expansion shows what the operation shows, after one more step at its finish.
  have inOp : ∀ g' : (op k a).Frame, ((op k a).next g').shown ≠ none →
      ∃ n x', Body.ReducesN ((Body.read k a).expand op) n (.inOp k a some g') x' ∧
        (((Body.read k a).expand op).next x').shown = ((op k a).next g').shown ∧
        ∀ k' a' res res', (op k a).next g' = .read k' a' res →
          ((Body.read k a).expand op).next x' = .read k' a' res' → ∀ v, res' v = .inOp k a some (res v) := by
    intro g' hs
    cases hnx : (op k a).next g' with
    | reduce g'' => simp [hnx, Next.shown] at hs
    | done w =>
      refine ⟨1, .caller (some w), .step (by rw [Body.expand_next_inOp, hnx]; rfl) (.refl _), ?_, ?_⟩
      · simp only [Body.expand_read_next_some, Next.shown]
      · intro _ _ _ _ h1
        cases h1
    | read k' a' r =>
      refine ⟨0, _, .refl _, by rw [Body.expand_shown_inOp, hnx]; rfl, ?_⟩
      intro _ _ res res' h1 h2 v
      cases h1
      rw [Body.expand_next_inOp, hnx] at h2
      cases h2
      rfl
    | _ =>
      refine ⟨0, _, .refl _, by rw [Body.expand_shown_inOp, hnx]; rfl, ?_⟩
      intro _ _ _ _ h1
      cases h1
  refine Body.SameHistories.of_simulation
    (R := fun x g' => (x = .caller none ∧ g' = (op k a).entry) ∨ x = .inOp k a some g' ∨
      ∃ w, x = .caller (some w) ∧ (op k a).next g' = .done w) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (.inl ⟨rfl, rfl⟩)
  · intro x g' x₁ hR hx
    rcases hR with ⟨rfl, rfl⟩ | rfl | ⟨w, rfl, hw⟩
    · rw [Body.expand_read_next_none] at hx
      cases hx
      exact ⟨0, _, .refl _, .inr (.inl rfl)⟩
    · rw [Body.expand_next_inOp] at hx
      rcases Next.translate_first_eq_reduce hx with ⟨g'', hg, rfl⟩ | ⟨w, hg, rfl⟩
      · exact ⟨1, g'', .step hg (.refl _), .inr (.inl rfl)⟩
      · exact ⟨0, g', .refl _, .inr (.inr ⟨w, rfl, hg⟩)⟩
    · rw [Body.expand_read_next_some] at hx
      cases hx
  · intro x g' hR hs
    rcases hR with ⟨rfl, rfl⟩ | rfl | ⟨w, rfl, hw⟩
    · rw [Body.expand_read_next_none] at hs
      simp [Next.shown] at hs
    · rw [Body.expand_shown_inOp] at hs
      refine ⟨0, g', .refl _, ?_, ?_⟩
      · rw [Body.expand_shown_inOp]
        exact (Shown.inFirst_eq_self hs).symm
      · intro k' a' res res' h1 h2 v
        rw [Body.expand_next_inOp] at h1
        obtain ⟨r, hr, rfl⟩ := Next.translate_first_eq_read h1
        rw [hr] at h2
        cases h2
        exact .inr (.inl rfl)
    · refine ⟨0, g', .refl _, by simp only [Body.expand_read_next_some, hw, Next.shown], ?_⟩
      intro _ _ _ _ h1
      rw [Body.expand_read_next_some] at h1
      cases h1
  · intro g' x g'' hR hg
    rcases hR with ⟨rfl, rfl⟩ | rfl | ⟨w, rfl, hw⟩
    · refine ⟨2, _, .step (Body.expand_read_next_none k a op) (.step ?_ (.refl _)), .inr (.inl rfl)⟩
      rw [Body.expand_next_inOp, hg]
      rfl
    · exact ⟨1, _, .step (by rw [Body.expand_next_inOp, hg]; rfl) (.refl _), .inr (.inl rfl)⟩
    · rw [hw] at hg
      cases hg
  · intro g' x hR hs
    rcases hR with ⟨rfl, rfl⟩ | rfl | ⟨w, rfl, hw⟩
    · obtain ⟨n, x', hn, hsh, hres⟩ := inOp _ hs
      refine ⟨n + 1, x', .step (Body.expand_read_next_none k a op) hn, hsh, ?_⟩
      intro k' a' res res' h1 h2 v
      exact .inr (.inl (hres k' a' res res' h1 h2 v))
    · obtain ⟨n, x', hn, hsh, hres⟩ := inOp _ hs
      refine ⟨n, x', hn, hsh, ?_⟩
      intro k' a' res res' h1 h2 v
      exact .inr (.inl (hres k' a' res res' h1 h2 v))
    · refine ⟨0, _, .refl _, by simp only [Body.expand_read_next_some, hw, Next.shown], ?_⟩
      intro _ _ _ _ h1
      rw [hw] at h1
      cases h1

/-- The frames of a bind's expansion, from those of the bind of the expansions. -/
def Body.expandBindFrame (b : Body σ α) (g : α → Body σ β)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    ((b.expand op).bind fun v => (g v).expand op).Frame → ((b.bind g).expand op).Frame
  | .inl (.caller f) => .caller (Sum.inl f)
  | .inl (.inOp k a res h) => .inOp k a (fun r => Sum.inl (res r)) h
  | .inr ⟨v, .caller h⟩ => .caller (Sum.inr ⟨v, h⟩)
  | .inr ⟨v, .inOp k a res h⟩ => .inOp k a (fun r => Sum.inr ⟨v, res r⟩) h

/-- A bind expanded is the bind of the expansions. -/
theorem Body.expand_bind (b : Body σ α) (g : α → Body σ β)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    Body.SameHistories ((b.bind g).expand op) ((b.expand op).bind fun v => (g v).expand op) := by
  refine Body.SameHistories.of_map (Body.expandBindFrame b g op) rfl ?_
  rintro ((f | ⟨k, a, res, h⟩) | ⟨v, (f | ⟨k, a, res, h⟩)⟩)
  · change ((b.bind g).expand op).next (.caller (Sum.inl f)) = _
    erw [Body.expand_next_caller, Body.bind_next_inl, Body.bind_next_inl, Body.expand_next_caller]
    cases b.next f <;> rfl
  · change ((b.bind g).expand op).next (.inOp k a (fun r => Sum.inl (res r)) h) = _
    erw [Body.expand_next_inOp, Body.bind_next_inl, Body.expand_next_inOp]
    cases (op k a).next h <;> rfl
  · change ((b.bind g).expand op).next (.caller (Sum.inr ⟨v, f⟩)) = _
    erw [Body.expand_next_caller, Body.bind_next_inr, Body.bind_next_inr, Body.expand_next_caller]
    cases (g v).next f <;> rfl
  · change ((b.bind g).expand op).next (.inOp k a (fun r => Sum.inr ⟨v, res r⟩) h) = _
    erw [Body.expand_next_inOp, Body.bind_next_inr, Body.expand_next_inOp]
    cases (op k a).next h <;> rfl

/-- A condition's expansion is the condition of the expansions. -/
theorem Body.expand_dite (c : Prop) [Decidable c] (t : c → Body σ R) (e : ¬c → Body σ R)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    (dite c t e).expand op = dite c (fun h => (t h).expand op) (fun h => (e h).expand op) := by
  by_cases h : c <;> simp only [h, ↓reduceDIte]

end Expand

theorem Body.SameHistories.dite {c : Prop} [Decidable c] {t t' : c → Body Generated.signature α}
    {e e' : ¬c → Body Generated.signature α} (ht : ∀ h, Body.SameHistories (t h) (t' h))
    (he : ∀ h, Body.SameHistories (e h) (e' h)) : Body.SameHistories (dite c t e) (dite c t' e') := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

/-! ### Mutual blocks -/

/-- What a local step shows its group: a read, a call within the group, or a terminal. -/
inductive MShown (I : Type) (In : I → Type) (α : Type) where
  | read (site : Generated.Site) (arg : Generated.Arg site)
  | call (j : I) (arg : In j)
  | done (value : α)
  | fail (error : Aeneas.Std.Error)
  | diverge
  | unwind (error : Aeneas.Std.Error)
  | abort (error : Aeneas.Std.Error)

section Mutual

variable {I : Type} {In Out : I → Type}

/-- The step a local frame shows its group; `none` for a silent step. -/
def MNext.shownM {F : Type} : MNext Generated.signature I In Out F α → Option (MShown I In α)
  | .reduce _ => none
  | .read k a _ => some (.read k a)
  | .call j a _ => some (.call j a)
  | .done v => some (.done v)
  | .fail e => some (.fail e)
  | .diverge => some .diverge
  | .unwind e => some (.unwind e)
  | .abort e => some (.abort e)

theorem MNext.eq_read_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α}
    {k : Generated.signature.Site} {a : Generated.signature.Arg k} (h : x.shownM = some (.read k a)) :
    ∃ r, x = .read k a r := by
  cases x with
  | read k' a' r =>
    simp only [MNext.shownM, Option.some.injEq, MShown.read.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    exact ⟨r, rfl⟩
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_call_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α} {j : I} {a : In j}
    (h : x.shownM = some (.call j a)) : ∃ r, x = .call j a r := by
  cases x with
  | call j' a' r =>
    simp only [MNext.shownM, Option.some.injEq, MShown.call.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases h
    exact ⟨r, rfl⟩
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_done_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α} {v : α}
    (h : x.shownM = some (.done v)) : x = .done v := by
  cases x with
  | done w => simp only [MNext.shownM, Option.some.injEq, MShown.done.injEq] at h; rw [h]
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_fail_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α} {e : Aeneas.Std.Error}
    (h : x.shownM = some (.fail e)) : x = .fail e := by
  cases x with
  | fail e' => simp only [MNext.shownM, Option.some.injEq, MShown.fail.injEq] at h; rw [h]
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_diverge_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α}
    (h : x.shownM = some .diverge) : x = .diverge := by
  cases x with
  | diverge => rfl
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_unwind_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α} {e : Aeneas.Std.Error}
    (h : x.shownM = some (.unwind e)) : x = .unwind e := by
  cases x with
  | unwind e' => simp only [MNext.shownM, Option.some.injEq, MShown.unwind.injEq] at h; rw [h]
  | _ => simp [MNext.shownM] at h

theorem MNext.eq_abort_of_shownM {F : Type} {x : MNext Generated.signature I In Out F α} {e : Aeneas.Std.Error}
    (h : x.shownM = some (.abort e)) : x = .abort e := by
  cases x with
  | abort e' => simp only [MNext.shownM, Option.some.injEq, MShown.abort.injEq] at h; rw [h]
  | _ => simp [MNext.shownM] at h

/-- `f` reaches `g` by `n` silent local steps. -/
inductive MBody.ReducesN (m : MBody Generated.signature I In Out α) : Nat → m.Frame → m.Frame → Prop where
  | refl (f : m.Frame) : MBody.ReducesN m 0 f f
  | step {n : Nat} {f g h : m.Frame} : m.next f = .reduce g → MBody.ReducesN m n g h → MBody.ReducesN m (n + 1) f h

/-- A relation of local frames that matches each step of `m` by steps of `m'`: a silent step by silent steps to a
related frame, any other step by silent steps to a frame showing the same, whose resumptions after each reply or
return are related. -/
structure MBody.Simulation (m m' : MBody Generated.signature I In Out α) (R : m.Frame → m'.Frame → Prop) : Prop where
  silent : ∀ {f f' f₁}, R f f' → m.next f = .reduce f₁ → ∃ n f₁', MBody.ReducesN m' n f' f₁' ∧ R f₁ f₁'
  shown : ∀ {f f'}, R f f' → (m.next f).shownM ≠ none → ∃ n g', MBody.ReducesN m' n f' g' ∧
    (m'.next g').shownM = (m.next f).shownM ∧
    (∀ k a res res', m.next f = .read k a res → m'.next g' = .read k a res' → ∀ v, R (res v) (res' v)) ∧
    (∀ j a res res', m.next f = .call j a res → m'.next g' = .call j a res' → ∀ v, R (res v) (res' v))

variable {M : ∀ i, In i → MBody Generated.signature I In Out (Out i)} {i₀ : I} {x₀ : In i₀}

theorem Body.mutual_next_reduce {c : I} {a : In c} {f f' : (M c a).Frame} {k : Cont M i₀ c}
    (h : (M c a).next f = .reduce f') : (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .reduce ⟨c, a, f', k⟩ := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_read {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c}
    {s : Generated.signature.Site} {a' : Generated.signature.Arg s} {r : Generated.signature.Reply s → (M c a).Frame}
    (h : (M c a).next f = .read s a' r) :
    (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .read s a' fun v => ⟨c, a, r v, k⟩ := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_call {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c} {j : I} {a' : In j}
    {r : Out j → (M c a).Frame} (h : (M c a).next f = .call j a' r) :
    (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .reduce ⟨j, a', (M j a').entry, .cons r k⟩ := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_done_nil {a : In i₀} {f : (M i₀ a).Frame} {v : Out i₀} (h : (M i₀ a).next f = .done v) :
    (Body.mutual M i₀ x₀).next ⟨i₀, a, f, .nil⟩ = .done v := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_done_cons {caller c : I} {arg : In caller} {a : In c} {f : (M c a).Frame}
    {r : Out c → (M caller arg).Frame} {tail : Cont M i₀ caller} {v : Out c} (h : (M c a).next f = .done v) :
    (Body.mutual M i₀ x₀).next ⟨c, a, f, .cons r tail⟩ = .reduce ⟨caller, arg, r v, tail⟩ := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_fail {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c} {e : Aeneas.Std.Error}
    (h : (M c a).next f = .fail e) : (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .fail e := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_diverge {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c}
    (h : (M c a).next f = .diverge) : (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .diverge := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_unwind {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c} {e : Aeneas.Std.Error}
    (h : (M c a).next f = .unwind e) : (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .unwind e := by
  simp only [Body.mutual, h]

theorem Body.mutual_next_abort {c : I} {a : In c} {f : (M c a).Frame} {k : Cont M i₀ c} {e : Aeneas.Std.Error}
    (h : (M c a).next f = .abort e) : (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = .abort e := by
  simp only [Body.mutual, h]

theorem MBody.ReducesN.mutual {c : I} {a : In c} {n : Nat} {f f' : (M c a).Frame} (k : Cont M i₀ c)
    (r : MBody.ReducesN (M c a) n f f') :
    Body.ReducesN (Body.mutual M i₀ x₀) n ⟨c, a, f, k⟩ ⟨c, a, f', k⟩ := by
  induction r with
  | refl => exact .refl _
  | step hf _ ih => exact .step (Body.mutual_next_reduce hf) ih

/-- Two call stacks whose suspended callers are related at every returned value. -/
inductive ContRel {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    (Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop) : {c : I} → Cont M i₀ c → Cont M' i₀ c → Prop
  | nil : ContRel Rm .nil .nil
  | cons {caller callee : I} {arg : In caller} {res : Out callee → (M caller arg).Frame}
      {res' : Out callee → (M' caller arg).Frame} {tail : Cont M i₀ caller} {tail' : Cont M' i₀ caller} :
      (∀ v, Rm caller arg (res v) (res' v)) → ContRel Rm tail tail' → ContRel Rm (.cons res tail) (.cons res' tail')

theorem ContRel.flip {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop} {c : I} {k : Cont M i₀ c} {k' : Cont M' i₀ c}
    (h : ContRel Rm k k') : ContRel (fun i x f' f => Rm i x f f') k' k := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons hr ih

/-- Call frames of two blocks at the same member and argument, with related local frames and call stacks. -/
def Body.MutualRel {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    (Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop) (x : CallFrame M i₀) (x' : CallFrame M' i₀) : Prop :=
  ∃ (c : I) (a : In c) (f : (M c a).Frame) (f' : (M' c a).Frame) (k : Cont M i₀ c) (k' : Cont M' i₀ c),
    x = ⟨c, a, f, k⟩ ∧ x' = ⟨c, a, f', k'⟩ ∧ Rm c a f f' ∧ ContRel Rm k k'

theorem Body.MutualRel.flip_iff {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop} (x : CallFrame M i₀) (x' : CallFrame M' i₀) :
    Body.MutualRel (fun i x f' f => Rm i x f f') x' x ↔ Body.MutualRel Rm x x' := by
  constructor
  · rintro ⟨c, a, f', f, k', k, h1, h2, hR, hk⟩
    exact ⟨c, a, f, f', k, k', h2, h1, hR, hk.flip⟩
  · rintro ⟨c, a, f, f', k, k', h1, h2, hR, hk⟩
    exact ⟨c, a, f', f, k', k, h2, h1, hR, hk.flip⟩

theorem Body.Simulation.mutual {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop} (S : ∀ i x, MBody.Simulation (M i x) (M' i x) (Rm i x))
    (hentry : ∀ i x, Rm i x (M i x).entry (M' i x).entry) :
    Body.Simulation (Body.mutual M i₀ x₀) (Body.mutual M' i₀ x₀) (Body.MutualRel Rm) where
  silent := by
    rintro x x' x₁ ⟨c, a, f, f', k, k', rfl, rfl, hR, hk⟩ hx
    cases hm : (M c a).next f with
    | reduce f₁ =>
      rw [Body.mutual_next_reduce hm] at hx
      cases hx
      obtain ⟨n, f₁', hn, hR₁⟩ := (S c a).silent hR hm
      exact ⟨n, _, hn.mutual k', ⟨c, a, f₁, f₁', k, k', rfl, rfl, hR₁, hk⟩⟩
    | call j a' r =>
      rw [Body.mutual_next_call hm] at hx
      cases hx
      obtain ⟨n, g', hn, hsh, -, hres⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      obtain ⟨r', hg'⟩ := MNext.eq_call_of_shownM (j := j) (a := a') (hsh.trans (by simp [hm, MNext.shownM]))
      exact ⟨n + 1, _, (hn.mutual k').snoc (Body.mutual_next_call hg'),
        ⟨j, a', _, _, _, _, rfl, rfl, hentry j a', .cons (hres j a' r r' hm hg') hk⟩⟩
    | done v =>
      cases k with
      | nil => rw [Body.mutual_next_done_nil hm] at hx; cases hx
      | cons r tail =>
        rw [Body.mutual_next_done_cons hm] at hx
        cases hx
        cases hk with
        | cons hr htail =>
          obtain ⟨n, g', hn, hsh, -, -⟩ := (S _ a).shown hR (by simp [hm, MNext.shownM])
          have hg' := MNext.eq_done_of_shownM (v := v) (hsh.trans (by simp [hm, MNext.shownM]))
          exact ⟨n + 1, _, (hn.mutual _).snoc (Body.mutual_next_done_cons hg'),
            ⟨_, _, _, _, _, _, rfl, rfl, hr v, htail⟩⟩
    | read => rw [Body.mutual_next_read hm] at hx; cases hx
    | fail => rw [Body.mutual_next_fail hm] at hx; cases hx
    | diverge => rw [Body.mutual_next_diverge hm] at hx; cases hx
    | unwind => rw [Body.mutual_next_unwind hm] at hx; cases hx
    | abort => rw [Body.mutual_next_abort hm] at hx; cases hx
  shown := by
    rintro x x' ⟨c, a, f, f', k, k', rfl, rfl, hR, hk⟩ hs
    cases hm : (M c a).next f with
    | reduce f₁ => rw [Body.mutual_next_reduce hm] at hs; simp [Next.shown] at hs
    | call j a' r => rw [Body.mutual_next_call hm] at hs; simp [Next.shown] at hs
    | read s a' r =>
      obtain ⟨n, g', hn, hsh, hres, -⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      obtain ⟨r', hg'⟩ := MNext.eq_read_of_shownM (k := s) (a := a') (hsh.trans (by simp [hm, MNext.shownM]))
      refine ⟨n, _, hn.mutual k', by rw [Body.mutual_next_read hg', Body.mutual_next_read hm]; rfl, ?_⟩
      intro s' a'' res res' h1 h2 v
      rw [Body.mutual_next_read hm] at h1
      rw [Body.mutual_next_read hg'] at h2
      cases h1
      cases h2
      exact ⟨c, a, _, _, k, k', rfl, rfl, hres s a' r r' hm hg' v, hk⟩
    | done v =>
      cases k with
      | cons r tail => rw [Body.mutual_next_done_cons hm] at hs; simp [Next.shown] at hs
      | nil =>
        cases hk
        obtain ⟨n, g', hn, hsh, -, -⟩ := (S _ a).shown hR (by simp [hm, MNext.shownM])
        have hg' := MNext.eq_done_of_shownM (v := v) (hsh.trans (by simp [hm, MNext.shownM]))
        refine ⟨n, _, hn.mutual .nil, by rw [Body.mutual_next_done_nil hg', Body.mutual_next_done_nil hm]; rfl, ?_⟩
        intro _ _ _ _ h1
        rw [Body.mutual_next_done_nil hm] at h1
        cases h1
    | fail e =>
      obtain ⟨n, g', hn, hsh, -, -⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      have hg' := MNext.eq_fail_of_shownM (e := e) (hsh.trans (by simp [hm, MNext.shownM]))
      refine ⟨n, _, hn.mutual k', by rw [Body.mutual_next_fail hg', Body.mutual_next_fail hm]; rfl, ?_⟩
      intro _ _ _ _ h1
      rw [Body.mutual_next_fail hm] at h1
      cases h1
    | diverge =>
      obtain ⟨n, g', hn, hsh, -, -⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      have hg' := MNext.eq_diverge_of_shownM (hsh.trans (by simp [hm, MNext.shownM]))
      refine ⟨n, _, hn.mutual k', by rw [Body.mutual_next_diverge hg', Body.mutual_next_diverge hm]; rfl, ?_⟩
      intro _ _ _ _ h1
      rw [Body.mutual_next_diverge hm] at h1
      cases h1
    | unwind e =>
      obtain ⟨n, g', hn, hsh, -, -⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      have hg' := MNext.eq_unwind_of_shownM (e := e) (hsh.trans (by simp [hm, MNext.shownM]))
      refine ⟨n, _, hn.mutual k', by rw [Body.mutual_next_unwind hg', Body.mutual_next_unwind hm]; rfl, ?_⟩
      intro _ _ _ _ h1
      rw [Body.mutual_next_unwind hm] at h1
      cases h1
    | abort e =>
      obtain ⟨n, g', hn, hsh, -, -⟩ := (S c a).shown hR (by simp [hm, MNext.shownM])
      have hg' := MNext.eq_abort_of_shownM (e := e) (hsh.trans (by simp [hm, MNext.shownM]))
      refine ⟨n, _, hn.mutual k', by rw [Body.mutual_next_abort hg', Body.mutual_next_abort hm]; rfl, ?_⟩
      intro _ _ _ _ h1
      rw [Body.mutual_next_abort hm] at h1
      cases h1

/-- Blocks whose members simulate each other in both directions, from related entries, admit the same histories. -/
theorem Body.SameHistories.mutual {M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {Rm : ∀ i x, (M i x).Frame → (M' i x).Frame → Prop} (S : ∀ i x, MBody.Simulation (M i x) (M' i x) (Rm i x))
    (S' : ∀ i x, MBody.Simulation (M' i x) (M i x) fun f' f => Rm i x f f')
    (hentry : ∀ i x, Rm i x (M i x).entry (M' i x).entry) (i₀ : I) (x₀ : In i₀) :
    Body.SameHistories (Body.mutual M i₀ x₀) (Body.mutual M' i₀ x₀) :=
  Body.SameHistories.of_simulation (Body.Simulation.mutual S hentry)
    ((Body.Simulation.mutual S' hentry).of_iff fun _ _ => (Body.MutualRel.flip_iff _ _).symm)
    ⟨i₀, x₀, _, _, .nil, .nil, rfl, rfl, hentry i₀ x₀, .nil⟩

end Mutual

/-! ### Lockstep relations -/

/-- Two steps in lockstep: both silent to related frames, or both showing the same with related resumptions. -/
def Next.Lockstep {F G : Type} (R : F → G → Prop) (u : Next Generated.signature F α)
    (v : Next Generated.signature G α) : Prop :=
  (∃ x₁ y₁, u = .reduce x₁ ∧ v = .reduce y₁ ∧ R x₁ y₁) ∨
    (u.shown ≠ none ∧ v.shown = u.shown ∧ ∀ k a r r', u = .read k a r → v = .read k a r' → ∀ w, R (r w) (r' w))

/-- Bodies whose related frames step in lockstep, from related entries, admit the same histories. -/
theorem Body.SameHistories.of_lockstep {b b' : Body Generated.signature α} (R : b.Frame → b'.Frame → Prop)
    (h : ∀ x y, R x y → Next.Lockstep R (b.next x) (b'.next y)) (hentry : R b.entry b'.entry) :
    Body.SameHistories b b' := by
  refine Body.SameHistories.of_simulation (R := R) ⟨?_, ?_⟩ ⟨?_, ?_⟩ hentry
  · intro x y x₁ hR hx
    rcases h x y hR with ⟨x₂, y₁, hx', hy, hR₁⟩ | ⟨hs, -, -⟩
    · rw [hx] at hx'
      cases hx'
      exact ⟨1, y₁, .step hy (.refl _), hR₁⟩
    · rw [hx] at hs
      simp [Next.shown] at hs
  · intro x y hR hs
    rcases h x y hR with ⟨x₂, y₁, hx', -, -⟩ | ⟨-, hsh, hres⟩
    · rw [hx'] at hs
      simp [Next.shown] at hs
    · exact ⟨0, y, .refl _, hsh, hres⟩
  · intro y x y₁ hR hy
    rcases h x y hR with ⟨x₁, y₂, hx, hy', hR₁⟩ | ⟨hs, hsh, -⟩
    · rw [hy] at hy'
      cases hy'
      exact ⟨1, x₁, .step hx (.refl _), hR₁⟩
    · exact absurd (by rw [← hsh, hy]; rfl) hs
  · intro y x hR hs
    rcases h x y hR with ⟨x₁, y₂, -, hy', -⟩ | ⟨-, hsh, hres⟩
    · rw [hy'] at hs
      simp [Next.shown] at hs
    · exact ⟨0, x, .refl _, hsh.symm, fun k a r r' h1 h2 w => hres k a r' r h2 h1 w⟩

section MBodyRules

variable {I : Type} {In Out : I → Type}

/-- Two local steps in lockstep: both silent to related frames, or both showing the same with related resumptions. -/
def MNext.Lockstep {F G : Type} (R : F → G → Prop) (u : MNext Generated.signature I In Out F α)
    (v : MNext Generated.signature I In Out G α) : Prop :=
  (∃ x₁ y₁, u = .reduce x₁ ∧ v = .reduce y₁ ∧ R x₁ y₁) ∨
    (u.shownM ≠ none ∧ v.shownM = u.shownM ∧
      (∀ k a r r', u = .read k a r → v = .read k a r' → ∀ w, R (r w) (r' w)) ∧
      (∀ j a r r', u = .call j a r → v = .call j a r' → ∀ w, R (r w) (r' w)))

theorem MBody.Simulation.of_lockstep {m m' : MBody Generated.signature I In Out α} (R : m.Frame → m'.Frame → Prop)
    (h : ∀ x y, R x y → MNext.Lockstep R (m.next x) (m'.next y)) :
    MBody.Simulation m m' R ∧ MBody.Simulation m' m fun y x => R x y := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x y x₁ hR hx
    rcases h x y hR with ⟨x₂, y₁, hx', hy, hR₁⟩ | ⟨hs, -, -⟩
    · rw [hx] at hx'
      cases hx'
      exact ⟨1, y₁, .step hy (.refl _), hR₁⟩
    · rw [hx] at hs
      simp [MNext.shownM] at hs
  · intro x y hR hs
    rcases h x y hR with ⟨x₂, y₁, hx', -, -⟩ | ⟨-, hsh, hres, hcall⟩
    · rw [hx'] at hs
      simp [MNext.shownM] at hs
    · exact ⟨0, y, .refl _, hsh, hres, hcall⟩
  · intro y x y₁ hR hy
    rcases h x y hR with ⟨x₁, y₂, hx, hy', hR₁⟩ | ⟨hs, hsh, -⟩
    · rw [hy] at hy'
      cases hy'
      exact ⟨1, x₁, .step hx (.refl _), hR₁⟩
    · exact absurd (by rw [← hsh, hy]; rfl) hs
  · intro y x hR hs
    rcases h x y hR with ⟨x₁, y₂, -, hy', -⟩ | ⟨-, hsh, hres, hcall⟩
    · rw [hy'] at hs
      simp [MNext.shownM] at hs
    · exact ⟨0, x, .refl _, hsh.symm, fun k a r r' h1 h2 w => hres k a r' r h2 h1 w,
        fun j a r r' h1 h2 w => hcall j a r' r h2 h1 w⟩

theorem MBody.Simulation.refl (m : MBody Generated.signature I In Out α) : MBody.Simulation m m Eq := by
  refine (MBody.Simulation.of_lockstep Eq ?_).1
  rintro x _ rfl
  cases hx : m.next x with
  | reduce x₁ => exact .inl ⟨x₁, x₁, rfl, rfl, rfl⟩
  | read k a r =>
    exact .inr ⟨by simp [MNext.shownM], rfl, fun _ _ _ _ h1 h2 _ => (by cases h1; cases h2; rfl),
      fun _ _ _ _ h1 => (by cases h1)⟩
  | call j a r =>
    exact .inr ⟨by simp [MNext.shownM], rfl, fun _ _ _ _ h1 => (by cases h1),
      fun _ _ _ _ h1 h2 _ => (by cases h1; cases h2; rfl)⟩
  | _ => exact .inr ⟨by simp [MNext.shownM], rfl, fun _ _ _ _ h1 => (by cases h1), fun _ _ _ _ h1 => (by cases h1)⟩

theorem MBody.ReducesN.trans {m : MBody Generated.signature I In Out α} {k : Nat} {f g : m.Frame}
    (h₁ : MBody.ReducesN m k f g) : ∀ {n : Nat} {h : m.Frame}, MBody.ReducesN m n g h → MBody.ReducesN m (n + k) f h := by
  induction h₁ with
  | refl => exact fun h₂ => h₂
  | step hf _ ih => exact fun h₂ => .step hf (ih h₂)

theorem MBody.ReducesN.snoc {m : MBody Generated.signature I In Out α} {n : Nat} {f g g' : m.Frame}
    (h : MBody.ReducesN m n f g) (hg : m.next g = .reduce g') : MBody.ReducesN m (n + 1) f g' := by
  induction h with
  | refl => exact .step hg (.refl _)
  | step hf _ ih => exact .step hf (ih hg)

/-- A simulation carries a run of silent steps to a run of the other body ending at a related frame. -/
theorem MBody.Simulation.path {m m' : MBody Generated.signature I In Out α} {R : m.Frame → m'.Frame → Prop}
    (S : MBody.Simulation m m' R) {n : Nat} {f f₁ : m.Frame} (r : MBody.ReducesN m n f f₁) :
    ∀ {f'}, R f f' → ∃ n' f₁', MBody.ReducesN m' n' f' f₁' ∧ R f₁ f₁' := by
  induction r with
  | refl => exact fun hR => ⟨0, _, .refl _, hR⟩
  | step hf _ ih =>
    intro f' hR
    obtain ⟨k, f₂', hk, hR₂⟩ := S.silent hR hf
    obtain ⟨n', f₁', hn', hR₁⟩ := ih hR₂
    exact ⟨n' + k, f₁', hk.trans hn', hR₁⟩

theorem MBody.Simulation.trans {m₁ m₂ m₃ : MBody Generated.signature I In Out α} {R : m₁.Frame → m₂.Frame → Prop}
    {R' : m₂.Frame → m₃.Frame → Prop} (S : MBody.Simulation m₁ m₂ R) (S' : MBody.Simulation m₂ m₃ R') :
    MBody.Simulation m₁ m₃ fun x z => ∃ y, R x y ∧ R' y z where
  silent := by
    rintro x z x₁ ⟨y, hR, hR'⟩ hx
    obtain ⟨n, y₁, hn, hR₁⟩ := S.silent hR hx
    obtain ⟨n', z₁, hn', hR₁'⟩ := S'.path hn hR'
    exact ⟨n', z₁, hn', y₁, hR₁, hR₁'⟩
  shown := by
    rintro x z ⟨y, hR, hR'⟩ hs
    obtain ⟨n, g₂, hn, hsh, hres, hcall⟩ := S.shown hR hs
    obtain ⟨n', z₂, hn', hR₂'⟩ := S'.path hn hR'
    obtain ⟨n'', g₃, hn'', hsh', hres', hcall'⟩ := S'.shown hR₂' (by rw [hsh]; exact hs)
    refine ⟨n'' + n', g₃, hn'.trans hn'', hsh'.trans hsh, ?_, ?_⟩
    · intro k a r r'' h1 h3 w
      obtain ⟨r', h2⟩ := MNext.eq_read_of_shownM (k := k) (a := a) (by rw [hsh, h1]; rfl)
      exact ⟨r' w, hres k a r r' h1 h2 w, hres' k a r' r'' h2 h3 w⟩
    · intro j a r r'' h1 h3 w
      obtain ⟨r', h2⟩ := MNext.eq_call_of_shownM (j := j) (a := a) (by rw [hsh, h1]; rfl)
      exact ⟨r' w, hcall j a r r' h1 h2 w, hcall' j a r' r'' h2 h3 w⟩

theorem MBody.Simulation.of_iff {m m' : MBody Generated.signature I In Out α} {R R' : m.Frame → m'.Frame → Prop}
    (S : MBody.Simulation m m' R) (h : ∀ f f', R' f f' ↔ R f f') : MBody.Simulation m m' R' where
  silent := fun hR hf => by
    obtain ⟨n, f₁', hn, hR₁⟩ := S.silent ((h _ _).1 hR) hf
    exact ⟨n, f₁', hn, (h _ _).2 hR₁⟩
  shown := fun hR hs => by
    obtain ⟨n, g', hn, hsh, hres, hcall⟩ := S.shown ((h _ _).1 hR) hs
    exact ⟨n, g', hn, hsh, fun k a r r' h1 h2 v => (h _ _).2 (hres k a r r' h1 h2 v),
      fun j a r r' h1 h2 v => (h _ _).2 (hcall j a r r' h1 h2 v)⟩

/-- What a body's step shows its group, as a local step. -/
def Shown.toM : Shown α → MShown I In α
  | .read k a => .read k a
  | .done v => .done v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e
  | .silent => .diverge

theorem Next.shownM_toMNext {F : Type} (x : Next Generated.signature F α) :
    (x.toMNext (I := I) (In := In) (Out := Out)).shownM = x.shown.map Shown.toM := by
  cases x <;> rfl

theorem Next.toMNext_eq_read {F : Type} {x : Next Generated.signature F α} {k : Generated.signature.Site}
    {a : Generated.signature.Arg k} {r : Generated.signature.Reply k → F}
    (h : x.toMNext (I := I) (In := In) (Out := Out) = .read k a r) : x = .read k a r := by
  cases x with
  | read => cases h; rfl
  | _ => cases h

theorem Next.toMNext_ne_call {F : Type} {x : Next Generated.signature F α} {j : I} {a : In j} {r : Out j → F} :
    x.toMNext (I := I) (In := In) (Out := Out) ≠ .call j a r := by
  cases x <;> (intro h; cases h)

theorem Body.ReducesN.ofBody {b : Body Generated.signature α} {n : Nat} {f g : b.Frame} (r : Body.ReducesN b n f g) :
    MBody.ReducesN (MBody.ofBody (I := I) (In := In) (Out := Out) b) n f g := by
  induction r with
  | refl => exact .refl _
  | step hf _ ih => exact .step (by change (Next.toMNext _ : MNext Generated.signature I In Out _ _) = _; rw [hf]; rfl) ih

/-- A simulation of bodies is one of their embeddings into a group. -/
theorem Body.Simulation.ofBody {b b' : Body Generated.signature α} {R : b.Frame → b'.Frame → Prop}
    (S : Body.Simulation b b' R) :
    MBody.Simulation (MBody.ofBody (I := I) (In := In) (Out := Out) b) (MBody.ofBody b') R where
  silent := fun {f _ f₁} hR hf => by
    have hf' : b.next f = .reduce f₁ := by
      change (b.next f).toMNext = _ at hf
      cases hb : b.next f <;> rw [hb] at hf <;> cases hf
      rfl
    obtain ⟨n, f₁', hn, hR₁⟩ := S.silent hR hf'
    exact ⟨n, f₁', hn.ofBody, hR₁⟩
  shown := fun {f _} hR hs => by
    have hs' : (b.next f).shown ≠ none := by
      intro hn
      apply hs
      change (Next.toMNext (b.next f) : MNext Generated.signature I In Out _ _).shownM = none
      rw [Next.shownM_toMNext, hn]
      rfl
    obtain ⟨n, g', hn, hsh, hres⟩ := S.shown hR hs'
    refine ⟨n, g', hn.ofBody, ?_, ?_, ?_⟩
    · change (Next.toMNext (b'.next g') : MNext Generated.signature I In Out _ _).shownM =
        (Next.toMNext (b.next f) : MNext Generated.signature I In Out _ _).shownM
      rw [Next.shownM_toMNext, Next.shownM_toMNext, hsh]
    · intro k a r r' h1 h2 v
      exact hres k a r r' (Next.toMNext_eq_read h1) (Next.toMNext_eq_read h2) v
    · intro j a r r' h1
      exact absurd h1 Next.toMNext_ne_call


theorem MNext.shownM_translate {F G : Type} (φ : F → G) (x : MNext Generated.signature I In Out F α) :
    (x.translate φ MNext.done).shownM = x.shownM := by
  cases x <;> rfl

/-- What a first part shows inside a local bind: its finish is the bind's silent step into the continuation. -/
def MShown.inFirst : Option (MShown I In α) → Option (MShown I In β)
  | some (.read k a) => some (.read k a)
  | some (.call j a) => some (.call j a)
  | some (.done _) => none
  | some (.fail e) => some (.fail e)
  | some .diverge => some .diverge
  | some (.unwind e) => some (.unwind e)
  | some (.abort e) => some (.abort e)
  | none => none

theorem MNext.shownM_translate_first {F G : Type} (φ : F → G) (ψ : α → G) (x : MNext Generated.signature I In Out F α) :
    (x.translate (β := β) φ (fun v => .reduce (ψ v))).shownM = MShown.inFirst x.shownM := by
  cases x <;> rfl

theorem MNext.translate_eq_reduce {F G : Type} {φ : F → G} {x : MNext Generated.signature I In Out F α} {y : G}
    (h : x.translate φ MNext.done = .reduce y) : ∃ x₀, x = .reduce x₀ ∧ y = φ x₀ := by
  cases x with
  | reduce x₀ => cases h; exact ⟨x₀, rfl, rfl⟩
  | _ => cases h

theorem MNext.translate_first_eq_reduce {F G : Type} {φ : F → G} {ψ : α → G} {x : MNext Generated.signature I In Out F α}
    {y : G} (h : x.translate (β := β) φ (fun v => .reduce (ψ v)) = .reduce y) :
    (∃ x₀, x = .reduce x₀ ∧ y = φ x₀) ∨ (∃ v, x = .done v ∧ y = ψ v) := by
  cases x with
  | reduce x₀ => cases h; exact .inl ⟨x₀, rfl, rfl⟩
  | done v => cases h; exact .inr ⟨v, rfl, rfl⟩
  | _ => cases h

theorem MNext.translate_eq_read {F G : Type} {φ : F → G} {x : MNext Generated.signature I In Out F α}
    {k : Generated.signature.Site} {a : Generated.signature.Arg k} {res : Generated.signature.Reply k → G}
    (h : x.translate φ MNext.done = .read k a res) : ∃ res₀, x = .read k a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | read k' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

theorem MNext.translate_first_eq_read {F G : Type} {φ : F → G} {ψ : α → G} {x : MNext Generated.signature I In Out F α}
    {k : Generated.signature.Site} {a : Generated.signature.Arg k} {res : Generated.signature.Reply k → G}
    (h : x.translate (β := β) φ (fun v => .reduce (ψ v)) = .read k a res) :
    ∃ res₀, x = .read k a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | read k' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

theorem MNext.translate_eq_call {F G : Type} {φ : F → G} {x : MNext Generated.signature I In Out F α} {j : I}
    {a : In j} {res : Out j → G} (h : x.translate φ MNext.done = .call j a res) :
    ∃ res₀, x = .call j a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | call j' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

theorem MNext.translate_first_eq_call {F G : Type} {φ : F → G} {ψ : α → G} {x : MNext Generated.signature I In Out F α}
    {j : I} {a : In j} {res : Out j → G} (h : x.translate (β := β) φ (fun v => .reduce (ψ v)) = .call j a res) :
    ∃ res₀, x = .call j a res₀ ∧ res = φ ∘ res₀ := by
  cases x with
  | call j' a' r => cases h; exact ⟨r, rfl, rfl⟩
  | _ => cases h

section MBind

variable {m m' : MBody Generated.signature I In Out α} {g g' : α → MBody Generated.signature I In Out β}

theorem MBody.bind_next_inl {σ : Signature} (m : MBody σ I In Out α) (g : α → MBody σ I In Out β) (f : m.Frame) :
    (m.bind g).next (Sum.inl f) = (m.next f).translate Sum.inl (fun a => .reduce (Sum.inr ⟨a, (g a).entry⟩)) :=
  rfl

theorem MBody.bind_next_inr {σ : Signature} (m : MBody σ I In Out α) (g : α → MBody σ I In Out β) (a : α)
    (h : (g a).Frame) : (m.bind g).next (Sum.inr ⟨a, h⟩) = ((g a).next h).translate (fun f' => Sum.inr ⟨a, f'⟩) .done :=
  rfl

theorem MBody.bind_shownM_inl (m : MBody Generated.signature I In Out α) (g : α → MBody Generated.signature I In Out β)
    (f : m.Frame) : ((m.bind g).next (Sum.inl f)).shownM = MShown.inFirst (m.next f).shownM :=
  MNext.shownM_translate_first _ _ _

theorem MBody.bind_shownM_inr (m : MBody Generated.signature I In Out α) (g : α → MBody Generated.signature I In Out β)
    (a : α) (h : (g a).Frame) : ((m.bind g).next (Sum.inr ⟨a, h⟩)).shownM = ((g a).next h).shownM :=
  MNext.shownM_translate _ _

theorem MBody.ReducesN.bind_inl {n : Nat} {f f₁ : m.Frame} (h : MBody.ReducesN m n f f₁) :
    MBody.ReducesN (m.bind g) n (Sum.inl f) (Sum.inl f₁) := by
  induction h with
  | refl => exact .refl _
  | step hf _ ih => exact .step (by rw [MBody.bind_next_inl, hf]; rfl) ih

theorem MBody.ReducesN.bind_inr {a : α} {n : Nat} {h h₁ : (g a).Frame} (r : MBody.ReducesN (g a) n h h₁) :
    MBody.ReducesN (m.bind g) n (Sum.inr ⟨a, h⟩) (Sum.inr ⟨a, h₁⟩) := by
  induction r with
  | refl => exact .refl _
  | step hf _ ih => exact .step (by rw [MBody.bind_next_inr, hf]; rfl) ih

/-- Frames of two local binds related in their first parts, or at one value in their continuations. -/
def MBody.BindRel (R₁ : m.Frame → m'.Frame → Prop) (R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop)
    (x : (m.bind g).Frame) (x' : (m'.bind g').Frame) : Prop :=
  (∃ f f', x = Sum.inl f ∧ x' = Sum.inl f' ∧ R₁ f f') ∨
    (∃ v h h', x = Sum.inr ⟨v, h⟩ ∧ x' = Sum.inr ⟨v, h'⟩ ∧ R₂ v h h')

theorem MBody.Simulation.bind {R₁ : m.Frame → m'.Frame → Prop} {R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop}
    (S₁ : MBody.Simulation m m' R₁) (S₂ : ∀ v, MBody.Simulation (g v) (g' v) (R₂ v))
    (hentry : ∀ v, R₂ v (g v).entry (g' v).entry) :
    MBody.Simulation (m.bind g) (m'.bind g') (MBody.BindRel R₁ R₂) where
  silent := by
    intro x x' x₁ hR hx
    rcases hR with ⟨f, f', rfl, rfl, hR⟩ | ⟨v, h, h', rfl, rfl, hR⟩
    · rw [MBody.bind_next_inl] at hx
      rcases MNext.translate_first_eq_reduce hx with ⟨f₁, hf, rfl⟩ | ⟨w, hf, rfl⟩
      · obtain ⟨n, f₁', hn, hR₁⟩ := S₁.silent hR hf
        exact ⟨n, Sum.inl f₁', hn.bind_inl, .inl ⟨f₁, f₁', rfl, rfl, hR₁⟩⟩
      · obtain ⟨n, g₀', hn, hsh, -⟩ := S₁.shown hR (by simp [hf, MNext.shownM])
        rw [hf] at hsh
        have hg₀' := MNext.eq_done_of_shownM hsh
        refine ⟨n + 1, Sum.inr ⟨w, (g' w).entry⟩, hn.bind_inl.snoc ?_, .inr ⟨w, _, _, rfl, rfl, hentry w⟩⟩
        rw [MBody.bind_next_inl, hg₀']
        rfl
    · rw [MBody.bind_next_inr] at hx
      obtain ⟨h₁, hh, rfl⟩ := MNext.translate_eq_reduce hx
      obtain ⟨n, h₁', hn, hR₂⟩ := (S₂ v).silent hR hh
      exact ⟨n, Sum.inr ⟨v, h₁'⟩, hn.bind_inr, .inr ⟨v, h₁, h₁', rfl, rfl, hR₂⟩⟩
  shown := by
    intro x x' hR hs
    rcases hR with ⟨f, f', rfl, rfl, hR⟩ | ⟨v, h, h', rfl, rfl, hR⟩
    · have hs₁ : (m.next f).shownM ≠ none := by
        intro hn
        apply hs
        simp only [MBody.bind_shownM_inl, hn, MShown.inFirst]
      obtain ⟨n, g₀', hn, hsh, hres, hcall⟩ := S₁.shown hR hs₁
      refine ⟨n, Sum.inl g₀', hn.bind_inl, ?_, ?_, ?_⟩
      · rw [MBody.bind_shownM_inl, MBody.bind_shownM_inl, hsh]
      · intro k a res res' h1 h2 w
        rw [MBody.bind_next_inl] at h1 h2
        obtain ⟨r, hr, rfl⟩ := MNext.translate_first_eq_read h1
        obtain ⟨r', hr', rfl⟩ := MNext.translate_first_eq_read h2
        exact .inl ⟨_, _, rfl, rfl, hres k a r r' hr hr' w⟩
      · intro j a res res' h1 h2 w
        rw [MBody.bind_next_inl] at h1 h2
        obtain ⟨r, hr, rfl⟩ := MNext.translate_first_eq_call h1
        obtain ⟨r', hr', rfl⟩ := MNext.translate_first_eq_call h2
        exact .inl ⟨_, _, rfl, rfl, hcall j a r r' hr hr' w⟩
    · have hs₂ : ((g v).next h).shownM ≠ none := by
        intro hn
        apply hs
        rw [MBody.bind_shownM_inr, hn]
      obtain ⟨n, h₀', hn, hsh, hres, hcall⟩ := (S₂ v).shown hR hs₂
      refine ⟨n, Sum.inr ⟨v, h₀'⟩, hn.bind_inr, ?_, ?_, ?_⟩
      · rw [MBody.bind_shownM_inr, MBody.bind_shownM_inr, hsh]
      · intro k a res res' h1 h2 w
        rw [MBody.bind_next_inr] at h1 h2
        obtain ⟨r, hr, rfl⟩ := MNext.translate_eq_read h1
        obtain ⟨r', hr', rfl⟩ := MNext.translate_eq_read h2
        exact .inr ⟨v, _, _, rfl, rfl, hres k a r r' hr hr' w⟩
      · intro j a res res' h1 h2 w
        rw [MBody.bind_next_inr] at h1 h2
        obtain ⟨r, hr, rfl⟩ := MNext.translate_eq_call h1
        obtain ⟨r', hr', rfl⟩ := MNext.translate_eq_call h2
        exact .inr ⟨v, _, _, rfl, rfl, hcall j a r r' hr hr' w⟩

theorem MBody.BindRel.flip_iff {R₁ : m.Frame → m'.Frame → Prop} {R₂ : ∀ v, (g v).Frame → (g' v).Frame → Prop}
    (x : (m.bind g).Frame) (x' : (m'.bind g').Frame) :
    MBody.BindRel (fun f' f => R₁ f f') (fun v h' h => R₂ v h h') x' x ↔ MBody.BindRel R₁ R₂ x x' := by
  constructor
  · rintro (⟨f', f, h1, h2, h3⟩ | ⟨v, h', h, h1, h2, h3⟩)
    · exact .inl ⟨f, f', h2, h1, h3⟩
    · exact .inr ⟨v, h, h', h2, h1, h3⟩
  · rintro (⟨f, f', h1, h2, h3⟩ | ⟨v, h, h', h1, h2, h3⟩)
    · exact .inl ⟨f', f, h2, h1, h3⟩
    · exact .inr ⟨v, h', h, h2, h1, h3⟩

end MBind

/-- Local bodies whose frames map into another's, step for step, simulate it in both directions. -/
theorem MBody.Simulation.of_map {m m' : MBody Generated.signature I In Out α} (F : m'.Frame → m.Frame)
    (hnext : ∀ y, m.next (F y) = (m'.next y).translate F .done) :
    MBody.Simulation m m' (fun x y => x = F y) ∧ MBody.Simulation m' m fun y x => x = F y := by
  refine MBody.Simulation.of_lockstep _ ?_
  rintro x y rfl
  rw [hnext]
  cases hy : m'.next y with
  | reduce y₁ => exact .inl ⟨F y₁, y₁, rfl, rfl, rfl⟩
  | read k a r =>
    exact .inr ⟨by simp [MNext.translate, MNext.shownM], rfl, fun _ _ _ _ h1 h2 _ => (by cases h1; cases h2; rfl),
      fun _ _ _ _ h1 => (by cases h1)⟩
  | call j a r =>
    exact .inr ⟨by simp [MNext.translate, MNext.shownM], rfl, fun _ _ _ _ h1 => (by cases h1),
      fun _ _ _ _ h1 h2 _ => (by cases h1; cases h2; rfl)⟩
  | _ =>
    exact .inr ⟨by simp [MNext.translate, MNext.shownM], rfl, fun _ _ _ _ h1 => (by cases h1),
      fun _ _ _ _ h1 => (by cases h1)⟩

end MBodyRules


/-! ### Expanding local bodies and mutual blocks -/

section MExpand

variable {I : Type} {In Out : I → Type} {σ : Signature} {R : Type}

/-- The frames of an expanded local body: the local frame, or an operation in progress with the local continuation. -/
inductive MExpandFrame (m : MBody σ I In Out R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    Type where
  | caller (f : m.Frame)
  | inOp (k : σ.Site) (a : σ.Arg k) (resume : σ.Reply k → m.Frame) (g : (op k a).Frame)

/-- The step of a local expansion at a caller frame: a read starts its operation, a call stays a call. -/
def MNext.expandCaller {F G : Type} (enter : (k : σ.Site) → σ.Arg k → (σ.Reply k → F) → G) (frame : F → G) :
    MNext σ I In Out F R → MNext Generated.signature I In Out G R
  | .reduce f' => .reduce (frame f')
  | .read k a resume => .reduce (enter k a resume)
  | .call j a resume => .call j a fun v => frame (resume v)
  | .done v => .done v
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

/-- Interpret each read of a local body by the body `op k a`; calls within the group stay calls. -/
def MBody.expand (m : MBody σ I In Out R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody Generated.signature I In Out R where
  Frame := MExpandFrame m op
  entry := .caller m.entry
  next
    | .caller f => (m.next f).expandCaller (fun k a resume => .inOp k a resume (op k a).entry) .caller
    | .inOp k a resume g =>
      ((op k a).next g).toMNext.translate (.inOp k a resume) fun v => .reduce (.caller (resume v))

/-- The frames of a body's expansion as those of the embedded body's local expansion. -/
def MBody.expandOfBodyFrame (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    (MBody.ofBody (I := I) (In := In) (Out := Out) (b.expand op)).Frame →
      ((MBody.ofBody (I := I) (In := In) (Out := Out) b).expand op).Frame
  | .caller f => .caller f
  | .inOp k a resume g => .inOp k a resume g

/-- An embedded body's local expansion steps as the embedding of its expansion. -/
theorem MBody.expand_ofBody (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Simulation ((MBody.ofBody (I := I) (In := In) (Out := Out) b).expand op) (MBody.ofBody (b.expand op))
        (fun x y => x = MBody.expandOfBodyFrame b op y) ∧
      MBody.Simulation (MBody.ofBody (b.expand op)) ((MBody.ofBody (I := I) (In := In) (Out := Out) b).expand op)
        fun y x => x = MBody.expandOfBodyFrame b op y := by
  refine MBody.Simulation.of_map _ ?_
  rintro (f | ⟨k, a, resume, g⟩)
  · change (Next.toMNext (b.next f)).expandCaller _ _ = (Next.toMNext ((b.expand op).next (.caller f))).translate _ _
    rw [Body.expand_next_caller]
    cases b.next f <;> rfl
  · change (Next.toMNext ((op k a).next g)).translate _ _ =
      (Next.toMNext ((b.expand op).next (.inOp k a resume g))).translate _ _
    rw [Body.expand_next_inOp]
    cases (op k a).next g <;> rfl

/-- The frames of a local bind's expansion, from those of the bind of the expansions. -/
def MBody.expandBindFrame {β : Type} (m : MBody σ I In Out R) (g : R → MBody σ I In Out β)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    ((m.expand op).bind fun v => (g v).expand op).Frame → ((m.bind g).expand op).Frame
  | .inl (.caller f) => .caller (Sum.inl f)
  | .inl (.inOp k a res h) => .inOp k a (fun r => Sum.inl (res r)) h
  | .inr ⟨v, .caller h⟩ => .caller (Sum.inr ⟨v, h⟩)
  | .inr ⟨v, .inOp k a res h⟩ => .inOp k a (fun r => Sum.inr ⟨v, res r⟩) h

/-- A local bind's expansion steps as the bind of the expansions. -/
theorem MBody.expand_bind {β : Type} (m : MBody σ I In Out R) (g : R → MBody σ I In Out β)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Simulation ((m.bind g).expand op) ((m.expand op).bind fun v => (g v).expand op)
        (fun x y => x = MBody.expandBindFrame m g op y) ∧
      MBody.Simulation ((m.expand op).bind fun v => (g v).expand op) ((m.bind g).expand op)
        fun y x => x = MBody.expandBindFrame m g op y := by
  refine MBody.Simulation.of_map _ ?_
  rintro ((f | ⟨k, a, res, h⟩) | ⟨v, (f | ⟨k, a, res, h⟩)⟩)
  · change ((m.next f).translate Sum.inl _).expandCaller _ _ = (((m.next f).expandCaller _ _).translate Sum.inl _).translate _ _
    cases m.next f <;> rfl
  · change (Next.toMNext ((op k a).next h)).translate _ _ =
      (((Next.toMNext ((op k a).next h)).translate _ _).translate Sum.inl _).translate _ _
    cases (op k a).next h <;> rfl
  · change (((g v).next f).translate _ MNext.done).expandCaller _ _ =
      ((((g v).next f).expandCaller _ _).translate _ MNext.done).translate _ _
    cases (g v).next f <;> rfl
  · change (Next.toMNext ((op k a).next h)).translate _ _ =
      (((Next.toMNext ((op k a).next h)).translate _ _).translate _ MNext.done).translate _ _
    cases (op k a).next h <;> rfl

/-- A local call's expansion is the call. -/
theorem MBody.expand_call (j : I) (a : In j) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Simulation ((MBody.call (σ := σ) (Out := Out) j a).expand op) (MBody.call j a)
        (fun x y => x = MExpandFrame.caller (op := op) y) ∧
      MBody.Simulation (MBody.call j a) ((MBody.call (σ := σ) (Out := Out) j a).expand op)
        fun y x => x = MExpandFrame.caller (op := op) y := by
  refine MBody.Simulation.of_map _ ?_
  rintro (_ | _) <;> rfl

/-- A local condition's expansion is the condition of the expansions. -/
theorem MBody.expand_dite (c : Prop) [Decidable c] (t : c → MBody σ I In Out R) (e : ¬c → MBody σ I In Out R)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    (dite c t e).expand op = dite c (fun h => (t h).expand op) (fun h => (e h).expand op) := by
  by_cases h : c <;> simp only [h, ↓reduceDIte]

/-- A mutual block's step at a call frame, as a function of its member's local step. -/
def Body.mutualStep {σ : Signature} (M : ∀ i, In i → MBody σ I In Out (Out i)) {i₀ c : I} (a : In c)
    (k : Cont M i₀ c) : MNext σ I In Out (M c a).Frame (Out c) → Next σ (CallFrame M i₀) (Out i₀)
  | .reduce f' => .reduce ⟨c, a, f', k⟩
  | .read site a' resume => .read site a' fun reply => ⟨c, a, resume reply, k⟩
  | .call j arg' resume => .reduce ⟨j, arg', (M j arg').entry, .cons resume k⟩
  | .done v =>
    match c, a, k, v with
    | _, _, .nil, v => .done v
    | _, _, .cons resume tail, v => .reduce ⟨_, _, resume v, tail⟩
  | .fail e => .fail e
  | .diverge => .diverge
  | .unwind e => .unwind e
  | .abort e => .abort e

theorem Body.mutual_next_step {σ : Signature} (M : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) (x₀ : In i₀)
    {c : I} (a : In c) (f : (M c a).Frame) (k : Cont M i₀ c) :
    (Body.mutual M i₀ x₀).next ⟨c, a, f, k⟩ = Body.mutualStep M a k ((M c a).next f) := by
  dsimp only [Body.mutual]
  cases (M c a).next f with
  | done v => cases k <;> rfl
  | _ => rfl

/-- A call stack whose suspended callers are expanded. -/
def Cont.expand {M : ∀ i, In i → MBody σ I In Out (Out i)} {i₀ : I}
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    {c : I} → Cont M i₀ c → Cont (fun i x => (M i x).expand op) i₀ c
  | _, .nil => .nil
  | _, .cons r tail => .cons (fun v => .caller (r v)) (tail.expand op)

/-- A frame of a mutual block's expansion and the matching frame of the block of expanded members. -/
def Body.MutualExpandRel (M : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) (x₀ : In i₀)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k))
    (x : ((Body.mutual M i₀ x₀).expand op).Frame) (y : (Body.mutual (fun i x => (M i x).expand op) i₀ x₀).Frame) :
    Prop :=
  ∃ (c : I) (a : In c) (k : Cont M i₀ c),
    (∃ f, x = .caller (⟨c, a, f, k⟩ : CallFrame M i₀) ∧
      y = (⟨c, a, MExpandFrame.caller f, k.expand op⟩ : CallFrame (fun i x => (M i x).expand op) i₀)) ∨
    (∃ s a' r g, x = .inOp s a' (fun v => (⟨c, a, r v, k⟩ : CallFrame M i₀)) g ∧
      y = (⟨c, a, MExpandFrame.inOp s a' r g, k.expand op⟩ : CallFrame (fun i x => (M i x).expand op) i₀))

/-- A mutual block's expansion is the block of its expanded members. -/
theorem Body.expand_mutual (M : ∀ i, In i → MBody σ I In Out (Out i)) (i₀ : I) (x₀ : In i₀)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    Body.SameHistories ((Body.mutual M i₀ x₀).expand op) (Body.mutual (fun i x => (M i x).expand op) i₀ x₀) := by
  refine Body.SameHistories.of_lockstep (Body.MutualExpandRel M i₀ x₀ op) ?_ ⟨i₀, x₀, .nil, .inl ⟨_, rfl, rfl⟩⟩
  rintro x y ⟨c, a, k, ⟨f, rfl, rfl⟩ | ⟨s, a', r, g, rfl, rfl⟩⟩
  · have hL : ((Body.mutual M i₀ x₀).expand op).next (.caller ⟨c, a, f, k⟩) =
        Next.expandCaller (fun k a resume => ExpandFrame.inOp k a resume (op k a).entry) ExpandFrame.caller
          (Body.mutualStep M a k ((M c a).next f)) :=
      (Body.expand_next_caller _ op _).trans (congrArg _ (Body.mutual_next_step M i₀ x₀ a f k))
    have hR : (Body.mutual (fun i x => (M i x).expand op) i₀ x₀).next ⟨c, a, MExpandFrame.caller f, k.expand op⟩ =
        Body.mutualStep (fun i x => (M i x).expand op) a (k.expand op)
          (((M c a).next f).expandCaller (fun k a resume => MExpandFrame.inOp k a resume (op k a).entry)
            MExpandFrame.caller) :=
      Body.mutual_next_step _ i₀ x₀ a (MExpandFrame.caller f) (k.expand op)
    rw [hL, hR]
    cases (M c a).next f with
    | reduce f' => exact .inl ⟨_, _, rfl, rfl, c, a, k, .inl ⟨f', rfl, rfl⟩⟩
    | read s a' r => exact .inl ⟨_, _, rfl, rfl, c, a, k, .inr ⟨s, a', r, _, rfl, rfl⟩⟩
    | call j a' r => exact .inl ⟨_, _, rfl, rfl, j, a', .cons r k, .inl ⟨_, rfl, rfl⟩⟩
    | done v =>
      cases k with
      | nil => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
      | cons r tail => exact .inl ⟨_, _, rfl, rfl, _, _, tail, .inl ⟨_, rfl, rfl⟩⟩
    | fail e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | diverge => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | unwind e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | abort e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
  · have hL : ((Body.mutual M i₀ x₀).expand op).next
          (.inOp s a' (fun v => (⟨c, a, r v, k⟩ : CallFrame M i₀)) g) =
        ((op s a').next g).translate (ExpandFrame.inOp s a' fun v => (⟨c, a, r v, k⟩ : CallFrame M i₀))
          (fun v => .reduce (ExpandFrame.caller (⟨c, a, r v, k⟩ : CallFrame M i₀))) :=
      Body.expand_next_inOp _ op s a' _ g
    have hR : (Body.mutual (fun i x => (M i x).expand op) i₀ x₀).next ⟨c, a, MExpandFrame.inOp s a' r g, k.expand op⟩ =
        Body.mutualStep (fun i x => (M i x).expand op) a (k.expand op)
          ((Next.toMNext ((op s a').next g)).translate (MExpandFrame.inOp s a' r)
            fun v => .reduce (MExpandFrame.caller (r v))) :=
      Body.mutual_next_step _ i₀ x₀ a (MExpandFrame.inOp s a' r g) (k.expand op)
    rw [hL, hR]
    cases (op s a').next g with
    | reduce g' => exact .inl ⟨_, _, rfl, rfl, c, a, k, .inr ⟨s, a', r, g', rfl, rfl⟩⟩
    | read s' a'' r' =>
      refine .inr ⟨(by intro h; cases h), rfl, ?_⟩
      intro _ _ _ _ h1 h2 w
      cases h1
      cases h2
      exact ⟨c, a, k, .inr ⟨s, a', r, r' w, rfl, rfl⟩⟩
    | done w => exact .inl ⟨_, _, rfl, rfl, c, a, k, .inl ⟨r w, rfl, rfl⟩⟩
    | fail e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | diverge => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | unwind e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩
    | abort e => exact .inr ⟨(by intro h; cases h), rfl, fun _ _ _ _ h1 => (by cases h1)⟩

end MExpand


/-! ### Equivalent local bodies -/

section MEquiv

variable {I : Type} {In Out : I → Type}

/-- Two local bodies equivalent for their group: a relation of their frames that relates their entries and is a
simulation in both directions. -/
def MBody.Equiv (m m' : MBody Generated.signature I In Out α) : Prop :=
  ∃ R : m.Frame → m'.Frame → Prop, R m.entry m'.entry ∧ MBody.Simulation m m' R ∧ MBody.Simulation m' m fun y x => R x y

theorem MBody.Equiv.refl (m : MBody Generated.signature I In Out α) : MBody.Equiv m m :=
  ⟨Eq, rfl, MBody.Simulation.refl m, (MBody.Simulation.refl m).of_iff fun _ _ => eq_comm⟩

theorem MBody.Equiv.symm {m m' : MBody Generated.signature I In Out α} (h : MBody.Equiv m m') : MBody.Equiv m' m := by
  obtain ⟨R, he, S, S'⟩ := h
  exact ⟨fun y x => R x y, he, S', S⟩

theorem MBody.Equiv.trans {m₁ m₂ m₃ : MBody Generated.signature I In Out α} (h₁ : MBody.Equiv m₁ m₂)
    (h₂ : MBody.Equiv m₂ m₃) : MBody.Equiv m₁ m₃ := by
  obtain ⟨R, he, S, S'⟩ := h₁
  obtain ⟨R', he', T, T'⟩ := h₂
  exact ⟨fun x z => ∃ y, R x y ∧ R' y z, ⟨_, he, he'⟩, S.trans T,
    (T'.trans S').of_iff fun _ _ => ⟨fun ⟨y, h, h'⟩ => ⟨y, h', h⟩, fun ⟨y, h', h⟩ => ⟨y, h, h'⟩⟩⟩

theorem MBody.Equiv.bind {m m' : MBody Generated.signature I In Out α} {g g' : α → MBody Generated.signature I In Out β}
    (h : MBody.Equiv m m') (hg : ∀ v, MBody.Equiv (g v) (g' v)) : MBody.Equiv (m.bind g) (m'.bind g') := by
  obtain ⟨R₁, h₁, S₁, S₁'⟩ := h
  choose R₂ h₂ S₂ S₂' using hg
  exact ⟨MBody.BindRel R₁ R₂, .inl ⟨_, _, rfl, rfl, h₁⟩, MBody.Simulation.bind S₁ S₂ h₂,
    (MBody.Simulation.bind S₁' S₂' h₂).of_iff fun _ _ => (MBody.BindRel.flip_iff _ _).symm⟩

theorem MBody.Equiv.dite {c : Prop} [Decidable c] {t t' : c → MBody Generated.signature I In Out α}
    {e e' : ¬c → MBody Generated.signature I In Out α} (ht : ∀ h, MBody.Equiv (t h) (t' h))
    (he : ∀ h, MBody.Equiv (e h) (e' h)) : MBody.Equiv (dite c t e) (dite c t' e') := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

theorem MBody.Equiv.of_map {m m' : MBody Generated.signature I In Out α} (F : m'.Frame → m.Frame)
    (hentry : F m'.entry = m.entry) (hnext : ∀ y, m.next (F y) = (m'.next y).translate F .done) : MBody.Equiv m m' :=
  ⟨fun x y => x = F y, hentry.symm, (MBody.Simulation.of_map F hnext).1, (MBody.Simulation.of_map F hnext).2⟩

/-- Bodies admitting the same histories are equivalent embedded in a group. -/
theorem MBody.Equiv.ofBody {b b' : Body Generated.signature α} (h : Body.SameHistories b b') :
    MBody.Equiv (MBody.ofBody (I := I) (In := In) (Out := Out) b) (MBody.ofBody b') :=
  ⟨Body.FrameSame b b', h, Body.FrameSame.simulation.ofBody, Body.FrameSame.simulation_symm.ofBody⟩

/-- An embedded bind is the bind of the embeddings. -/
theorem MBody.Equiv.ofBody_bind (b : Body Generated.signature α) (g : α → Body Generated.signature β) :
    MBody.Equiv (MBody.ofBody (I := I) (In := In) (Out := Out) (b.bind g))
      ((MBody.ofBody b).bind fun v => MBody.ofBody (g v)) := by
  refine MBody.Equiv.of_map (fun x => x) rfl ?_
  rintro (f | ⟨v, h⟩)
  · change (Next.toMNext ((b.next f).translate Sum.inl _)) = (((Next.toMNext (b.next f)).translate Sum.inl _)).translate _ _
    cases b.next f <;> rfl
  · change (Next.toMNext (((g v).next h).translate _ Next.done)) =
      (((Next.toMNext ((g v).next h)).translate _ MNext.done)).translate _ _
    cases (g v).next h <;> rfl

/-- A block of members each equivalent to the other block's admits the same histories. -/
theorem Body.SameHistories.mutual_of_equiv {M M' : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    (h : ∀ i x, MBody.Equiv (M i x) (M' i x)) (i₀ : I) (x₀ : In i₀) :
    Body.SameHistories (Body.mutual M i₀ x₀) (Body.mutual M' i₀ x₀) := by
  choose Rm hentry S S' using h
  exact Body.SameHistories.mutual S S' hentry i₀ x₀

end MEquiv

section MEquivExpand

variable {I : Type} {In Out : I → Type} {σ : Signature} {R : Type}

theorem MBody.Equiv.expand_ofBody (b : Body σ R) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Equiv ((MBody.ofBody (I := I) (In := In) (Out := Out) b).expand op) (MBody.ofBody (b.expand op)) :=
  ⟨_, rfl, (MBody.expand_ofBody b op).1, (MBody.expand_ofBody b op).2⟩

theorem MBody.Equiv.expand_bind {β : Type} (m : MBody σ I In Out R) (g : R → MBody σ I In Out β)
    (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Equiv ((m.bind g).expand op) ((m.expand op).bind fun v => (g v).expand op) :=
  ⟨_, rfl, (MBody.expand_bind m g op).1, (MBody.expand_bind m g op).2⟩

theorem MBody.Equiv.expand_call (j : I) (a : In j) (op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)) :
    MBody.Equiv ((MBody.call (σ := σ) (Out := Out) j a).expand op) (MBody.call j a) :=
  ⟨_, rfl, (MBody.expand_call j a op).1, (MBody.expand_call j a op).2⟩

end MEquivExpand


/-! ### Pairing a body with an expanded body of the same shape -/

namespace Body.Same

variable {σ : Signature} {op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)}

theorem bind {G₁ : Body Generated.signature α} {G₂ : α → Body Generated.signature β} {T₁ : Body σ α}
    {T₂ : α → Body σ β} (h₁ : Body.SameHistories G₁ (T₁.expand op))
    (h₂ : ∀ v, Body.SameHistories (G₂ v) ((T₂ v).expand op)) :
    Body.SameHistories (G₁.bind G₂) ((T₁.bind T₂).expand op) :=
  (Body.SameHistories.bind h₁ h₂).trans (Body.expand_bind T₁ T₂ op).symm

theorem lift (v : Aeneas.Std.Result α) : Body.SameHistories (Body.lift v) ((Body.lift (σ := σ) v).expand op) :=
  (Body.expand_lift v op).symm

theorem read (k : σ.Site) (a : σ.Arg k) : Body.SameHistories (op k a) ((Body.read k a).expand op) :=
  (Body.expand_read k a op).symm

theorem dite {c : Prop} [Decidable c] {Gt : c → Body Generated.signature α} {Ge : ¬c → Body Generated.signature α}
    {Tt : c → Body σ α} {Te : ¬c → Body σ α} (ht : ∀ h, Body.SameHistories (Gt h) ((Tt h).expand op))
    (he : ∀ h, Body.SameHistories (Ge h) ((Te h).expand op)) :
    Body.SameHistories (dite c Gt Ge) ((dite c Tt Te).expand op) := by
  rw [Body.expand_dite]
  exact Body.SameHistories.dite ht he

theorem block {I : Type} {In Out : I → Type} {GM : ∀ i, In i → MBody Generated.signature I In Out (Out i)}
    {TM : ∀ i, In i → MBody σ I In Out (Out i)} (h : ∀ i x, MBody.Equiv (GM i x) ((TM i x).expand op))
    (i₀ : I) (x₀ : In i₀) : Body.SameHistories (Body.mutual GM i₀ x₀) ((Body.mutual TM i₀ x₀).expand op) :=
  (Body.SameHistories.mutual_of_equiv h i₀ x₀).trans (Body.expand_mutual TM i₀ x₀ op).symm

/-- A family over `Fin (n + 1)` from its first member and the rest. -/
theorem fin_succ {n : Nat} {P : Fin (n + 1) → Prop} (h0 : P 0) (hs : ∀ i : Fin n, P i.succ) : ∀ i, P i :=
  Fin.cases (motive := P) h0 hs

theorem fin_zero {P : Fin 0 → Prop} : ∀ i, P i := fun i => i.elim0

end Body.Same

namespace MBody.Same

variable {I : Type} {In Out : I → Type} {σ : Signature}
  {op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)}

theorem bind {G₁ : MBody Generated.signature I In Out α} {G₂ : α → MBody Generated.signature I In Out β}
    {T₁ : MBody σ I In Out α} {T₂ : α → MBody σ I In Out β} (h₁ : MBody.Equiv G₁ (T₁.expand op))
    (h₂ : ∀ v, MBody.Equiv (G₂ v) ((T₂ v).expand op)) : MBody.Equiv (G₁.bind G₂) ((T₁.bind T₂).expand op) :=
  (MBody.Equiv.bind h₁ h₂).trans (MBody.Equiv.expand_bind T₁ T₂ op).symm

theorem ofBody {G : Body Generated.signature α} {T : Body σ α} (h : Body.SameHistories G (T.expand op)) :
    MBody.Equiv (MBody.ofBody (I := I) (In := In) (Out := Out) G) ((MBody.ofBody T).expand op) :=
  (MBody.Equiv.ofBody h).trans (MBody.Equiv.expand_ofBody T op).symm

theorem call (j : I) (a : In j) : MBody.Equiv (MBody.call j a) ((MBody.call (σ := σ) (Out := Out) j a).expand op) :=
  (MBody.Equiv.expand_call j a op).symm

theorem dite {c : Prop} [Decidable c] {Gt : c → MBody Generated.signature I In Out α}
    {Ge : ¬c → MBody Generated.signature I In Out α} {Tt : c → MBody σ I In Out α} {Te : ¬c → MBody σ I In Out α}
    (ht : ∀ h, MBody.Equiv (Gt h) ((Tt h).expand op)) (he : ∀ h, MBody.Equiv (Ge h) ((Te h).expand op)) :
    MBody.Equiv (dite c Gt Ge) ((dite c Tt Te).expand op) := by
  rw [MBody.expand_dite]
  exact MBody.Equiv.dite ht he

/-- A local body against an embedded body of the same shape: binds against embedded binds. -/
theorem ofBody_bind {G₁ : MBody Generated.signature I In Out α} {G₂ : α → MBody Generated.signature I In Out β}
    {B₁ : Body Generated.signature α} {B₂ : α → Body Generated.signature β}
    (h₁ : MBody.Equiv G₁ (MBody.ofBody B₁)) (h₂ : ∀ v, MBody.Equiv (G₂ v) (MBody.ofBody (B₂ v))) :
    MBody.Equiv (G₁.bind G₂) (MBody.ofBody (B₁.bind B₂)) :=
  (MBody.Equiv.bind h₁ h₂).trans (MBody.Equiv.ofBody_bind B₁ B₂).symm

/-- At a cut read, the operation's body against the local body it reads in. -/
theorem read_struct {k : σ.Site} {a : σ.Arg k} {G : MBody Generated.signature I In Out (σ.Reply k)}
    (h : MBody.Equiv G (MBody.ofBody (op k a))) : MBody.Equiv G ((MBody.ofBody (Body.read k a)).expand op) :=
  h.trans (MBody.Same.ofBody (Body.Same.read k a))

theorem ofBody_dite {c : Prop} [Decidable c] {Gt : c → MBody Generated.signature I In Out α}
    {Ge : ¬c → MBody Generated.signature I In Out α} {Bt : c → Body Generated.signature α}
    {Be : ¬c → Body Generated.signature α} (ht : ∀ h, MBody.Equiv (Gt h) (MBody.ofBody (Bt h)))
    (he : ∀ h, MBody.Equiv (Ge h) (MBody.ofBody (Be h))) :
    MBody.Equiv (_root_.dite c Gt Ge) (MBody.ofBody (I := I) (In := In) (Out := Out) (_root_.dite c Bt Be)) := by
  by_cases h : c
  · simp only [h, ↓reduceDIte]; exact ht h
  · simp only [h, ↓reduceDIte]; exact he h

end MBody.Same


/-! ### Lifted computations against bodies of their shape -/

section Lifted

open Aeneas.Std

theorem Body.lift_next_cases {σ : Signature} (r : Result α) :
    (∃ v, (Body.lift (σ := σ) r).next () = .done v) ∨ (∃ e, (Body.lift (σ := σ) r).next () = .fail e) ∨
      (Body.lift (σ := σ) r).next () = .diverge := by
  cases r using Result.cases with
  | ret v => exact .inl ⟨v, by simp [Body.lift, Result.match.ok]⟩
  | vis i k =>
    cases i with
    | fail e => exact .inr (.inl ⟨e, by simp [Body.lift, Result.match.vis]⟩)
  | div => exact .inr (.inr (by simp [Body.lift, Result.match.div]))

theorem Body.lift_next_ne_reduce {σ : Signature} (r : Result α) (f : Unit) :
    (Body.lift (σ := σ) r).next () ≠ .reduce f := by
  rcases Body.lift_next_cases (σ := σ) r with ⟨v, h⟩ | ⟨e, h⟩ | h <;> rw [h] <;> intro h' <;> cases h'

theorem Body.lift_next_ne_read {σ : Signature} (r : Result α) (k : σ.Site) (a : σ.Arg k) (res : σ.Reply k → Unit) :
    (Body.lift (σ := σ) r).next () ≠ .read k a res := by
  rcases Body.lift_next_cases (σ := σ) r with ⟨v, h⟩ | ⟨e, h⟩ | h <;> rw [h] <;> intro h' <;> cases h'

theorem Body.lift_shown_ne_none (r : Result α) : ((Body.lift (σ := Generated.signature) r).next ()).shown ≠ none := by
  rcases Body.lift_next_cases (σ := Generated.signature) r with ⟨v, h⟩ | ⟨e, h⟩ | h <;> rw [h] <;> simp [Next.shown]

/-- A lifted bind is the bind of the lifted parts. -/
theorem Body.SameHistories.lift_bind (e : Result α) (f : α → Result β) :
    Body.SameHistories (Body.lift (Aeneas.Std.bind e f)) ((Body.lift e).bind fun x => Body.lift (f x)) := by
  cases e using Result.cases with
  | ret v =>
    rw [bind_ok]
    have hl : (Body.lift (σ := Generated.signature) (Result.ok v)).next () = .done v := by
      simp [Body.lift, Result.match.ok]
    have step : ((Body.lift (σ := Generated.signature) (Result.ok v)).bind fun x => Body.lift (f x)).next (Sum.inl ()) =
        .reduce (Sum.inr ⟨v, ()⟩) := by
      rw [Body.bind_next_inl, hl]; rfl
    refine Body.SameHistories.of_simulation
      (R := fun _ y => y = Sum.inl () ∨ y = Sum.inr ⟨v, ()⟩) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (.inl rfl)
    · intro _ _ _ _ hx
      exact absurd hx (Body.lift_next_ne_reduce _ _)
    · rintro ⟨⟩ y hR -
      have hshown : (((Body.lift (Result.ok v)).bind fun x => Body.lift (f x)).next (Sum.inr ⟨v, ()⟩)).shown =
          ((Body.lift (σ := Generated.signature) (f v)).next ()).shown := Body.bind_shown_inr _ _ v ()
      have hread : ∀ k a res res', (Body.lift (σ := Generated.signature) (f v)).next () = .read k a res →
          ∀ (_ : (((Body.lift (Result.ok v)).bind fun x => Body.lift (f x)).next (Sum.inr ⟨v, ()⟩)) =
            .read k a res') (w : Generated.signature.Reply k), (fun (_ : Unit) y => y = Sum.inl () ∨
              y = Sum.inr ⟨v, ()⟩) (res w) (res' w) :=
        fun k a res _ h1 => absurd h1 (Body.lift_next_ne_read _ k a res)
      rcases hR with rfl | rfl
      · exact ⟨1, _, .step step (.refl _), hshown, hread⟩
      · exact ⟨0, _, .refl _, hshown, hread⟩
    · rintro y ⟨⟩ y₁ hR hy
      rcases hR with rfl | rfl
      · rw [step] at hy
        cases hy
        exact ⟨0, (), .refl _, .inr rfl⟩
      · rw [Body.bind_next_inr] at hy
        obtain ⟨h₁, hh, -⟩ := Next.translate_eq_reduce hy
        exact absurd hh (Body.lift_next_ne_reduce _ _)
    · rintro y ⟨⟩ hR hs
      rcases hR with rfl | rfl
      · rw [step] at hs
        simp [Next.shown] at hs
      · refine ⟨0, (), .refl _, (Body.bind_shown_inr (Body.lift (Result.ok v)) (fun x => Body.lift (f x)) v ()).symm, ?_⟩
        intro k a res res' h1
        rw [Body.bind_next_inr] at h1
        obtain ⟨r, hr, -⟩ := Next.translate_eq_read h1
        exact absurd hr (Body.lift_next_ne_read _ k a r)
  | vis i k =>
    cases i with
    | fail err =>
      have hk : k = PEmpty.elim := funext fun bad => nomatch bad
      subst hk
      rw [← Result.fail_eq_vis, bind_fail]
      have hl : (Body.lift (σ := Generated.signature) (Result.fail err : Result α)).next () = .fail err := by
        simp [Body.lift, Result.match.fail]
      refine Body.SameHistories.of_lockstep (fun _ y => y = Sum.inl ()) ?_ rfl
      rintro ⟨⟩ y rfl
      refine .inr ⟨?_, ?_, ?_⟩
      · simp [Result.match.fail, Next.shown]
      · rw [Body.bind_next_inl, hl]
        simp [Body.lift, Result.match.fail, Next.shown, Next.translate]
      · intro _ _ _ _ h1
        exact absurd h1 (Body.lift_next_ne_read _ _ _ _)
  | div =>
    rw [bind_div]
    have hl : (Body.lift (σ := Generated.signature) (Result.div : Result α)).next () = .diverge := by
      simp [Body.lift, Result.match.div]
    refine Body.SameHistories.of_lockstep (fun _ y => y = Sum.inl ()) ?_ rfl
    rintro ⟨⟩ y rfl
    refine .inr ⟨?_, ?_, ?_⟩
    · simp [Result.match.div, Next.shown]
    · rw [Body.bind_next_inl, hl]
      simp [Body.lift, Result.match.div, Next.shown, Next.translate]
    · intro _ _ _ _ h1
      exact absurd h1 (Body.lift_next_ne_read _ _ _ _)

theorem Body.lift_dite {σ : Signature} {c : Prop} [Decidable c] (a : c → Result α) (b : ¬c → Result α) :
    Body.lift (σ := σ) (dite c a b) = dite c (fun h => Body.lift (a h)) (fun h => Body.lift (b h)) := by
  by_cases h : c <;> simp only [h, ↓reduceDIte]

theorem Body.lift_ite {σ : Signature} {c : Prop} [Decidable c] (a b : Result α) :
    Body.lift (σ := σ) (ite c a b) = dite c (fun _ => Body.lift a) (fun _ => Body.lift b) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ↓reduceDIte]

namespace Body.Same

variable {σ : Signature} {op : (k : σ.Site) → σ.Arg k → Body Generated.signature (σ.Reply k)}

theorem lift_bind {e : Result α} {f : α → Result β} {T : Body σ β}
    (h : Body.SameHistories ((Body.lift e).bind fun x => Body.lift (f x)) (T.expand op)) :
    Body.SameHistories (Body.lift (Aeneas.Std.bind e f)) (T.expand op) :=
  (Body.SameHistories.lift_bind e f).trans h

theorem lift_dite {c : Prop} [Decidable c] {a : c → Result α} {b : ¬c → Result α} {T : Body σ α}
    (h : Body.SameHistories (_root_.dite c (fun h => Body.lift (a h)) (fun h => Body.lift (b h))) (T.expand op)) :
    Body.SameHistories (Body.lift (_root_.dite c a b)) (T.expand op) := by
  rw [Body.lift_dite]; exact h

theorem lift_ite {c : Prop} [Decidable c] {a b : Result α} {T : Body σ α}
    (h : Body.SameHistories (_root_.dite c (fun _ => Body.lift a) (fun _ => Body.lift b)) (T.expand op)) :
    Body.SameHistories (Body.lift (_root_.ite c a b)) (T.expand op) := by
  rw [Body.lift_ite]; exact h

end Body.Same

end Lifted

end Leap.Host.Occurrence
