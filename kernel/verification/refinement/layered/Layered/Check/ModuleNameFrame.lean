import Layered.Check.InternName
import Layered.Check.KnownResolutions
import LeapRefinement.Decode

/-! # Declaration and saved-mask frames of artifact name relocation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint Leap.EndStatement Leap.Refinement.Terms


namespace Layered.Check.ModuleCodec

/-- The origin of a string component read by the artifact decoder. -/
inductive DecoderNameText (entry : env.Environment) : Str → Prop where
  | decoded {part : Str} {text : String} : strToUTF8? part = some text → DecoderNameText entry part
  | suffix {key parent : U32} {part : alloc.sync.Arc Str} :
      entry.name_key key = Result.ok (.Str parent part) → DecoderNameText entry (alloc.sync.Arc.deref part)
  | copyMarker : DecoderNameText entry parse.views.COPY

/-- Name writes preserve the structural path of each decoded key. A relocated
suffix reads its component from the entry of the relocation, even if the
prefix is interned before the suffix. -/
inductive DecoderNameSteps : env.Environment → env.Environment → Prop where
  | refl (entry : env.Environment) : DecoderNameSteps entry entry
  | trans {a b c : env.Environment} : DecoderNameSteps a b → DecoderNameSteps b c → DecoderNameSteps a c
  | num {entry after : env.Environment} {parent key : U32} {part : num_bigint.biguint.BigUint} :
      entry.num_name parent part = Result.ok (key, after) → DecoderNameSteps entry after
  | str {entry mid after : env.Environment} {parent key : U32} {part : Str} :
      DecoderNameSteps entry mid → DecoderNameText entry part →
      mid.str_name parent part = Result.ok (key, after) → DecoderNameSteps entry after

/-- View state retained by decoder interning and row publication. -/
abbrev moduleViewFields (views : parse.views.ModuleViews) :=
  (views.partial_definitions, views.current, views.artifacts, views.installed_blocks)

/-- Owner and registry cells retained while a decoder prepares the declaration keys. -/
abbrev decodeOwnerFields (views : parse.views.ModuleViews) :=
  (views.next_row, views.identities, views.owners,
    (views.closures, views.modules, views.native_modules, views.native_indices))

/-- The four name tables retained by row publication. -/
abbrev envNameFields (environment : env.Environment) :=
  (environment.names, environment.name_map, environment.name_keys, environment.name_intern)

/-- Job queue, clique and transaction failure state, preserved by replay registration. -/
abbrev replayControlFields (input : parse.Input) :=
  (input.jobs, input.clique, input.transaction_failed)

def DeclarationFrame (before after : parse.Input) : Prop :=
  DeclsKept before.env after.env ∧
  ((moduleViewFields after.views, decodeOwnerFields after.views) =
    (moduleViewFields before.views, decodeOwnerFields before.views)) ∧
  (NameTablesOK before.env → before.env.compact_name_intern = none →
    NameTablesOK after.env ∧ after.env.compact_name_intern = none) ∧
  replayControlFields after = replayControlFields before ∧
  DecoderNameSteps before.env after.env

theorem DeclarationFrame.refl (input : parse.Input) : DeclarationFrame input input :=
  ⟨DeclsKept.refl _, rfl, fun hnt hc => ⟨hnt, hc⟩, rfl, .refl _⟩

theorem DeclarationFrame.views {before after : parse.Input} (frame : DeclarationFrame before after) :
    moduleViewFields after.views = moduleViewFields before.views := congrArg Prod.fst frame.2.1

theorem DeclarationFrame.owners {before after : parse.Input} (frame : DeclarationFrame before after) :
    decodeOwnerFields after.views = decodeOwnerFields before.views := congrArg Prod.snd frame.2.1

theorem DeclarationFrame.trans {a b c : parse.Input}
    (first : DeclarationFrame a b) (second : DeclarationFrame b c) : DeclarationFrame a c :=
  ⟨first.1.trans second.1, second.2.1.trans first.2.1,
    fun tables hc => let ⟨t1, c1⟩ := first.2.2.1 tables hc; second.2.2.1 t1 c1,
    second.2.2.2.1.trans first.2.2.2.1, first.2.2.2.2.trans second.2.2.2.2⟩

private theorem str_name_in_loop_decls_kept (part : Str)
    (as_mut_back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ a a1 a2 a3 m o ml ml1 i i1 o1 pre buf (track : Bool) cni h mask i2 tail res,
      track = true →
      env.Environment.str_name_in_loop part as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1 pre buf
        track cni h mask i2 tail = Result.ok res →
      res.2.1.decls = a ∧ (res.2.1.checking_cache = o ∨ res.2.1.checking_cache = none) := by
  partial_induct env.Environment.str_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre buf track cni h mask i2 tail res htrack call
  dsimp only at call
  obtain ⟨⟨sh, np1⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨s, hs, call⟩ := bind_eq_ok call
  cases s with
  | inl t =>
    cases Result.ok_injective call
    split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      simp only [lift, bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, self⟩, hrec, hs⟩ := bind_eq_ok hs
      cases Sum.inl.inj (Result.ok_injective hs)
      subst htrack
      obtain ⟨_, _, _, _, _, heq, -⟩ := record_new_name_frame hrec
      rw [heq]
      exact ⟨rfl, .inr rfl⟩
    · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases s1 with
      | inl _ => simp only [lift, bind_ok] at hs; cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        split at hs1
        · simp only [lift, bind_ok] at hs1
          obtain ⟨k, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Str kpre kstr =>
              obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                split at hs3
                · obtain ⟨b, _, hs3⟩ := bind_eq_ok hs3
                  split at hs3
                  · cases Sum.inr.inj (Result.ok_injective hs3)
                    exact ⟨rfl, .inl rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
            | _ => cases Result.ok_injective hs2
        · cases Result.ok_injective hs1
  | inr t =>
    split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      simp only [lift, bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
    · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases s1 with
      | inl _ =>
        simp only [lift, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htrack call
      | inr _ => cases Result.ok_injective hs

theorem str_name_decl_frame {before after : env.Environment} {pre key : U32} {text : Str}
    (call : env.Environment.str_name before pre text = Result.ok (key, after)) :
    DeclsKept before after := by
  unfold env.Environment.str_name at call
  obtain ⟨buf, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _, _⟩, hin, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold env.Environment.str_name_in at hin
  obtain ⟨⟨o, back⟩, hasMut, hin⟩ := bind_eq_ok hin
  cases o with
  | none =>
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    simpa only [DeclsKept] using intern_name_kept hin
  | some compact =>
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    simp only [lift, bind_ok] at hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    exact str_name_in_loop_decls_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hin

private theorem num_name_in_loop_decls_kept
    (as_mut_back : Option env.CompactNameIntern → Option env.CompactNameIntern) :
    ∀ a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf (track : Bool) cni h mask i2 tail res,
      track = true →
      env.Environment.num_name_in_loop as_mut_back a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf
        track cni h mask i2 tail = Result.ok res →
      res.2.1.decls = a ∧ (res.2.1.checking_cache = o ∨ res.2.1.checking_cache = none) := by
  partial_induct env.Environment.num_name_in_loop
  intro loop ih a a1 a2 a3 m o ml ml1 i i1 o1 pre num buf track cni h mask i2 tail res htrack call
  dsimp only at call
  obtain ⟨⟨sh, np1⟩, _, call⟩ := bind_eq_ok call
  obtain ⟨s, hs, call⟩ := bind_eq_ok call
  cases s with
  | inl t =>
    cases Result.ok_injective call
    split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      simp only [lift, bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨⟨_, self⟩, hrec, hs⟩ := bind_eq_ok hs
      cases Sum.inl.inj (Result.ok_injective hs)
      subst htrack
      obtain ⟨_, _, _, _, _, heq, -⟩ := record_new_name_frame hrec
      rw [heq]
      exact ⟨rfl, .inr rfl⟩
    · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases s1 with
      | inl _ => simp only [lift, bind_ok] at hs; cases Result.ok_injective hs
      | inr t1 =>
        cases Sum.inl.inj (Result.ok_injective hs)
        split at hs1
        · simp only [lift, bind_ok] at hs1
          obtain ⟨k, _, hs1⟩ := bind_eq_ok hs1
          obtain ⟨s2, hs2, hs1⟩ := bind_eq_ok hs1
          cases s2 with
          | inl _ => cases Result.ok_injective hs1
          | inr t2 =>
            cases Sum.inr.inj (Result.ok_injective hs1)
            cases k with
            | Num kpre knum =>
              obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
              cases s3 with
              | inl _ => cases Result.ok_injective hs2
              | inr t3 =>
                cases Sum.inr.inj (Result.ok_injective hs2)
                split at hs3
                · obtain ⟨b, _, hs3⟩ := bind_eq_ok hs3
                  split at hs3
                  · cases Sum.inr.inj (Result.ok_injective hs3)
                    exact ⟨rfl, .inl rfl⟩
                  · cases Result.ok_injective hs3
                · cases Result.ok_injective hs3
            | _ => cases Result.ok_injective hs2
        · cases Result.ok_injective hs1
  | inr t =>
    split at hs
    · obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      simp only [lift, bind_ok] at hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      obtain ⟨_, _, hs⟩ := bind_eq_ok hs
      cases Result.ok_injective hs
    · obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
      cases s1 with
      | inl _ =>
        simp only [lift, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs)
        exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ htrack call
      | inr _ => cases Result.ok_injective hs

theorem num_name_decl_frame {before after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint}
    (call : env.Environment.num_name before pre num = Result.ok (key, after)) :
    DeclsKept before after := by
  unfold env.Environment.num_name at call
  obtain ⟨buf, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨_, _, _⟩, hin, call⟩ := bind_eq_ok call
  cases Result.ok_injective call
  unfold env.Environment.num_name_in at hin
  obtain ⟨⟨o, back⟩, hasMut, hin⟩ := bind_eq_ok hin
  cases o with
  | none =>
    change env.Environment.intern_name_in { before with compact_name_intern := back none } _ _ _ = _ at hin
    simpa only [DeclsKept] using intern_name_kept hin
  | some compact =>
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    simp only [lift, bind_ok] at hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    exact num_name_in_loop_decls_kept _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl hin

private theorem DeclarationFrame.str_after {input next : parse.Input} {after : env.Environment}
    {pre key : U32} {text : Str} (frame : DeclarationFrame input next)
    (call : env.Environment.str_name next.env pre text = Result.ok (key, after))
    (origin : DecoderNameText input.env text) :
    DeclarationFrame input { next with env := after } :=
  ⟨frame.1.trans (str_name_decl_frame call), frame.2.1, fun tables hc =>
    let ⟨t1, c1⟩ := frame.2.2.1 tables hc
    ⟨(str_name_tables t1 c1 call).1, str_name_compact c1 call⟩,
    frame.2.2.2.1,
    .str frame.2.2.2.2 origin call⟩

theorem DeclarationFrame.str {input : parse.Input} {after : env.Environment} {pre key : U32}
    {text : Str} (call : env.Environment.str_name input.env pre text = Result.ok (key, after))
    (origin : DecoderNameText input.env text) :
    DeclarationFrame input { input with env := after } :=
  (DeclarationFrame.refl _).str_after call origin

theorem DeclarationFrame.num {input : parse.Input} {after : env.Environment} {pre key : U32}
    {num : num_bigint.biguint.BigUint} (call : env.Environment.num_name input.env pre num = Result.ok (key, after)) :
    DeclarationFrame input { input with env := after } :=
  ⟨num_name_decl_frame call, rfl, fun tables hc =>
    ⟨(num_name_tables tables hc call).1, num_name_compact hc call⟩, rfl, .num call⟩

private theorem relocate_prefix_frame {input : parse.Input} :
    ∀ (key : U32) (out : Option U32 × parse.Input),
      parse.views.Input.relocate_minted_prefix input key = Result.ok out → DeclarationFrame input out.2 ∧ out.2.t = input.t ∧ out.2.views = input.views := by
  partial_induct parse.views.Input.relocate_minted_prefix
  intro loop ih key out call
  dsimp only at call
  obtain ⟨nameKey, keyAt, call⟩ := bind_eq_ok call
  rw [nameKey_clone nameKey, bind_ok] at call
  cases nameKey with
  | Root => cases Result.ok_injective call; exact ⟨.refl _, rfl, rfl⟩
  | Str pre text | Num pre number =>
    obtain ⟨slot, _, call⟩ := bind_eq_ok call
    obtain ⟨branch, selected, call⟩ := bind_eq_ok call
    cases branch with
    | inr found =>
      have frame : DeclarationFrame input found.2 ∧ found.2.t = input.t ∧ found.2.views = input.views := by
        cases slot with
        | none => exact nomatch Result.ok_injective selected
        | some slot =>
          obtain ⟨take, _, selected⟩ := bind_eq_ok selected
          cases take with
          | false => exact nomatch Result.ok_injective selected
          | true =>
            simp only [↓reduceIte, lift, bind_ok] at selected
            obtain ⟨⟨_, _⟩, named, selected⟩ := bind_eq_ok selected
            cases Sum.inr.inj (Result.ok_injective selected)
            exact ⟨by first | exact .str named (.suffix keyAt) | exact .num named, rfl, rfl⟩
      cases Result.ok_injective call
      exact frame
    | inl ignored =>
      obtain ⟨⟨resolved, next⟩, stepped, call⟩ := bind_eq_ok call
      have frame := ih pre (resolved, next) stepped
      cases resolved with
      | none => cases Result.ok_injective call; exact frame
      | some found =>
        try simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, named, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        refine ⟨?_, frame.2⟩
        first
        | exact frame.1.str_after named (.suffix keyAt)
        | exact frame.1.trans (.num named)

theorem minted_prefix_frame {input after : parse.Input} {key : U32} {result : Option U32}
    (call : parse.views.Input.minted_prefix input key = Result.ok (result, after)) :
    DeclarationFrame input after ∧ after.t = input.t ∧ after.views = input.views := by
  unfold parse.views.Input.minted_prefix at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _, rfl, rfl⟩
  · exact relocate_prefix_frame _ _ call

private theorem mint_copy_frame {marker : U32} :
    ∀ (input : parse.Input) (ordinal : U32) (out : parse.Input × U32),
      parse.views.Input.view_declaration_name_loop input marker ordinal = Result.ok out →
      DeclarationFrame input out.1 ∧ out.1.t = input.t ∧ out.1.views = input.views := by
  partial_induct parse.views.Input.view_declaration_name_loop
  intro loop ih input ordinal out call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨copy, named⟩, nameAt, call⟩ := bind_eq_ok call
  obtain ⟨taken, _, call⟩ := bind_eq_ok call
  obtain ⟨branch, selected, call⟩ := bind_eq_ok call
  cases branch with
  | inl unchanged =>
    have same : unchanged = input.views := by
      cases taken with
      | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
      | false =>
        obtain ⟨reserved, _, selected⟩ := bind_eq_ok selected
        cases reserved with
        | true => exact (Sum.inl.inj (Result.ok_injective selected)).symm
        | false => exact nomatch Result.ok_injective selected
    subst unchanged
    simp only [lift, bind_ok] at call
    obtain ⟨frame, terms, views⟩ := ih _ _ _ call
    exact ⟨(show DeclarationFrame input { input with env := named } from
      DeclarationFrame.num nameAt).trans frame, terms, views⟩
  | inr found =>
    have same : found = ({ input with env := named }, copy) := by
      cases taken with
      | true => exact nomatch Result.ok_injective selected
      | false =>
        obtain ⟨reserved, _, selected⟩ := bind_eq_ok selected
        cases reserved with
        | true => exact nomatch Result.ok_injective selected
        | false => exact (Sum.inr.inj (Result.ok_injective selected)).symm
    rw [same] at call
    cases Result.ok_injective call
    exact ⟨DeclarationFrame.num nameAt, rfl, rfl⟩

private def ViewNameMapFrame (before after : parse.views.ModuleViews) : Prop :=
  after.«local».flat = before.«local».flat ∧
  after.minted.flat = before.minted.flat ∧ after.copy_of = before.copy_of

private theorem ViewNameMapFrame.of_eq {before after : parse.views.ModuleViews}
    (same : after = before) : ViewNameMapFrame before after := by
  subst after
  exact ⟨rfl, rfl, rfl⟩

private theorem ViewNameMapFrame.trans {a b c : parse.views.ModuleViews}
    (first : ViewNameMapFrame a b) (last : ViewNameMapFrame b c) :
    ViewNameMapFrame a c :=
  ⟨last.1.trans first.1, last.2.1.trans first.2.1, last.2.2.trans first.2.2⟩

/-- An available relocated key can be registered directly only for ordinary names.
The other branch keeps the receiver for minting a terminal copy. -/
private noncomputable def tryRelocated (self2 : parse.Input) (n : U32)
    (recursor1 : Option (U32 × Usize)) (relocated : Option U32) :
    Result (Sum (parse.Input × Option U32) (U32 × parse.Input)) :=
  match relocated with
  | none => Result.ok (Sum.inl (self2, none))
  | some candidate =>
    do
    let b4 := core.option.Option.is_none recursor1
    let s4 ←
      if b4
      then
        do
        let b5 ← env.Environment.taken self2.env candidate
        let s5 ←
          if b5
          then
            Result.ok (Sum.inl self2.views)
          else
            do
            let b6 ←
              storage.Map.contains_key U32.Insts.CoreHashHash
                core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash
                U32.Insts.CoreHashHash core.cmp.EqU32
                U32.Insts.Leap_kernelStorageStableHash
                (core.borrow.Borrow.Blanket U32)
                PairU32U32.Insts.Leap_kernelStoragePageRecord
                self2.views.minted candidate
            if b6
            then
              Result.ok (Sum.inl self2.views)
            else
              let m1 ←
                storage.Map.insert U32.Insts.CoreHashHash
                  core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash
                  core.clone.CloneU32
                  PairU32U32.Insts.Leap_kernelStoragePageRecord
                  self2.views.minted candidate n
              let m2 ←
                storage.Map.insert U32.Insts.CoreHashHash
                  core.cmp.EqU32
                  U32.Insts.Leap_kernelStorageStableHash
                  core.clone.CloneU32
                  PairU32U32.Insts.Leap_kernelStoragePageRecord
                  self2.views.local n candidate
              let o1 ←
                lift (U64.checked_add self2.views.generation
                  1#u64)
              let i ←
                core.option.Option.expect o1 (toStr
                  "view generation overflow")
              let self3 ←
                parse.views.Input.refresh_context
                  {
                    self2
                      with
                      views :=
                        {
                          self2.views
                            with
                            «local» := m2,
                            minted := m1,
                            generation := i
                        }
                  } false
              Result.ok (Sum.inr (candidate,
                self3))
        match s5 with
        | Sum.inl mv =>
          Result.ok (Sum.inl
            { self2 with views := mv })
        | Sum.inr p => Result.ok (Sum.inr p)
      else Result.ok (Sum.inl self2)
    match s4 with
    | Sum.inl i =>
      Result.ok (Sum.inl (i, relocated))
    | Sum.inr p => Result.ok (Sum.inr p)

private theorem tryRelocated_frame {named : parse.Input} {n : U32}
    {recursor : Option (U32 × Usize)} {relocated : Option U32}
    {branch : Sum (parse.Input × Option U32) (U32 × parse.Input)}
    (selected : tryRelocated named n recursor relocated = Result.ok branch) :
    match branch with
    | .inl (next, _) => DeclarationFrame named next ∧ next.t = named.t ∧ ViewNameMapFrame named.views next.views
    | .inr (_, next) => DeclarationFrame named next ∧ next.t = named.t ∧ ViewNameMapFrame named.views next.views := by
  unfold tryRelocated at selected
  cases relocated with
  | none => cases Result.ok_injective selected; exact ⟨.refl _, rfl, .of_eq rfl⟩
  | some _ =>
    obtain ⟨choice, selected, returned⟩ := bind_eq_ok selected
    suffices frame : match choice with
        | .inl next => DeclarationFrame named next ∧ next.t = named.t ∧ ViewNameMapFrame named.views next.views
        | .inr (_, next) => DeclarationFrame named next ∧ next.t = named.t ∧ ViewNameMapFrame named.views next.views by
      cases choice <;> cases Result.ok_injective returned <;> exact frame
    split at selected
    case isFalse => cases Result.ok_injective selected; exact ⟨.refl _, rfl, .of_eq rfl⟩
    obtain ⟨taken, _, selected⟩ := bind_eq_ok selected
    obtain ⟨candidate, candidateAt, selected⟩ := bind_eq_ok selected
    cases candidate with
    | inl views =>
      have same : views = named.views := by
        cases taken with
        | true => exact (Sum.inl.inj (Result.ok_injective candidateAt)).symm
        | false =>
          obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
          split at candidateAt
          · exact (Sum.inl.inj (Result.ok_injective candidateAt)).symm
          · iterate 4 obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
            obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
            exact nomatch Result.ok_injective candidateAt
      cases Result.ok_injective selected
      change DeclarationFrame named { named with views := views } ∧ named.t = named.t ∧
        ViewNameMapFrame named.views views
      subst views
      exact ⟨.refl _, rfl, .of_eq rfl⟩
    | inr value =>
      rcases value with ⟨val, self3'⟩
      cases Result.ok_injective selected
      cases taken with
      | true => exact nomatch Result.ok_injective candidateAt
      | false =>
        obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
        split at candidateAt
        · exact nomatch Result.ok_injective candidateAt
        · obtain ⟨_, addedMinted, candidateAt⟩ := bind_eq_ok candidateAt
          obtain ⟨_, addedLocal, candidateAt⟩ := bind_eq_ok candidateAt
          simp only [lift, bind_ok] at candidateAt
          obtain ⟨_, _, candidateAt⟩ := bind_eq_ok candidateAt
          obtain ⟨self3, href, candidateAt⟩ := bind_eq_ok candidateAt
          obtain ⟨hrec, -⟩ := refresh_context_progress href
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Result.ok_injective candidateAt))
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
          · rw [hrec]; exact DeclsKept.refl _
          · rw [hrec]
          · intro hnt hc; rw [hrec]; exact ⟨hnt, hc⟩
          · rw [hrec]
          · rw [hrec]; exact .refl _
          · rw [hrec]
          · rw [hrec]
            exact ⟨map_insert_flat addedLocal,
              map_insert_flat addedMinted, rfl⟩

private theorem view_declaration_name_frames {input output : parse.Input} {requested key : U32} {protect : Bool}
    (call : parse.views.Input.view_declaration_name input requested protect = Result.ok (key, output)) :
    DeclarationFrame input output ∧ output.t = input.t ∧ ViewNameMapFrame input.views output.views := by
  unfold parse.views.Input.view_declaration_name at call
  dsimp only at call
  split at call
  · cases Result.ok_injective call; exact ⟨.refl _, rfl, .of_eq rfl⟩
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    obtain ⟨route, _, call⟩ := bind_eq_ok call
    obtain ⟨localBranch, localAt, call⟩ := bind_eq_ok call
    cases localBranch with
    | inr found =>
      have same : found.2 = input := by
        cases route with
        | none => exact nomatch Result.ok_injective localAt
        | some _ =>
          obtain ⟨_, _, localAt⟩ := bind_eq_ok localAt
          obtain ⟨installed, _, localAt⟩ := bind_eq_ok localAt
          obtain ⟨branch, selected, localAt⟩ := bind_eq_ok localAt
          cases branch with
          | inl _ => exact nomatch Result.ok_injective localAt
          | inr value =>
            cases Sum.inr.inj (Result.ok_injective localAt)
            cases installed with
            | false => exact nomatch Result.ok_injective selected
            | true =>
              obtain ⟨visible, _, selected⟩ := bind_eq_ok selected
              cases visible with
              | false => exact nomatch Result.ok_injective selected
              | true => exact (congrArg Prod.snd (Sum.inr.inj (Result.ok_injective selected))).symm
      cases Result.ok_injective call
      change output = input at same
      subst output
      exact ⟨.refl _, rfl, .of_eq rfl⟩
    | inl pending =>
      obtain ⟨_, _, call⟩ := bind_eq_ok call
      obtain ⟨taken, _, call⟩ := bind_eq_ok call
      obtain ⟨branch, selected, call⟩ := bind_eq_ok call
      cases branch with
      | inr found =>
        have same : found.2 = input := by
          cases taken with
          | false => exact nomatch Result.ok_injective selected
          | true =>
            obtain ⟨visible, _, selected⟩ := bind_eq_ok selected
            cases visible with
            | false => exact nomatch Result.ok_injective selected
            | true => exact (congrArg Prod.snd (Sum.inr.inj (Result.ok_injective selected))).symm
        cases Result.ok_injective call
        change output = input at same
        subst output
        exact ⟨.refl _, rfl, .of_eq rfl⟩
      | inl _ =>
        obtain ⟨slot, _, call⟩ := bind_eq_ok call
        obtain ⟨reservation, reservedAt, call⟩ := bind_eq_ok call
        cases reservation with
        | inr found =>
          cases Result.ok_injective call
          cases slot with
          | none => exact nomatch Result.ok_injective reservedAt
          | some pair =>
            rcases pair with ⟨parent, number⟩
            obtain ⟨_, _, reservedAt⟩ := bind_eq_ok reservedAt
            obtain ⟨visible, _, reservedAt⟩ := bind_eq_ok reservedAt
            obtain ⟨branch, selected, reservedAt⟩ := bind_eq_ok reservedAt
            cases branch with
            | inl _ => exact nomatch Result.ok_injective reservedAt
            | inr value =>
              cases Sum.inr.inj (Result.ok_injective reservedAt)
              cases visible with
              | false => exact nomatch Result.ok_injective selected
              | true =>
                obtain ⟨reserved, _, selected⟩ := bind_eq_ok selected
                cases reserved with
                | false => exact nomatch Result.ok_injective selected
                | true =>
                  simp only [↓reduceIte] at selected
                  split at selected
                  · cases Sum.inr.inj (Result.ok_injective selected)
                    exact ⟨.refl _, rfl, .of_eq rfl⟩
                  · obtain ⟨nameKey, keyAt, selected⟩ := bind_eq_ok selected
                    rw [nameKey_clone nameKey, bind_ok] at selected
                    cases nameKey with
                    | Root | Num _ _ => exact nomatch Result.ok_injective selected
                    | Str _ _ =>
                      simp only [lift, bind_ok] at selected
                      obtain ⟨⟨_, _⟩, named, selected⟩ := bind_eq_ok selected
                      cases Sum.inr.inj (Result.ok_injective selected)
                      exact ⟨.str named (.suffix keyAt), rfl, .of_eq rfl⟩
        | inl recursor =>
          cases pending with
          | some _ => cases Result.ok_injective call; exact ⟨.refl _, rfl, .of_eq rfl⟩
          | none =>
            obtain ⟨hasCopy, _, call⟩ := bind_eq_ok call
            cases hasCopy with
            | true => cases Result.ok_injective call; exact ⟨.refl _, rfl, .of_eq rfl⟩
            | false =>
              obtain ⟨⟨relocated, named⟩, moved, call⟩ := bind_eq_ok call
              have prefixFrame := minted_prefix_frame moved
              obtain ⟨⟨receiver, useExact⟩, receiverAt, call⟩ := bind_eq_ok call
              have receiverEq : receiver = named := by
                split at receiverAt
                · split at receiverAt
                  · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
                    split at receiverAt
                    · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
                    · obtain ⟨_, _, receiverAt⟩ := bind_eq_ok receiverAt
                      exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
                  · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
                · exact (Prod.mk.inj (Result.ok_injective receiverAt)).1.symm
              subst receiver
              cases useExact with
              | true =>
                cases Result.ok_injective call
                exact ⟨prefixFrame.1, prefixFrame.2.1, .of_eq prefixFrame.2.2⟩
              | false =>
                obtain ⟨branch, selected, call⟩ := bind_eq_ok call
                have selectedFrame := tryRelocated_frame (named := named) (n := requested)
                  (recursor := recursor) (relocated := relocated) selected
                cases branch with
                | inr found =>
                  obtain ⟨_, _⟩ := found
                  cases Result.ok_injective call
                  exact ⟨prefixFrame.1.trans selectedFrame.1, selectedFrame.2.1.trans prefixFrame.2.1,
                    (ViewNameMapFrame.of_eq prefixFrame.2.2).trans selectedFrame.2.2⟩
                | inl found =>
                  obtain ⟨next, _⟩ := found
                  simp only [lift, bind_ok] at call
                  obtain ⟨⟨_, interned⟩, nameAt, call⟩ := bind_eq_ok call
                  obtain ⟨⟨minted, _⟩, mintAt, call⟩ := bind_eq_ok call
                  obtain ⟨_, addedMinted, call⟩ := bind_eq_ok call
                  obtain ⟨_, addedLocal, call⟩ := bind_eq_ok call
                  obtain ⟨_, _, call⟩ := bind_eq_ok call
                  obtain ⟨self4, href, call⟩ := bind_eq_ok call
                  obtain ⟨hrec, -⟩ := refresh_context_progress href
                  cases Result.ok_injective call
                  have internFrame : DeclarationFrame next { next with env := interned } :=
                    DeclarationFrame.str nameAt .copyMarker
                  obtain ⟨mintFrame, mintTerms, mintViews⟩ := mint_copy_frame _ _ _ mintAt
                  have refFrame : DeclarationFrame minted output ∧ output.t = minted.t := by
                    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                    · rw [hrec]; exact DeclsKept.refl _
                    · rw [hrec]
                    · intro hnt hc; rw [hrec]; exact ⟨hnt, hc⟩
                    · rw [hrec]
                    · rw [hrec]; exact .refl _
                    · rw [hrec]
                  have refMaps : ViewNameMapFrame minted.views output.views := by
                    rw [hrec]
                    exact ⟨map_insert_flat addedLocal,
                      map_insert_flat addedMinted, rfl⟩
                  exact ⟨prefixFrame.1.trans (selectedFrame.1.trans ((internFrame.trans mintFrame).trans refFrame.1)),
                    refFrame.2.trans (mintTerms.trans (selectedFrame.2.1.trans prefixFrame.2.1)),
                    (ViewNameMapFrame.of_eq prefixFrame.2.2).trans
                      (selectedFrame.2.2.trans ((ViewNameMapFrame.of_eq mintViews).trans refMaps))⟩

/-- Name relocation preserves the effective declaration map and the rows saved
by the active partial-definition mask. -/
theorem view_declaration_name_frame {input output : parse.Input} {requested key : U32} {protect : Bool}
    (call : parse.views.Input.view_declaration_name input requested protect = Result.ok (key, output)) :
    DeclarationFrame input output ∧ output.t = input.t := by
  obtain ⟨frame, terms, _⟩ := view_declaration_name_frames call
  exact ⟨frame, terms⟩

/-- Name relocation updates the local and minted overlays while retaining their
flat backings and the installed copy routes. -/
theorem view_declaration_name_map_backing {input output : parse.Input} {requested key : U32} {protect : Bool}
    (call : parse.views.Input.view_declaration_name input requested protect = Result.ok (key, output)) :
    output.views.«local».flat = input.views.«local».flat ∧
    output.views.minted.flat = input.views.minted.flat ∧ output.views.copy_of = input.views.copy_of :=
  (view_declaration_name_frames call).2.2

private theorem display_frame (input : parse.Input) :
    ∀ (key : U32) (out : U32 × parse.Input),
      parse.views.Input.display input key = Result.ok out →
      DeclarationFrame input out.2 ∧ out.2.views = input.views ∧ out.2.t = input.t := by
  partial_induct parse.views.Input.display
  intro loop ih key out call
  dsimp only at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨copy, _, call⟩ := bind_eq_ok call
  cases copy with
  | some _ =>
    cases Result.ok_injective call
    exact ⟨.refl _, rfl, rfl⟩
  | none =>
    obtain ⟨keyData, read, call⟩ := bind_eq_ok call
    rw [nameKey_clone keyData, bind_ok] at call
    cases keyData with
    | Root =>
      cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl⟩
    | Str parent suffix | Num parent suffix =>
      obtain ⟨⟨display, next⟩, step, call⟩ := bind_eq_ok call
      obtain ⟨frame, views, terms⟩ := ih parent (display, next) step
      simp only [Aeneas.Std.uncurry_apply_pair] at call
      split at call
      · cases Result.ok_injective call
        exact ⟨frame, views, terms⟩
      · try simp only [lift, bind_ok] at call
        obtain ⟨⟨_, _⟩, interned, call⟩ := bind_eq_ok call
        cases Result.ok_injective call
        exact ⟨by first | exact frame.str_after interned (.suffix read) | exact frame.trans (.num interned),
          views, terms⟩

theorem display_name_frame {input output : parse.Input} {requested key : U32}
    (call : parse.views.Input.display_name input requested = Result.ok (key, output)) :
    DeclarationFrame input output ∧ output.views = input.views ∧ output.t = input.t := by
  unfold parse.views.Input.display_name at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call
    split at call
    · cases Result.ok_injective call
      exact ⟨.refl _, rfl, rfl⟩
    · exact display_frame _ _ _ call
  · exact display_frame _ _ _ call

end Layered.Check.ModuleCodec
