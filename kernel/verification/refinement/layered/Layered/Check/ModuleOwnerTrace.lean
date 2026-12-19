import Layered.Terms.MetaExact
import Layered.Check.ModuleRegistration
import Layered.Check.ModuleNameFrame

/-! # Declaration ownership at native registration -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (hashMap_insert_spec hashMap_get_spec eqSpec_u32 vec_push_val)

namespace Layered.Check.ModuleCodec

def _root_.Kernel.storage.packed.OwnerMap.backing (m : storage.packed.OwnerMap) := (m.base, m.layers)

/-- The selected route updates one private entry, preserves both immutable sources, and
records the previous private value if a journal is open. -/
theorem owner_insert_parts {before after : storage.packed.OwnerMap} {key : U32} {value : U32 × U32}
    (call : before.insert key value = Result.ok after) :
    ∃ old,
      std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher before.local key value = Result.ok (old, after.local) ∧
      after.backing = before.backing ∧
      match before.undo with
      | none => after.undo = none
      | some undo =>
        ∃ entries : alloc.vec.Vec (U32 × Option (U32 × U32)),
          after.undo = some { undo with entries } ∧
          entries.val = undo.entries.val ++ [(key, old)] := by
  unfold storage.packed.OwnerMap.insert at call
  obtain ⟨_, -, call⟩ := bind_eq_ok call
  obtain ⟨route, routed, call⟩ := bind_eq_ok call
  cases route with
  | inr out =>
    cases Result.ok_injective call
    split at routed
    · dsimp only at routed
      split at routed
      · rename_i unmarked
        obtain ⟨⟨old, localMap⟩, inserted, routed⟩ := bind_eq_ok routed
        cases Result.ok_injective routed
        have absent : before.undo = none := by simpa [core.option.Option.is_none] using unmarked
        refine ⟨old, inserted, rfl, ?_⟩
        simp [absent]
      · cases Result.ok_injective routed
    · cases Result.ok_injective routed
  | inl proceed =>
    have heq : proceed = before := by
      split at routed
      · split at routed
        · obtain ⟨⟨_, _⟩, -, routed⟩ := bind_eq_ok routed
          cases Result.ok_injective routed
        · exact (Sum.inl.inj (Result.ok_injective routed)).symm
      · exact (Sum.inl.inj (Result.ok_injective routed)).symm
    subst proceed
    obtain ⟨_, -, call⟩ := bind_eq_ok call
    obtain ⟨_, -, call⟩ := bind_eq_ok call
    obtain ⟨next, hn, call⟩ := bind_eq_ok call
    have lengthOnly : ∃ n, next = { before with len := n } := by
      split at hn
      · exact ⟨before.len, (Result.ok_injective hn).symm⟩
      · split at hn
        · exact ⟨before.len, (Result.ok_injective hn).symm⟩
        · obtain ⟨n, -, hn⟩ := bind_eq_ok hn
          exact ⟨n, (Result.ok_injective hn).symm⟩
    obtain ⟨_, rfl⟩ := lengthOnly
    obtain ⟨⟨old, _⟩, inserted, call⟩ := bind_eq_ok call
    split at call
    · rename_i absent
      cases Result.ok_injective call
      refine ⟨old, inserted, rfl, ?_⟩
      simp only at absent
      simp [absent]
    · rename_i undo present
      obtain ⟨entries, pushed, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      refine ⟨old, inserted, rfl, ?_⟩
      simp only at present
      rw [present]
      exact ⟨entries, rfl, vec_push_val pushed⟩

/-- The append-only body of owner registration updates one key and leaves the
mapped backing and other lookups fixed. -/
theorem owner_entry_insert {before after : storage.packed.OwnerMap}
    {key : U32} {value : U32 × U32}
    (call : storage.packed.OwnerMap.insert before key value = Result.ok after) :
    ∀ n, storage.packed.OwnerMap.lookup_entry after n =
      if n = key then Result.ok (some value) else storage.packed.OwnerMap.lookup_entry before n := by
  obtain ⟨old, inserted, frame, -⟩ := owner_insert_parts call
  obtain ⟨backing, layers⟩ := Prod.mk.inj frame
  obtain ⟨_, selected, other⟩ := hashMap_insert_spec _ _ _ eqSpec_u32 _ _ _ _ old inserted
  intro n
  have lookup (om : storage.packed.OwnerMap) :
      std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
        rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (core.borrow.Borrow.Blanket U32) U32.Insts.CoreHashHash core.cmp.EqU32 om.local n =
      Result.ok (om.local.contents.lookup n) :=
    hashMap_get_spec _ _ _ eqSpec_u32 om.local n
  unfold storage.packed.OwnerMap.lookup_entry
  rw [lookup after, lookup before]
  by_cases same : n = key
  · subst n
    simp only [selected, bind_ok, eq_self, ↓reduceIte]
  · simp only [other n same, backing, layers, same, ↓reduceIte]

/-- The order of actual registrations, including the display supplied
to the owner map at each call. -/
inductive OwnerRegistrations : List U32 → parse.views.ModuleViews → parse.views.ModuleViews → Prop where
  | nil {views} : OwnerRegistrations ([] : List _) views views
  | cons {key display rest before middle after environment flag}
      (write : before.register key display environment = Result.ok (flag, middle))
      (remaining : OwnerRegistrations rest middle after) :
      OwnerRegistrations (key :: rest) before after

theorem OwnerRegistrations.artifact_cons {before middle : parse.Input} {after : parse.views.ModuleViews}
    {key display : U32} {rest : List U32}
    (write : parse.views.Input.register_artifact_declaration before key display = Result.ok middle)
    (remaining : OwnerRegistrations rest middle.views after) :
    OwnerRegistrations (key :: rest) before.views after := by
  unfold parse.views.Input.register_artifact_declaration at write
  obtain ⟨⟨flag, views⟩, registered, write⟩ := bind_eq_ok write
  simp only [Aeneas.Std.uncurry_apply_pair] at write
  have hviews : middle.views = views := by
    split at write
    · rw [(refresh_context_progress write).1]
    · cases Result.ok_injective write; rfl
  rw [hviews] at remaining
  exact .cons registered remaining

theorem OwnerRegistrations.append {left right : List U32} {before middle after : parse.views.ModuleViews}
    (first : OwnerRegistrations left before middle) (rest : OwnerRegistrations right middle after) :
    OwnerRegistrations (left ++ right) before after := by
  induction first with
  | nil => exact rest
  | cons write _ ih => exact .cons write (ih rest)

/-- The state used to associate a public module ID with its internal ordinal. -/
abbrev moduleIdentityFields (views : parse.views.ModuleViews) :=
  (views.closures, views.modules, views.native_modules, views.native_indices)

theorem register_view_fields {views after : parse.views.ModuleViews}
    {key display : U32} {environment : env.Environment} {flag : Bool}
    (call : views.register key display environment = Result.ok (flag, after)) :
    moduleViewFields after = moduleViewFields views ∧
      moduleIdentityFields after = moduleIdentityFields views := by
  unfold parse.views.ModuleViews.register at call
  unwind call
  all_goals cases Result.ok_injective call; exact ⟨rfl, rfl⟩

theorem OwnerRegistrations.viewFields {keys : List U32} {before after : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before after) :
    moduleViewFields after = moduleViewFields before ∧
      moduleIdentityFields after = moduleIdentityFields before := by
  induction trace with
  | nil => exact ⟨rfl, rfl⟩
  | cons write _ ih =>
    obtain ⟨views, identities⟩ := register_view_fields write
    exact ⟨ih.1.trans views, ih.2.trans identities⟩

theorem OwnerRegistrations.moduleIdentity {keys : List U32} {before after : parse.views.ModuleViews}
    (trace : OwnerRegistrations keys before after) :
    moduleIdentityFields after = moduleIdentityFields before := trace.viewFields.2

/-- Reading a display before native registration changes the name arena,
and the owner update uses the same view that entered that read. -/
theorem owner_registrations_of_block {keys : List U32} {before after : parse.Input}
    (trace : RegisterBlockRows keys before after) : OwnerRegistrations keys before.views after.views := by
  induction trace with
  | nil => exact .nil
  | @cons key display rest input named changed views after displayed written _ ih =>
    rw [(display_name_frame displayed).2.1] at written
    exact .cons written ih

private theorem PrimaryRecursorNames.views {parents keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.PrimaryRecursorNames parents before keys after) : after.views = before.views := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem AuxiliaryRecursorNames.views {parent : U32} {start : Nat} {keys : List U32}
    {before after : parse.Input}
    (trace : Layered.Check.AuxiliaryRecursorNames parent start before keys after) : after.views = before.views := by
  induction trace with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact ih

private abbrev RegistrationFrame (before after : parse.Input) :=
  Layered.Check.DeclsKept before.env after.env ∧
    DecoderNameSteps before.env after.env ∧ after.t = before.t

private theorem RegistrationFrame.trans {a b c : parse.Input}
    (first : RegistrationFrame a b) (second : RegistrationFrame b c) : RegistrationFrame a c :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, second.2.2.trans first.2.2⟩

private theorem registration_str_name {before : parse.Input} {after : env.Environment}
    {parent key : U32} {text : Str}
    (call : before.env.str_name parent text = Result.ok (key, after))
    (decoded : ∃ spelling, Leap.EndStatement.strToUTF8? text = some spelling) :
    RegistrationFrame before { before with env := after } :=
  ⟨str_name_decl_frame call, .str (.refl _) (.decoded decoded.choose_spec) call, rfl⟩

private theorem registration_text {s : String} {text : Str}
    (read : StdModel.strOfString s = Result.ok text) : Leap.EndStatement.strToUTF8? text = some s := by
  unfold StdModel.strOfString at read
  dsimp only at read
  split at read
  · cases Result.ok_injective read
    unfold Leap.EndStatement.strToUTF8?
    have bytes : ByteArray.mk ((Slice.from _ (by assumption) : Slice U8).val.toArray.map
        (fun b => b.val.toUInt8)) = s.toByteArray := by
      apply ByteArray.ext
      apply Array.ext'
      simp only [Slice.from_val, Array.toList_map, List.map_map]
      rw [Leap.Refinement.Terms.byteArray_toList_eq_data_toList]
      simp [Function.comp_def]
    rw [bytes]
    simp [String.fromUTF8?, s.isValidUTF8]
  · exact (vis_not_ok read).elim

private theorem PrimaryRecursorNames.registrationFrame {parents keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.PrimaryRecursorNames parents before keys after) : RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons allocated _ ih =>
    exact (registration_str_name allocated ⟨"rec", registration_text (Layered.Check.strOfString_toStr (by rw [U32.max_eq]; decide +kernel))⟩).trans ih

private theorem AuxiliaryRecursorNames.registrationFrame {parent : U32} {start : Nat}
    {keys : List U32} {before after : parse.Input}
    (trace : Layered.Check.AuxiliaryRecursorNames parent start before keys after) :
    RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons _ _ _ deref allocated _ ih =>
    exact (registration_str_name allocated ⟨_, registration_text deref⟩).trans ih

private theorem RegisterBlockRows.registrationFrame {keys : List U32} {before after : parse.Input}
    (trace : RegisterBlockRows keys before after) : RegistrationFrame before after := by
  induction trace with
  | nil => exact ⟨.refl _, .refl _, rfl⟩
  | cons displayed _ _ ih =>
    obtain ⟨frame, _, terms⟩ := display_name_frame displayed
    exact ⟨frame.1.trans ih.1, frame.2.2.2.2.trans ih.2.1, ih.2.2.trans terms⟩

private theorem OwnerRegistrations.identityColumn {keys : List U32}
    {before after : parse.views.ModuleViews} (trace : OwnerRegistrations keys before after) :
    after.identities = before.identities := by
  induction trace with
  | nil => rfl
  | cons write _ ih =>
    apply ih.trans
    unfold parse.views.ModuleViews.register at write
    unwind write
    all_goals cases Result.ok_injective write; rfl

/-- Registration appends its collected handles precisely when the active identity slot is populated. -/
theorem register_installed_blocks {before after : parse.Input} {names types : Slice U32}
    (call : parse.views.Input.register_installed before names types = Result.ok after) :
    ∃ (installed : alloc.vec.Vec U32) (registered : parse.views.ModuleViews) (record : Bool),
      OwnerRegistrations installed.val before.views registered ∧
      core.option.Option.is_some_and
        parse.views.Input.register_installed.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool
        before.views.current before.views.identities = Result.ok record ∧
      after.views = { registered with installed_blocks := after.views.installed_blocks } ∧
      after.views.installed_blocks.val =
        (if record then before.views.installed_blocks.val ++ [installed]
         else before.views.installed_blocks.val) ∧
      Layered.Check.DeclsKept before.env after.env ∧
      DecoderNameSteps before.env after.env ∧ after.t = before.t ∧
      (types.val = [] → installed.val = names.val) := by
  unfold parse.views.Input.register_installed at call
  obtain ⟨initial, copied, call⟩ := bind_eq_ok call
  obtain ⟨⟨primary, primaryKeys, endIdx⟩, primaries, call⟩ := bind_eq_ok call
  obtain ⟨first, firstAt, call⟩ := bind_eq_ok call
  obtain ⟨⟨prepared, installed⟩, auxiliaries, call⟩ := bind_eq_ok call
  obtain ⟨⟨registered, changed⟩, rows, call⟩ := bind_eq_ok call
  simp only [Aeneas.Std.uncurry_apply_pair] at call
  obtain ⟨self4, refreshed, call⟩ := bind_eq_ok call
  have hs4 : self4.views = registered.views ∧ self4.env = registered.env ∧ self4.t = registered.t := by
    split at refreshed
    · rw [(refresh_context_progress refreshed).1]; exact ⟨rfl, rfl, rfl⟩
    · cases Result.ok_injective refreshed; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨generated, primaryVector, _, primaryTrace⟩ :=
    Layered.Check.register_primary_recursors _ _ _ _ _ _ _ primaries
  have nonInductive (noTypes : types.val = []) : installed.val = names.val := by
    have noFirst : core.slice.Slice.first types = Result.ok none := by
      unfold core.slice.Slice.first
      simp only [noTypes]
      rfl
    have noFirstAt := Result.ok_injective (firstAt.symm.trans noFirst)
    rw [noFirstAt] at auxiliaries
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective auxiliaries)
    have noGenerated : generated = [] := by
      rw [noTypes, List.drop_nil] at primaryTrace
      cases primaryTrace
      rfl
    have cloneSpec := alloc.slice.Slice.to_vec_spec core.clone.CloneU32 names (fun _ _ => rfl)
    rw [copied, WP.spec_ok] at cloneSpec
    simpa only [primaryVector, noGenerated, List.append_nil] using! congrArg Slice.val cloneSpec.symm
  have preparedAt : prepared.views = before.views ∧ RegistrationFrame before prepared := by
    split at auxiliaries
    · cases Result.ok_injective auxiliaries
      exact ⟨PrimaryRecursorNames.views primaryTrace, PrimaryRecursorNames.registrationFrame primaryTrace⟩
    · rename_i first
      obtain ⟨found, _, auxiliaries⟩ := bind_eq_ok auxiliaries
      cases found with
      | Err _ => exact (vis_not_ok (show Result.fail .panic = _ from auxiliaries)).elim
      | Ok row =>
        cases kind : row.kind <;> simp only [kind] at auxiliaries <;> try exact (vis_not_ok auxiliaries).elim
        case Inductive =>
          obtain ⟨_, _, _, auxTrace⟩ := Layered.Check.register_auxiliary_recursors _ _ _ _ _ _ _ _ _ auxiliaries
          exact ⟨(AuxiliaryRecursorNames.views auxTrace).trans (PrimaryRecursorNames.views primaryTrace),
            (PrimaryRecursorNames.registrationFrame primaryTrace).trans
              (AuxiliaryRecursorNames.registrationFrame auxTrace)⟩
  have writes := Layered.Check.register_installed_rows installed _ _ _ _ _ rows
  have trace := owner_registrations_of_block writes
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero, preparedAt.1] at trace
  have physical := preparedAt.2.trans (RegisterBlockRows.registrationFrame writes)
  obtain ⟨record, test, call⟩ := bind_eq_ok call
  have keptCurrent : registered.views.current = before.views.current := congrArg (·.2.1) trace.viewFields.1
  have keptBlocks : registered.views.installed_blocks = before.views.installed_blocks := congrArg (·.2.2.2) trace.viewFields.1
  simp only [hs4.1, keptCurrent, trace.identityColumn] at test
  have finished : after.views = { registered.views with installed_blocks := after.views.installed_blocks } ∧
      after.views.installed_blocks.val =
        (if record then before.views.installed_blocks.val ++ [installed]
         else before.views.installed_blocks.val) ∧
      after.env = registered.env ∧ after.t = registered.t := by
    cases record with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at call ⊢
      cases Result.ok_injective call
      exact ⟨by rw [hs4.1], by rw [hs4.1, keptBlocks], hs4.2⟩
    | true =>
      simp only [↓reduceIte] at call ⊢
      obtain ⟨blocks, appended, call⟩ := bind_eq_ok call
      cases Result.ok_injective call
      exact ⟨by rw [hs4.1], (vec_push_val appended).trans (by rw [hs4.1, keptBlocks]), hs4.2⟩
  exact ⟨installed, registered.views, record, trace, test, finished.1, finished.2.1,
    finished.2.2.1.symm ▸ physical.1, finished.2.2.1.symm ▸ physical.2.1,
    finished.2.2.2.trans physical.2.2, nonInductive⟩

/-- The writing vector is exactly the vector registered in the active native view. -/
theorem register_installed_native {before after : parse.Input} {names types : Slice U32}
    {current : U32} {identity : alloc.sync.Arc Str} (active : before.views.current = some current)
    (native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord before.views.identities
      (UScalar.cast .Usize current) = Result.ok (some identity))
    (call : parse.views.Input.register_installed before names types = Result.ok after) :
    ∃ (installed : alloc.vec.Vec U32) (registered : parse.views.ModuleViews),
      OwnerRegistrations installed.val before.views registered ∧
      after.views = { registered with installed_blocks := after.views.installed_blocks } ∧
      after.views.installed_blocks.val = registered.installed_blocks.val ++ [installed] ∧
      Layered.Check.DeclsKept before.env after.env ∧
      DecoderNameSteps before.env after.env ∧ after.t = before.t ∧
      (types.val = [] → installed.val = names.val) := by
  obtain ⟨installed, registered, record, trace, test, view, blocks, decls, names, terms, noTypes⟩ :=
    register_installed_blocks call
  simp only [active, core.option.Option.is_some_and, lift, bind_ok,
    parse.views.Input.register_installed.closure.Insts.CoreOpsFunctionFnOnceTupleU32Bool.call_once,
    native, core.option.Option.is_some, Option.isSome] at test
  have reported := (Result.ok_injective test).symm
  subst record
  have kept : registered.installed_blocks = before.views.installed_blocks := congrArg (·.2.2.2) trace.viewFields.1
  exact ⟨installed, registered, trace, view, by simpa only [↓reduceIte, kept] using blocks,
    decls, names, terms, noTypes⟩

end Layered.Check.ModuleCodec
