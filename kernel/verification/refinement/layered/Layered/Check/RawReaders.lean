import Layered.Check.BuiltinsValidateFrame
import Layered.Check.PoolRelease
import Layered.Check.StorePool
import Layered.Check.PooledNameRows
import Layered.Check.Transaction
import Layered.Check.EnvOKSteps
import Layered.Session.Reach
import Layered.Check.GenerateInner
import Layered.Check.FlushFrames
import Layered.Check.InputBuilders
import Layered.Session.DeclsCut
import Layered.Check.Iter

/-! Reader obligations for literal admission on inputs constructed by the raw trace. -/
set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Leap.Refinement.Terms Layered.Session
namespace Layered.Check

theorem Spelled.intern {ev ev' : env.Environment} {nm}
    (tables : NameTablesOK ev) (tables' : NameTablesOK ev') (rows : ev'.decls = ev.decls)
    (names : ArenaExtends ev.names ev'.names) (keys : ArenaExtends ev.name_keys ev'.name_keys)
    (grow : NamesGrow ev ev') (fixed_ : nm ∈ fixedSpellings) (spelled : Spelled ev nm) : Spelled ev' nm := by
  obtain ⟨n, d, get, den, row⟩ := spelled
  have den' : NameKeyDenotes (arenaCell ev'.name_keys) n nm := by
    clear fixed_ get row
    induction den with
    | root hk => exact .root (keys _ _ hk)
    | str hk hu _ ih => exact .str (keys _ _ hk) hu ih
    | num hk _ ih => exact .num (keys _ _ hk) ih
  refine ⟨n, d, ?_, den', rows ▸ row⟩
  rcases grow.2 tables'.1.bounded (toStr (nm.toStringWithSep "." false)) with eq | ⟨m, hm, _⟩
  · exact eq.trans get
  · have eq := Layered.Session.spelling_of_mapped tables' fixed_ den' (names _ _ (tables.2.2.2.2.2.1 _ _ get)) hm
    exact eq ▸ hm

theorem spelling_row {input : parse.Input} {text n} (run : parse.views.Input.spelling input text = Result.ok (some n)) :
    nameGet input.env text = Result.ok (some n) ∧ ∃ d, lookupDeclInMap input.env.decls n = Result.ok (some d) := by
  unfold parse.views.Input.spelling at run
  simp only [env.Environment.impl.name_map, bind_ok] at run
  obtain ⟨o, lookup, run⟩ := bind_eq_ok run
  cases o with
  | none => cases Result.ok_injective run
  | some m =>
    obtain ⟨vis, _, run⟩ := bind_eq_ok run
    split at run
    · simp only [env.Environment.impl.decls, storage.Map.contains_key, bind_ok, alloc.sync.Arc.deref,
        Aeneas.Std.bind_assoc] at run
      obtain ⟨decl, row, run⟩ := bind_eq_ok run
      cases decl with
      | none => cases Result.ok_injective run
      | some d =>
        obtain ⟨v, _, run⟩ := bind_eq_ok run
        cases v <;> simp [core.bool.Bool.then_some] at run
        subst n
        exact ⟨lookup, d, row⟩
    · cases Result.ok_injective run

private theorem literal_loop_spells (input : parse.Input) :
    ∀ it, parse.Input.literal_dependencies_loop it input = Result.ok (.Ok ()) →
      ∀ text ∈ sliceRest it, ∃ n, parse.views.Input.spelling input text = Result.ok (some n) := by
  partial_induct parse.Input.literal_dependencies_loop
  intro loop ih it run
  obtain ⟨⟨o, it'⟩, next, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest next
  cases hs : sliceRest it with
  | nil => simp
  | cons x xs =>
    rw [hs] at head tail
    cases head
    obtain ⟨o, spells, run⟩ := bind_eq_ok run
    cases o with
    | none =>
      simp only [core.option.Option.is_none] at run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨_, _, run⟩ := bind_eq_ok run
      obtain ⟨r, _, run⟩ := bind_eq_ok run
      cases r with
      | Err _ =>
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
      | Ok n =>
        obtain ⟨r, _, run⟩ := bind_eq_ok run
        cases r with
        | Err _ => cases Result.ok_injective run
        | Ok _ =>
          obtain ⟨_, _, run⟩ := bind_eq_ok run
          cases Result.ok_injective run
    | some n =>
      intro text member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨n, spells⟩
      · simp [core.option.Option.is_none] at run
        exact ih _ run _ (tail ▸ member)

private theorem spelling_spelled {input : parse.Input} {nm n}
    (tables : NameTablesOK input.env) (literal : nm ∈ strLitNames)
    (spells : parse.views.Input.spelling input (toStr (nm.toStringWithSep "." false)) = Result.ok (some n)) :
    Spelled input.env nm := by
  obtain ⟨lookup, d, row⟩ := spelling_row spells
  obtain ⟨plain, nonempty⟩ := fixed_plain _ (strLit_fixed _ literal)
  exact ⟨n, d, lookup, display_denotes tables plain nonempty (tables.2.2.2.2.2.1 _ _ lookup) (bv_strLit literal), row⟩

theorem literal_dependencies_spelled {input : parse.Input} {names : Slice Str} {nm}
    (tables : NameTablesOK input.env) (literal : nm ∈ strLitNames)
    (member : toStr (nm.toStringWithSep "." false) ∈ names.val)
    (run : parse.Input.literal_dependencies input names = Result.ok (.Ok ())) : Spelled input.env nm := by
  unfold parse.Input.literal_dependencies at run
  obtain ⟨it, iter, run⟩ := bind_eq_ok run
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at iter
  cases Result.ok_injective iter
  obtain ⟨n, spells⟩ := literal_loop_spells input _ run _ (by simpa [sliceRest] using member)
  exact spelling_spelled tables literal spells

private theorem nat_text {nm : Lean.Name} (member : nm ∈ natLitNames) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.NAT_LITERAL_NAMES).val := by
  have eq : (Array.to_slice term.NAT_LITERAL_NAMES).val = natLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.NAT_LITERAL_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

private theorem str_text {nm : Lean.Name} (member : nm ∈ strLitNames) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.STRING_LITERAL_NAMES).val := by
  have eq : (Array.to_slice term.STRING_LITERAL_NAMES).val = strLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.STRING_LITERAL_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

private theorem core_text {nm : Lean.Name} (member : nm ∈ (strLitNames.take 10)) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.STRING_CORE_NAMES).val := by
  have eq : (Array.to_slice term.STRING_CORE_NAMES).val = (strLitNames.take 10).map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.STRING_CORE_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

private theorem byte_text {nm : Lean.Name} (member : nm ∈ byteArrayLitNames) :
    toStr (nm.toStringWithSep "." false) ∈ (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES).val := by
  have eq : (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES).val = byteArrayLitNames.map (fun n => toStr (n.toStringWithSep "." false)) := by
    unfold term.BYTE_ARRAY_LITERAL_NAMES
    rfl
  exact eq ▸ List.mem_map_of_mem member

theorem nat_dependencies_spelled {input : parse.Input} (tables : NameTablesOK input.env)
    (run : parse.Input.literal_dependencies input (Array.to_slice term.NAT_LITERAL_NAMES) = Result.ok (.Ok ())) :
    ∀ nm ∈ natLitNames, Spelled input.env nm := by
  intro nm member
  exact literal_dependencies_spelled tables (natLit_strLit _ member) (nat_text member) run

theorem string_dependencies_spelled {input : parse.Input} (tables : NameTablesOK input.env)
    (run : parse.Input.literal_dependencies input (Array.to_slice term.STRING_LITERAL_NAMES) = Result.ok (.Ok ())) :
    ∀ nm ∈ strLitNames, Spelled input.env nm := by
  intro nm member
  exact literal_dependencies_spelled tables member (str_text member) run

theorem byteArray_dependencies_spelled {input : parse.Input} (tables : NameTablesOK input.env)
    (run : parse.Input.literal_dependencies input (Array.to_slice term.BYTE_ARRAY_LITERAL_NAMES) = Result.ok (.Ok ())) :
    ∀ nm ∈ byteArrayLitNames, Spelled input.env nm := by
  intro nm member
  exact literal_dependencies_spelled tables (byteArrayLit_strLit _ member) (byte_text member) run

theorem byte_support_spelled {input out : parse.Input} (tables : NameTablesOK input.env)
    (cached : input.byte_array_package = true → ∀ nm ∈ byteArrayLitNames, Spelled input.env nm)
    (run : parse.Input.byte_array_literal_support input = Result.ok (.Ok (), out)) :
    ∀ nm ∈ byteArrayLitNames, Spelled input.env nm := by
  unfold parse.Input.byte_array_literal_support at run
  split at run
  · exact cached ‹_›
  · simp only [lift, bind_ok] at run
    obtain ⟨r, checked, run⟩ := bind_eq_ok run
    cases r with
    | Err e => cases Result.ok_injective run
    | Ok _ => exact byteArray_dependencies_spelled tables checked

theorem string_support_spelled {input out : parse.Input} (tables : NameTablesOK input.env)
    (cached : input.string_package = true → ∀ nm ∈ strLitNames, Spelled input.env nm)
    (run : parse.Input.string_literal_support input = Result.ok (.Ok (), out)) :
    ∀ nm ∈ strLitNames, Spelled input.env nm := by
  unfold parse.Input.string_literal_support at run
  split at run
  · exact cached ‹_›
  · simp only [lift, bind_ok] at run
    obtain ⟨r, checked, run⟩ := bind_eq_ok run
    cases r with
    | Err e => cases Result.ok_injective run
    | Ok u =>
      obtain ⟨k, hk, run⟩ := bind_eq_ok run
      obtain ⟨ok_, h, run⟩ := bind_eq_ok run
      cases ok_ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        obtain ⟨_, _, run⟩ := bind_eq_ok run
        cases Result.ok_injective run
      | true =>
        intro nm mem
        rw [← List.take_append_drop 10 strLitNames] at mem
        rcases List.mem_append.mp mem with core | extra
        · exact literal_dependencies_spelled tables (List.mem_of_mem_take core) (core_text core) checked
        · have lit : nm ∈ strLitNames := List.mem_of_mem_drop extra
          have texts : (strLitNames.drop 10).map (fun n => toStr (n.toStringWithSep "." false)) =
              [toStr "ByteArray", toStr "ByteArray.mk", toStr "Array", toStr "Array.mk",
               toStr "UInt8", toStr "UInt8.ofNat"] := rfl
          obtain ⟨n, spells⟩ := string_byte_slots hk h (toStr (nm.toStringWithSep "." false))
            (texts ▸ List.mem_map_of_mem extra)
          exact spelling_spelled tables lit spells

private def LiteralNames (ev : env.Environment) : expr_ast.Node → Prop
  | .Nat _ => ∀ nm ∈ natLitNames, Spelled ev nm
  | .Str _ => ∀ nm ∈ strLitNames, Spelled ev nm
  | .ByteArray _ => ∀ nm ∈ byteArrayLitNames, Spelled ev nm
  | _ => True

private def PendingLiterals (input : parse.Input) (todo : List U32) : Prop :=
  CachedPackages input.env (packageFlags input) ∧
  ∀ e nd, MarkedB input.dependencies e → termCell input.t.scope e.val = some nd →
    e ∉ todo → LiteralNames input.env nd

private theorem walk_literal_names {a b nd} (tables : NameTablesOK a.env)
    (cached : CachedPackages a.env (packageFlags a))
    (step : WalkLiteral a b nd) :
    LiteralNames a.env nd ∧ CachedPackages a.env (packageFlags b) := by
  cases nd with
  | Nat _ => exact ⟨nat_dependencies_spelled tables step.2, step.1 ▸ cached⟩
  | Str _ =>
    obtain ⟨c, call, _⟩ := step
    have result := string_support_spelled tables cached.1 call
    exact ⟨result, fun _ => result, fun _ nm m => result nm (byteArrayLit_strLit _ m)⟩
  | ByteArray _ =>
    obtain ⟨c, call, flags⟩ := step
    have result := byte_support_spelled tables cached.2 call
    obtain ⟨_, rfl⟩ := byte_array_literal_support_package call
    rw [flags]
    exact ⟨result, cached.1, fun _ => result⟩
  | _ => exact ⟨trivial, step ▸ cached⟩

private theorem walk_pending_literals {todo self out}
    (call : parse.Input.check_dependencies_loop_loop todo self = Result.ok out) (accepted : out.1 = .Ok ())
    (wf : TermStoreWF self.t.scope) (cells : TermCellsDecode self.t.scope) (tables : NameTablesOK self.env)
    (ready : PendingLiterals self todo.val) {root} (marked : MarkedB self.dependencies root) :
    PendingLiterals out.2.1 List.nil ∧ MarkedB out.2.1.dependencies root := by
  let P := fun (a : parse.Input) (xs : List U32) => NameTablesOK a.env → PendingLiterals a xs →
    MarkedB a.dependencies root → PendingLiterals out.2.1 List.nil ∧ MarkedB out.2.1.dependencies root
  refine depB_loop_induct P ?_ ?_ todo self call accepted wf cells tables ready marked
  · intro a eq _ ok_ old
    exact eq ▸ ⟨ok_, old⟩
  · intro a b tail next e nd cell ht he _ _ _ lit marks _ _ _ ih tables ready old
    obtain ⟨checked, flag⟩ := walk_literal_names tables ready.1 lit
    apply ih (he ▸ tables) _ (marks.1 root old)
    refine ⟨he ▸ flag, ?_⟩
    intro x node marked read done_
    rw [ht] at read
    rw [he]
    rcases marks.2.1 x marked with old | pending
    · by_cases eq : x = e
      · subst x
        cases Option.some.inj (read.symm.trans cell)
        exact checked
      · exact ready.2 x node old read (by simpa [eq] using (fun h => done_ (marks.2.2.1 x h) : x ∉ tail))
    · exact (done_ pending).elim

private theorem pending_of_admission {inp : parse.Input} (lit : LiteralAdmission inp)
    (plain : inp.recording_deps = false) : PendingLiterals inp List.nil := by
  refine ⟨lit.packages, fun e nd marked cell _ => ?_⟩
  have dep : DepMarked inp e := by simpa [DepMarked, plain] using marked
  cases nd with
  | Nat k => exact fun nm mem => lit.memo e nm dep ⟨e, .root, .inl ⟨⟨k, cell⟩, mem⟩⟩
  | Str x => exact fun nm mem => lit.memo e nm dep ⟨e, .root, .inr (.inl ⟨⟨x, cell⟩, mem⟩)⟩
  | ByteArray x => exact fun nm mem => lit.memo e nm dep ⟨e, .root, .inr (.inr ⟨⟨x, cell⟩, mem⟩)⟩
  | _ => trivial

private theorem literalAdmission_of_pending {inp : parse.Input} (ready : PendingLiterals inp List.nil)
    (plain : inp.recording_deps = false) (closed : DepClosed inp) : LiteralAdmission inp := by
  simp only [DepClosed, plain, Bool.false_eq_true, ↓reduceIte] at closed
  refine ⟨ready.1.1, ready.1.2, ?_⟩
  intro root nm marked literal
  simp only [DepMarked, plain, Bool.false_eq_true, ↓reduceIte] at marked
  obtain ⟨e, below, needs⟩ := literal
  have hit : MarkedB inp.dependencies e := by
    clear needs
    induction below with
    | root => exact marked
    | child _ cell mem ih => exact ((closed.closed _ _ ih cell).resolve_left List.not_mem_nil).2 _ mem
  rcases needs with ⟨⟨k, cell⟩, mem⟩ | ⟨⟨x, cell⟩, mem⟩ | ⟨⟨x, cell⟩, mem⟩
  · exact ready.2 e _ hit cell List.not_mem_nil nm mem
  · exact ready.2 e _ hit cell List.not_mem_nil nm mem
  · exact ready.2 e _ hit cell List.not_mem_nil nm mem

private theorem mark_dependency_fields {a b e flag} (call : parse.Input.mark_dependency a e = Result.ok (flag, b)) :
    packageFlags b = packageFlags a ∧ b.base_verdicts = a.base_verdicts := by
  unfold parse.Input.mark_dependency at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, _⟩, _, call⟩ := bind_eq_ok call
  cases old <;> dsimp only at call
  · split at call
    · iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
      cases Result.ok_injective call; exact ⟨rfl, rfl⟩
    · cases Result.ok_injective call; exact ⟨rfl, rfl⟩
  · cases Result.ok_injective call; exact ⟨rfl, rfl⟩

/-- On a raw input the plain dependency walk checks newly reached literals and reuses the spelling receipts on the nodes it had already marked. -/
theorem plain_dependencies_literals {a b : parse.Input} {root : U32}
    (plain : a.recording_deps = false) (tables : NameTablesOK a.env) (wf : TermStoreWF a.t.scope)
    (cells : TermCellsDecode a.t.scope) (closed : DepClosed a) (lit : LiteralAdmission a)
    (call : parse.Input.check_dependencies a root = Result.ok (.Ok (), b)) :
    b.base_verdicts = a.base_verdicts ∧ LiteralAdmission b ∧ ∀ nm, LiteralAt (termCell a.t.scope) root nm → Spelled a.env nm := by
  have ready := pending_of_admission lit plain
  obtain ⟨terms, envEq, _, recorded, closed', _⟩ := dep_ok wf cells closed call
  have endPlain := recorded.trans plain
  suffices post : b.base_verdicts = a.base_verdicts ∧ PendingLiterals b List.nil ∧ MarkedB b.dependencies root by
    have ok_ := literalAdmission_of_pending post.2.1 endPlain closed'
    exact ⟨post.1, ok_, fun nm needs => envEq ▸ ok_.memo root nm (by simpa [DepMarked, endPlain] using post.2.2) (terms ▸ needs)⟩
  unfold parse.Input.check_dependencies at call
  simp only [plain, Bool.false_eq_true, ↓reduceIte, term.Terms.Insts.CoreOpsDerefDerefStorage.deref, bind_ok] at call
  obtain ⟨_, _, call⟩ := bind_eq_ok call
  obtain ⟨deps, cover, call⟩ := bind_eq_ok call
  obtain ⟨⟨old, marked⟩, mark, call⟩ := bind_eq_ok call
  obtain ⟨ht, he, _, _, prev, markedAt, _⟩ := mark_dependency_ok mark
  have ⟨flag, sameBase⟩ := mark_dependency_fields mark
  change packageFlags marked = packageFlags a at flag
  change marked.env = a.env at he
  change marked.t = a.t at ht
  have markEq (u) : MarkedB marked.dependencies u ↔ u = root ∨ MarkedB a.dependencies u := by
    rw [markedAt]
    simp only [MarkedB, memo_cover_flag cover]
  have atRoot := (markEq root).2 (.inl rfl)
  have oldCells {x nd} (m : MarkedB a.dependencies x) (c : termCell marked.t.scope x.val = some nd) :
      LiteralNames marked.env nd := he ▸ ready.2 x nd m (ht ▸ c) List.not_mem_nil
  have cache : CachedPackages marked.env (packageFlags marked) := he ▸ flag ▸ ready.1
  cases old with
  | true =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have rootOld : MarkedB a.dependencies root := by
      change memoFlag deps root.val = true at prev
      rwa [memo_cover_flag cover] at prev
    exact ⟨sameBase, ⟨cache, fun u nd hit cell _ => oldCells (((markEq u).1 hit).elim (fun eq => eq ▸ rootOld) id) cell⟩, atRoot⟩
  | false =>
    obtain ⟨⟨_, v⟩, _, call⟩ := bind_eq_ok call
    obtain ⟨cleared, clear_, call⟩ := bind_eq_ok call
    obtain ⟨todo, pushed, call⟩ := bind_eq_ok call
    have empty : cleared.val = [] := by unfold alloc.vec.Vec.clear at clear_; cases Result.ok_injective clear_; rfl
    have one : todo.val = [root] := by
      unfold alloc.vec.Vec.push at pushed
      dsimp only at pushed
      split at pushed
      · cases Result.ok_injective pushed; simp [empty]
      · simp at pushed
    obtain ⟨⟨r, visited, rest⟩, walk, call⟩ := bind_eq_ok call
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    have base := depB_loop_induct (out := (.Ok (), visited, rest)) (fun inp _ => visited.base_verdicts = inp.base_verdicts)
      (fun _ eq => congrArg parse.Input.base_verdicts eq)
      (fun _ _ _ _ _ _ _ _ _ _ _ hb _ _ _ _ _ ih => ih.trans hb) todo _ walk rfl (ht ▸ wf) (ht ▸ cells)
    exact ⟨base.trans sameBase, walk_pending_literals (self := { marked with dep_todo := v }) walk rfl (ht ▸ wf) (ht ▸ cells) (he ▸ tables)
      ⟨cache, fun u nd m c skip => oldCells (((markEq u).1 m).resolve_left (by simpa [one] using skip)) c⟩ atRoot⟩

end Layered.Check
