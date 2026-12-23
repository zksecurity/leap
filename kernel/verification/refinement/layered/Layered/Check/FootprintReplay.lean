import Layered.Check.FootprintClosure

/-! # Closed operational replay for native literal reductions -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Layered.Nbe
open Leap.EndStatement hiding World

namespace Layered.Check

/-- A string can trigger projection at any node with this payload. -/
def StringActive (W : World) (s : String) : Prop :=
  ∃ e n ol, W.node e = some (.Str s) ∧ W.known.string = some n ∧
    W.StringTypeSchema e ∧ W.known.string_of_list = some ol ∧ W.authorized ol

/-- A temporary syntax arena. Declaration lookups and all spelling slots stay fixed. -/
structure ReplayArena where
  nodes : Nat → Option expr_ast.Node
  levels : Nat → Option level_ast.Univ
  level : U32 → Option Lvl

def ReplayArena.world (a : ReplayArena) (W : World) : World :=
  { W with
    node := fun e => a.nodes e.val
    srcLevel := fun l => a.levels l.val
    level := a.level
    authorized := fun _ => False }

/-- A resolved role, with the indicated universe arguments. -/
def ReplayHead (a : ReplayArena) (g : GenContextC) (e : U32) (sp : Lean.Name)
    (ls : List U32) : Prop :=
  ∃ n us, g.resolve sp = some n ∧ a.nodes e.val = some (.Const n us) ∧ UniverseArgs.toList us = ls

/-- The explicit character list used in the named reading of a string. -/
inductive ReplayChars (a : ReplayArena) (g : GenContextC) : U32 → List Char → Prop where
  | nil {e h ch : U32} {l : U32} : a.nodes e.val = some (.App h ch) →
      a.levels l.val = some .Zero → ReplayHead a g h `List.nil (List.cons l List.nil) →
      ReplayHead a g ch `Char List.nil → ReplayChars a g e List.nil
  | cons {e f x y h ch ofNat k : U32} {num} {tail l : U32} {c : Char} {cs} :
      a.nodes e.val = some (.App f tail) → a.nodes f.val = some (.App x y) →
      a.nodes x.val = some (.App h ch) → a.levels l.val = some .Zero →
      ReplayHead a g h `List.cons (List.cons l List.nil) → ReplayHead a g ch `Char List.nil →
      a.nodes y.val = some (.App ofNat k) → ReplayHead a g ofNat `Char.ofNat List.nil →
      a.nodes k.val = some (.Nat num) → num.val = c.toNat →
      ReplayChars a g tail cs → ReplayChars a g e (c :: cs)

/-- The left input expands String.ofList. The native projection cannot justify itself. -/
def ProjectionInputs (a : ReplayArena) (g : GenContextC) (s : String) (lhs rhs : U32) : Prop :=
  ∃ (n app h xs : U32), ∃ bs, g.resolve `String = some n ∧
    a.nodes lhs.val = some (.Proj n 0#u32 app) ∧ a.nodes app.val = some (.App h xs) ∧
    ReplayHead a g h `String.ofList List.nil ∧ ReplayChars a g xs s.toList ∧
    a.nodes rhs.val = some (.ByteArray bs) ∧
    bs.val.map (fun b => UInt8.ofNat b.val) = s.toUTF8.data.toList

/-- All five derivations and the masking check refer to this same arena. -/
structure ProjectionReplay (W : World) (g : GenContextC) (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) (s : String) where
  arena : ReplayArena
  nodeExt : ∀ i nd, nodes i = some nd → arena.nodes i = some nd
  srcExt : ∀ i u, levels i = some u → arena.levels i = some u
  levelExt : ∀ l u, W.level l = some u → arena.level l = some u
  evalLevel : ∀ l u, arena.level l = some u → RawUnivEval arena.levels l u
  lhs : U32
  rhs : U32
  syntaxOK : ProjectionInputs arena g s lhs rhs
  Δ : Ctx
  closed : NoLocals Δ
  safe : Δ.unsafe_ = false
  params : Δ.params = List.nil
  τl : CVal
  τr : CVal
  vl : CVal
  vr : CVal
  leftType : Derives (arena.world W) Δ (.infer .full CEnv.empty lhs τl)
  rightType : Derives (arena.world W) Δ (.infer .full CEnv.empty rhs τr)
  leftEval : Derives (arena.world W) Δ (.eval CEnv.empty lhs vl)
  rightEval : Derives (arena.world W) Δ (.eval CEnv.empty rhs vr)
  convert : Derives (arena.world W) Δ (.conv vl vr)

/-- Receipts are needed only on the first transition enabling a given payload. -/
def ProjectionReplays (U W : World) (g : GenContextC) (nodes : Nat → Option expr_ast.Node)
    (levels : Nat → Option level_ast.Univ) :=
  ∀ s, StringActive W s → ¬ StringActive U s → ProjectionReplay W g nodes levels s

private theorem slot_kept {W : World} {drop : U32 → Bool} {slot : Option U32}
    {m : U32} {d : DeclInfo} (slotEq : slot = some m)
    (decl : (maskWorld W drop).decl m = some d) : ∀ n, slot = some n → drop n = false := by
  intro n hn
  obtain rfl := Option.some.inj (hn.symm.trans slotEq)
  cases eq : drop n with
  | false => rfl
  | true => simp [maskWorld, eq] at decl

private theorem byte_schema_kept {W : World} {drop : U32 → Bool}
    (h : (maskWorld W drop).ByteArrayTypeSchema) :
    NatSlotsClean W drop ∧ ByteArrayKnownClean W drop := by
  obtain ⟨nat, zero, succ, list, nil, cons, u8, ofNat, arr, mk, bytes, baMk,
    dNat, dZero, dSucc, dList, dNil, dCons, dU8, dOfNat, dArr, dMk, dBytes, dBaMk,
    a, a1, _, b, b1, _, c, c1, _, d, d1, _, e, e1, _, f, f1, _, g, g1, _,
    i, i1, _, j, j1, _, k, k1, _, l, l1, _, _⟩ := h
  exact ⟨⟨slot_kept a a1, slot_kept b b1, slot_kept c c1⟩,
    slot_kept l l1, slot_kept j j1, slot_kept k k1, slot_kept g g1,
    slot_kept i i1, slot_kept d d1, slot_kept e e1, slot_kept f f1⟩

theorem StringActive.kept {W : World} {drop : U32 → Bool} {s : String}
    (h : StringActive (maskWorld W drop) s) :
    NatSlotsClean W drop ∧ StringKnownClean W drop := by
  obtain ⟨_, _, _, _, _, hschema, _⟩ := h
  obtain ⟨_, hba, nStr, nCtor, nOfList, nChar, nOfNat, nList, nNat, nBytes,
    dStr, dCtor, dOfList, dChar, dOfNat, st, st1, _, _, o, o1, _, c, c1, _,
    cn, cn1, _, _⟩ := hschema
  have hb := byte_schema_kept hba
  exact ⟨hb.1, slot_kept st st1, slot_kept o o1, slot_kept c c1, slot_kept cn cn1, hb.2⟩

private theorem cleanApp {W : World} {drop : U32 → Bool} {e f x}
    (edge : W.node e = some (.App f x))
    (hf : CleanTerm W drop (fun _ => False) f) (hx : CleanTerm W drop (fun _ => False) x) :
    CleanTerm W drop (fun _ => False) e := by
  refine ⟨fun _ h => ?_, fun _ h => ?_, fun {_} h => ?_⟩
  · cases h with
    | appL he h => rw [edge] at he; cases he; exact hf.1 _ h
    | appR he h => rw [edge] at he; cases he; exact hx.1 _ h
    | _ => simp [edge] at *
  · cases h with
    | appL he h => rw [edge] at he; cases he; exact hf.2.1 _ h
    | appR he h => rw [edge] at he; cases he; exact hx.2.1 _ h
    | _ => simp [edge] at *
  · cases h with
    | appL he h => rw [edge] at he; cases he; exact hf.2.2 h
    | appR he h => rw [edge] at he; cases he; exact hx.2.2 h
    | _ => simp [edge] at *

private theorem ReplayHead.clean {a : ReplayArena} {g : GenContextC} {e sp ls}
    {W : World} {drop : U32 → Bool} (hd : ReplayHead a g e sp ls)
    (keep : ∀ n, g.resolve sp = some n → drop n = false) :
    CleanTerm (a.world W) drop (fun _ => False) e := by
  obtain ⟨n, us, hn, he, _⟩ := hd
  change (a.world W).node e = some (.Const n us) at he
  refine ⟨fun m h => ?_, fun _ h => ?_, fun {_} h => ?_⟩
  · cases h with
    | const h => rw [he] at h; cases h; exact keep _ hn
    | _ => simp [he] at *
  all_goals cases h <;> simp [he] at *

private theorem ReplayChars.clean {a : ReplayArena} {g : GenContextC} {e cs}
    {W : World} {drop : U32 → Bool} (hc : ReplayChars a g e cs)
    (known : GenKnownMatch W g) (kept : StringKnownClean W drop) :
    CleanTerm (a.world W) drop (fun _ => False) e := by
  obtain ⟨_, _, ch, ofNat, _, _, _, _, _, _, nil, cons⟩ := kept
  rw [known.char_] at ch
  rw [known.char_of_nat] at ofNat
  rw [known.list_nil] at nil
  rw [known.list_cons] at cons
  induction hc with
  | nil he _ h c => exact cleanApp he (h.clean nil) (c.clean ch)
  | cons he hf hx _ h c hy o hk _ _ ih =>
    refine cleanApp he (cleanApp hf (cleanApp hx (h.clean cons) (c.clean ch))
      (cleanApp hy (o.clean ofNat) ?_)) ih
    refine ⟨fun _ t => ?_, fun _ t => ?_, fun {_} t => ?_⟩
    all_goals clear * - hk t
    all_goals cases t <;> simp [ReplayArena.world, hk] at *

theorem ProjectionInputs.clean {a : ReplayArena} {g : GenContextC} {s lhs rhs}
    {W : World} {drop : U32 → Bool} (h : ProjectionInputs a g s lhs rhs)
    (known : GenKnownMatch W g) (kept : StringKnownClean W drop) :
    CleanTerm (a.world W) drop (fun _ => False) lhs ∧
    CleanTerm (a.world W) drop (fun _ => False) rhs := by
  obtain ⟨n, app, f, xs, bs, hn, hl, ha, hf, hc, hr, _⟩ := h
  have hold := kept.1 n (known.string.trans hn)
  have ofList := kept.2.1
  rw [known.string_of_list] at ofList
  have capp : CleanTerm (a.world W) drop (fun _ => False) app :=
    cleanApp ha (hf.clean ofList) (hc.clean known kept)
  change (a.world W).node lhs = some (.Proj n 0#u32 app) at hl
  change (a.world W).node rhs = some (.ByteArray bs) at hr
  constructor
  · refine ⟨fun m t => ?_, fun k t => ?_, fun {_} t => ?_⟩
    · cases t with
      | projOwner he => rw [hl] at he; cases he; exact hold
      | projRecv he t => rw [hl] at he; cases he; exact capp.1 m t
      | _ => simp [hl] at *
    · cases t with
      | projRecv he t => rw [hl] at he; cases he; exact capp.2.1 k t
      | _ => simp [hl] at *
    · cases t with
      | projRecv he t => rw [hl] at he; cases he; exact capp.2.2 t
      | _ => simp [hl] at *
  · refine ⟨fun _ t => ?_, fun _ t => ?_, fun {_} t => ?_⟩
    · cases t <;> simp [hr] at *
    · cases t <;> simp [hr] at *
    · cases t with
      | byteArray => exact kept.2.2.2.2
      | _ => simp [hr] at *

/-- Syntactic dependencies in the extended arena, including edges made readable by the extension. -/
def ReplayArena.Closed (a : ReplayArena) (W : World) (drop : U32 → Bool) : Prop :=
  let R := a.world W
  (∀ n d m, R.decl n = some d → drop n = false → CRowEdge R n m → drop m = false) ∧
  (∀ n d, R.decl n = some d → drop n = false → CleanTerm R drop (fun _ => False) d.ty) ∧
  (∀ n d v hints, R.decl n = some d → drop n = false → d.Safe →
    d.kind = .Definition v hints → CleanTerm R drop (fun _ => False) v) ∧
  (∀ n d np ni nm nmin rules k ind r, R.decl n = some d → drop n = false →
    d.kind = .Recursor np ni nm nmin rules k ind → r ∈ rules.val →
    CleanTerm R drop (fun _ => False) r.rhs)

/-- The mask is checked against the very arena used by the five derivations. -/
def ProjectionReplays.Closed {U W : World} {g : GenContextC} {nodes levels}
    (replays : ProjectionReplays U W g nodes levels) (drop : U32 → Bool) : Prop :=
  ∀ s post fresh, StringActive (maskWorld W drop) s →
    (replays s post fresh).arena.Closed W drop

/-- Restrict both evaluations before converting their results. All native calls are disabled
in the receipt arena, so the comparison condition is vacuous. -/
noncomputable def ProjectionReplay.restrict {W : World} {g : GenContextC} {nodes levels s}
    (p : ProjectionReplay W g nodes levels s) (drop : U32 → Bool)
    (closed : p.arena.Closed W drop)
    (active : StringActive (maskWorld W drop) s)
    (known : GenKnownMatch W g) :
    ProjectionReplay (maskWorld W drop) g nodes levels s := by
  let V := p.arena.world (maskWorld W drop)
  have sub : WorldSubClosed V (p.arena.world W) drop :=
    preErasureClosed_worldSubClosed closed.1 closed.2.1 closed.2.2.1 closed.2.2.2
  let F : Nat → Prop := fun _ => False
  have hn : NatSlotsClean V drop := active.kept.1
  have hb : ComparisonSlotsClean (p.arena.world W) drop := fun _ _ _ h => False.elim h
  have hl := localsSubClosed_noLocals (W' := V) (S_drop := drop) (F_ok := F) p.closed
  have ⟨cl, cr⟩ := p.syntaxOK.clean known active.kept.2
  have left := derives_strengthen_with_comparisons sub hn hb p.leftEval hl ⟨trivial, cl⟩
  have right := derives_strengthen_with_comparisons sub hn hb p.rightEval hl ⟨trivial, cr⟩
  exact {
    arena := p.arena
    nodeExt := p.nodeExt
    srcExt := p.srcExt
    levelExt := p.levelExt
    evalLevel := p.evalLevel
    lhs := p.lhs
    rhs := p.rhs
    syntaxOK := p.syntaxOK
    Δ := p.Δ
    closed := p.closed
    safe := p.safe
    params := p.params
    τl := maskVal V drop F p.τl
    τr := maskVal V drop F p.τr
    vl := maskVal V drop F p.vl
    vr := maskVal V drop F p.vr
    leftType := (derives_strengthen_with_comparisons sub hn hb p.leftType hl ⟨trivial, cl⟩).2
    rightType := (derives_strengthen_with_comparisons sub hn hb p.rightType hl ⟨trivial, cr⟩).2
    leftEval := left.2
    rightEval := right.2
    convert := (derives_strengthen_with_comparisons sub hn hb p.convert hl ⟨left.1, right.1⟩).2 }

end Layered.Check
