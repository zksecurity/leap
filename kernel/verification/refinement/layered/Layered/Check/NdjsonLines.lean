import Layered.Check.NdjsonExportStep

/-!
# The Lines of a Read

`ReadStep` is one line of a read with the premises of its typed analogue; `ReadTrace` the lines of a stream.
A trace keeps the read invariant and moves the logical world by a declaration stream.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (Occurrence RoleCoord IndBlockDecor BindingTable arenaCell arenaLen
  fixedSpellings litC litN denoteCoord ExprDenotes)
open Metalean.Checker.Value (GenericProjOK HeadSpec quotHeadSpec KQuotKind)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Layered.Check Layered.Builtins

namespace Layered.Check

/-- One line of a read, with the premises of its typed analogue (`parse.rs:584-604`): the closure accepted
line `k + 1` from `s` to `s'`, by one of the shapes below, and the target moves from `T` to `T'`. -/
inductive ReadStep {T0 : Type} (inst : alloc.io.read.Read T0) (k : Nat) (s : ReadState) (T : M1Target)
    (line : Slice U8) (s' : ReadState) : M1Target → Prop
  /-- A line of a common layout committed directly (`fast_line`). -/
  | fast {n : U64} {len len' : Usize} {b0 b1 b2 : ReadState → ReadState}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (some len', s'.2.1))
      (hA : AuthPremises s.2.1 s'.2.1) : ReadStep inst k s T line s' T
  /-- The metadata line, which leaves the input alone. -/
  | metadata {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {line' : Slice U8} {doc' : json.Document}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hgl : parse.Input.general_line s.2.1 s.2.2 true line' = Result.ok (.Ok (), s'.2.1, doc')) :
      ReadStep inst k s T line s' T
  /-- A theorem or safe definition of the common layout, installed by `declaration`. -/
  | fastDecl {n : U64} {len len' : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 : parse.Input} {d : env.Decl}
      {value : U32} {thm : Bool} {g₁ : GenContextC}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hfd : parse.Input.fast_declaration i2 line = Result.ok (some (d, value, thm, len')))
      (hdecl : parse.Input.declaration i2 d (some value) thm = Result.ok (.Ok (), s'.2.1))
      (hjobs : i2.jobs.val.length < 2 ^ 32 - 1) (hP : RowPremises i2 s'.2.1 T g₁) :
      ReadStep inst k s T line s' { T with g := g₁ }
  /-- A name, universe or expression record. -/
  | term {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 : parse.Input} {r : ingest.Record}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hr : (∃ id pf part, r = .Name id pf part) ∨ (∃ id lv, r = .Level id lv) ∨ (∃ id ex, r = .Expr id ex))
      (hc : parse.Input.commit i2 r = Result.ok (.Ok (), s'.2.1)) (hA' : AuthPremises i2 s'.2.1) :
      ReadStep inst k s T line s' T
  /-- A constant record that installs its declaration. -/
  | const {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 mid : parse.Input} {v w : json.Value}
      {e : env.Environment} {d : env.Decl} {value : Option U32} {thm : Bool} {g₁ : GenContextC}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e)
      (hrec : parse.Input.record { i2 with env := e } v = Result.ok (.Ok (), mid))
      (hcd : ConstDecl { i2 with env := e } w d value)
      (hdecl : parse.Input.declaration { i2 with env := e } d value thm = Result.ok (.Ok (), mid))
      (hjobs : i2.jobs.val.length < 2 ^ 32 - 1) (hP : RowPremises { i2 with env := e } mid T g₁) :
      ReadStep inst k s T line s' { T with g := g₁ }

  /-- The quotient type `Quot`, with the premises of the typed `declareQuotType`. -/
  | quotType {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 inp inp' m1 : parse.Input}
      {v w : json.Value} {e : env.Environment} {kindStr : Str} {qs : String} {decl : env.Decl}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e) (hinp : inp = { i2 with env := e })
      (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp')) (hroot : i2.root = false)
      (hq : quotient.add inp w = Result.ok (.Ok (), m1))
      (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hinto : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok qs)
      (hbd : parse.Input.base_decl inp w (.Quot qs) = Result.ok (.Ok decl))
      (hqd : quotient.declare inp decl kindStr = Result.ok (.Ok (), m1)) (hsEq : qs = "type")
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (ηeq : Head T.ζ (.inductive Eq.sig))
      (hEqBlock : (T.E.get ηeq).block = Eq.block)
      (hndNew : decl.params.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T.ζ decl.params.val.length 0)
      (htyD : ExprDenotes T.E .all T.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        decl.params.val hndNew .nil (fun _ => none) decl.ty ty₀)
      (htyP : ExprProjTeleOK T.E T.B (arenaCell inp.t.scope.nodes) decl.ty ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node decl.ty) n → W.decl n = some d → d.Safe →
          ∃ occ, T.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
              else T.B.support sp = none
            | none => T.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T.B.resolve cname = some occ → T.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable (T.E.snoc (.quot ηeq)) T.pre.step)
      (hext : BindingTableExtends T.B B₁ (.step .refl))
      (hdecInj : ∀ {ι : IndSig} (η : Head T.ζ (.inductive ι))
        (dec₁ : IndBlockDecor (T.E.snoc (.quot ηeq)) (η.map (.step .refl))),
        B₁.indDecor (η.map (.step .refl)) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T.E η, T.B.indDecor η = some dec₀ ∧ dec₁ = dec₀.map (.step .refl))
      (hcoNew : B₁.coord occNew = some (.quotTy .here))
      (hBResNew : B₁.resolve decl.name = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T.B.resolve n = some occ) ∨
        (n = decl.name ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr (T.ζ.snoc .quot) 0 0,
          litC (T.E.snoc (.quot ηeq)) B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T.ζ 0 0, litC T.E T.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map (.step .refl)))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T.B.resolve cname = some occ ∧ T.B.coord occ = some rc₀ ∧ rc = rc₀.map (.step .refl))
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = decl.params.val.length),
        ∃ H : HeadSpec (T.ζ.snoc .quot) ℓ,
          quotHeadSpec (T.E.snoc (.quot ηeq)) .here .type ls = some H ∧
          ((T.E.snoc (.quot ηeq))[.nil] ⊢ H.type ≡
            (ty₀.map (.step .refl)){fun i : Param decl.params.val.length => ls[i.val]'(by have := i.isLt; omega)} typ))
      (hPropProj : ∀ hE₁ : EnvWF (T.E.snoc (.quot ηeq)),
        PropProjMotiveOK (LogicalWorld.mk _ (T.E.snoc (.quot ηeq)) hE₁ T.pre.step B₁
          (arenaCell inp'.t.scope.nodes) (arenaCell inp'.t.u.levels) ps₁ hnodup₁ u₁ p₁)) :
      ReadStep inst k s T line s' ⟨g₁, K₁, _, T.E.snoc (.quot ηeq), T.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩
  /-- A member of the quotient package, with the premises of the typed `declareQuotMember`. -/
  | quotMember {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 inp inp' m1 : parse.Input}
      {v w : json.Value} {e : env.Environment} {kindStr : Str} {qs : String} {dName : U32}
      {dParams : alloc.vec.Vec U32} {dTy : U32} {dKind : env.Kind} {dUns dPart : Bool}
      {dId : Option (alloc.sync.Arc env.Identity)}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e) (hinp : inp = { i2 with env := e })
      (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp')) (hroot : i2.root = false)
      (hq : quotient.add inp w = Result.ok (.Ok (), m1))
      (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
      (hinto : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str kindStr = Result.ok qs)
      (hbd : parse.Input.base_decl inp w (.Quot qs) = Result.ok (.Ok ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩))
      (hqd : quotient.declare inp ⟨dName, dParams, dTy, dKind, dUns, dPart, dId⟩ kindStr = Result.ok (.Ok (), m1))
      (hks : kindStr = toStr qs)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (η : Head T.ζ .quot) (rcNew : RoleCoord (ζ := T.ζ))
      (hqRole : ∀ s, (kindStr = toStr s →
        (s = "type" → rcNew = .quotTy η) ∧ (s = "ctor" → rcNew = .quotMk η) ∧
        (s = "lift" → rcNew = .quotLift η) ∧ (s = "ind" → rcNew = .quotInd η)))
      (hrcKind : ∃ qk : KQuotKind,
        (rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
        (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind))
      (hndNew : dParams.val.Nodup)
      (occNew : Occurrence)
      (ty₀ : Expr T.ζ dParams.val.length 0)
      (htyD : ExprDenotes T.E .all T.B (arenaCell inp.t.scope.nodes) (arenaCell inp.t.u.levels)
        dParams.val hndNew .nil (fun _ => none) dTy ty₀)
      (htyP : ExprProjTeleOK T.E T.B (arenaCell inp.t.scope.nodes) dTy ty₀)
      (gCk : GenContextC)
      (hCkBridge : ∀ (ck6 : check.Checker) (e3 : env.Environment),
        ck6.en.env = e3 → ck6.en.context = synthetic.Context.LIVE →
        KnownOK e3 synthetic.Context.LIVE ck6.en.known →
        nbe.Known.new e3 synthetic.Context.LIVE = Result.ok ck6.en.known →
        StoreOK ck6.en.t.u.levels ck6.en.t.scope →
        LevelArenaWF ck6.en.t.u.levels →
        NodeOverlayOK ck6.en → MetaOverlayOK ck6.en →
        ck6.en.locals.val ≠ [] →
        (∃ quot mk eq eA eB,
          env.Environment.name inp.env (toStr "Quot") = Result.ok (quot, eA) ∧
          env.Environment.name eA (toStr "Quot.mk") = Result.ok (mk, eB) ∧
          env.Environment.name eB (toStr "Eq") = Result.ok (eq, e3)) →
        (∀ n, (engineWorld ck6.en).decl n = (staticWorld inp.t inp.env inp.context inp.context.known).decl n) →
        DeclsKept inp.env e3 → NamesGrow inp.env e3 → NamesKeep inp.env e3 →
        ArenaExtends inp.t.scope.nodes ck6.en.t.scope.nodes →
        ArenaExtends inp.t.u.levels ck6.en.t.u.levels →
        let W := engineWorld ck6.en
        GenKnownMatch W gCk ∧
        (∀ n, W.authorized n →
          (∀ z, W.known.nat_zero = some z → W.ReservedSafe W.known.nat_zero z) ∧
          (∀ s, W.known.nat_succ = some s → W.ReservedSafe W.known.nat_succ s)) ∧
        (∀ n d, CFootprint W gCk (CTermNames W.node dTy) n → W.decl n = some d → d.Safe →
          ∃ occ, T.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gCk.resolve sp with
          | none => T.B.support sp = none
          | some n =>
            match W.decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
              else T.B.support sp = none
            | none => T.B.support sp = none) ∧
        ((∀ n d, gCk.resolve `Nat = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.zero = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Nat.succ = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gCk.resolve `Bool = some n → W.decl n = some d → d.Safe →
            T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
          NativeResult W op x y r → T.B.resolve cname = some occ → T.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (g₁ : GenContextC) (K₁ : U32 → Prop)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ : BindingTable T.E T.pre)
      (hext : BindingTableExtends T.B B₁ .refl)
      (hdecInj : ∀ {ι : IndSig} (ηi : Head T.ζ (.inductive ι))
        (dec₁ : IndBlockDecor T.E (ηi.map .refl)),
        B₁.indDecor (ηi.map .refl) = some dec₁ →
        ∃ dec₀ : IndBlockDecor T.E ηi, T.B.indDecor ηi = some dec₀ ∧ dec₁ = dec₀.map .refl)
      (hcoNew : B₁.coord occNew = some rcNew)
      (hBResNew : B₁.resolve dName = some occNew)
      (hDeclNew : ∀ n d occ, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d →
        B₁.resolve n = some occ →
        ((staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d ∧ T.B.resolve n = some occ) ∨
        (n = dName ∧ occ = occNew))
      (hResolveSafe : ∀ n occ, B₁.resolve n = some occ →
        ∃ d, (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d ∧ d.Safe)
      (hResolvesFoot : ∀ n d,
        CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
        ∃ occ, B₁.resolve n = some occ)
      (hSpellings : ∀ sp ∈ fixedSpellings,
        match g₁.resolve sp with
        | none => B₁.support sp = none
        | some n =>
          match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
          | some d =>
            if d.unsafe_ = false ∧ d.partial_ = false then
              ∃ occ, B₁.resolve n = some occ ∧ B₁.support sp = some occ
            else B₁.support sp = none
          | none => B₁.support sp = none)
      (hKnown : GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁)
      (hReservedStep :
        (∀ n d, g₁.resolve `Nat = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.zero = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Nat.succ = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ n d, g₁.resolve `Bool = some n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
        (∀ ofL : Expr T.ζ 0 0,
          litC T.E B₁ `String.ofList List.nil = some ofL →
          ∃ ofL₀ : Expr T.ζ 0 0, litC T.E T.B `String.ofList List.nil = some ofL₀ ∧
            ofL = ofL₀.map .refl))
      (hNatStep : ∀ cname op x y r occ rc,
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
        (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
        NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
        B₁.resolve cname = some occ → B₁.coord occ = some rc →
        ∃ rc₀, (staticWorld inp.t inp.env inp.context inp.context.known).ClassIs cname .Definition ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r ∧
          T.B.resolve cname = some occ ∧ T.B.coord occ = some rc₀ ∧ rc = rc₀.map .refl)
      (hHeadTy : ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = dParams.val.length) (qk : KQuotKind),
        ((rcNew = .quotTy η ∧ qk = .type) ∨ (rcNew = .quotMk η ∧ qk = .mk) ∨
         (rcNew = .quotLift η ∧ qk = .lift) ∨ (rcNew = .quotInd η ∧ qk = .ind)) →
        ∃ H : HeadSpec T.ζ ℓ,
          quotHeadSpec T.E η qk ls = some H ∧
          (T.E[.nil] ⊢ H.type ≡
            ty₀{fun i : Param dParams.val.length => ls[i.val]'(by have := i.isLt; omega)} typ)) :
      ReadStep inst k s T line s' ⟨g₁, K₁, T.ζ, T.E, T.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩

  /-- A definition record collected into the open mutual block. -/
  | cliqueCollect {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 mid : parse.Input}
      {v : json.Value} {e : env.Environment} {d : env.Decl} {all : alloc.vec.Vec U32} {safety : declaration.Safety}
      {wa : json.Value} {x : U32} {hints : env.Hints} {cl : parse.Clique}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e)
      (hrec : parse.Input.record { i2 with env := e } v = Result.ok (.Ok (), mid))
      (hbd : BaseDeclOf { i2 with env := e } d) (hk : d.kind = .Definition x hints)
      (hx : parse.Input.expr { i2 with env := e } wa = Result.ok (.Ok x))
      (hcm : parse.Input.clique_member { i2 with env := e } d all safety = Result.ok (.Ok (), mid))
      (hmid : mid = { i2 with env := e, clique := some cl }) :
      ReadStep inst k s T line s' T

  /-- A definition record that completes the open mutual block, which installs the block as uninterpreted rows, with
  the premises of the typed `declareConst`. -/
  | cliqueComplete {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 mid : parse.Input}
      {v : json.Value} {e : env.Environment} {d : env.Decl} {all : alloc.vec.Vec U32} {safety : declaration.Safety}
      {wa : json.Value} {x : U32} {hints : env.Hints} {g₁ : GenContextC}
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e)
      (hrec : parse.Input.record { i2 with env := e } v = Result.ok (.Ok (), mid))
      (hbd : BaseDeclOf { i2 with env := e } d) (hk : d.kind = .Definition x hints)
      (hx : parse.Input.expr { i2 with env := e } wa = Result.ok (.Ok x))
      (hcm : parse.Input.clique_member { i2 with env := e } d all safety = Result.ok (.Ok (), mid))
      (hmid : mid.clique = none) (hjobs : i2.jobs.val.length < 2 ^ 32 - 1)
      (hP : RowPremises { i2 with env := e } mid T g₁) :
      ReadStep inst k s T line s' { T with g := g₁ }

  /-- A safe inductive record, with the premises of the typed `declareInductive` and the binding obligations
  `ExportIndAdmit`; the binding table after the record, `B₂`, is `B₁` without the recursors the record omits. -/
  | exportInd {n : U64} {len : Usize} {b0 b1 b2 : ReadState → ReadState} {i2 inp inp' m1 : parse.Input}
      {v w : json.Value} {e : env.Environment} {knLive0 knLive1 : nbe.Known}
      (hNP : NestedPassFrame) (hRA : RecursorNamesAuthFrame) (hccr : ComputationRulesFrame)
      (hNR : AuthorizedNatReserved)
      (hn : n.val = k + 1)
      (hcall : parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2))
      (hfl : parse.Input.fast_line s.2.1 line = Result.ok (none, i2)) (hA : AuthPremises s.2.1 i2)
      (hc : parse.Input.commit i2 (.Other v) = Result.ok (.Ok (), s'.2.1))
      (hlog : env.Environment.log_writes i2.env = Result.ok e) (hinp : inp = { i2 with env := e })
      (hrec : parse.Input.record inp v = Result.ok (.Ok (), inp'))
      (hadd : inductive.add inp w = Result.ok (.Ok (), m1))
      (hfp : parse.Input.finish_package m1 (.Ok ()) = Result.ok (.Ok (), inp'))
    (hKI : nbe.Known.new inp.env synthetic.Context.LIVE = Result.ok knLive0)
    (hKOut : nbe.Known.new m1.env synthetic.Context.LIVE = Result.ok knLive1)
      (hStoreAuth : ∀ s ∈ inp.stores.val, s.generation ≠ none →
        ∀ ctx, ctx.live = false → s.generation = some ctx.generation →
        ∀ m, NativeMatch inp.t inp.env ctx m →
          NativeMatch inp'.t inp'.env ctx m)
      (gLive0 gLive1 g₁ : GenContextC) (KLive0 KLive1 K₁ : U32 → Prop)
      {ι : IndSig} (I : Inductive T.ζ ι)
      (ps₁ : List U32) (hnodup₁ : ps₁.Nodup) (u₁ p₁ : Bool)
      (B₁ B₂ : BindingTable (T.E.snoc (.inductive I)) T.pre.step)
      (hext : BindingTableExtends T.B B₁ (.step .refl))
      (hLiveBridge0 :
        (∀ n d, CFootprint (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 KLive0 n →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
          ∃ occ, T.B.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match gLive0.resolve sp with
          | none => T.B.support sp = none
          | some n =>
            match (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, T.B.resolve n = some occ ∧ T.B.support sp = some occ
              else T.B.support sp = none
            | none => T.B.support sp = none) ∧
        GenKnownMatch (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) gLive0 ∧
        ((∀ n d, gLive0.resolve `Nat = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T.g.resolve `Nat = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.zero = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T.g.resolve `Nat.zero = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Nat.succ = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T.g.resolve `Nat.succ = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d) ∧
         (∀ n d, gLive0.resolve `Bool = some n →
            (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).decl n = some d → d.Safe →
            T.g.resolve `Bool = some n ∧ (staticWorld inp.t inp.env inp.context inp.context.known).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).ClassIs cname .Definition →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).natOp cname = some op →
          (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0).authorized cname →
          NativeResult (staticWorld inp.t inp.env synthetic.Context.LIVE knLive0) op x y r →
          T.B.resolve cname = some occ → T.B.coord occ = some rc →
          (staticWorld inp.t inp.env inp.context inp.context.known).natOp cname = some op ∧
          (staticWorld inp.t inp.env inp.context inp.context.known).authorized cname ∧
          NativeResult (staticWorld inp.t inp.env inp.context inp.context.known) op x y r))
      (hLiveBridge1 :
        (∀ n d, CFootprint (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ K₁ n →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
          ∃ occ, B₂.resolve n = some occ) ∧
        (∀ sp ∈ fixedSpellings,
          match g₁.resolve sp with
          | none => B₂.support sp = none
          | some n =>
            match (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n with
            | some d =>
              if d.unsafe_ = false ∧ d.partial_ = false then
                ∃ occ, B₂.resolve n = some occ ∧ B₂.support sp = some occ
              else B₂.support sp = none
            | none => B₂.support sp = none) ∧
        GenKnownMatch (staticWorld inp'.t inp'.env inp'.context inp'.context.known) g₁ ∧
        ((∀ n d, g₁.resolve `Nat = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.zero = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.zero = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Nat.succ = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Nat.succ = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d) ∧
         (∀ n d, g₁.resolve `Bool = some n →
            (staticWorld inp'.t inp'.env inp'.context inp'.context.known).decl n = some d → d.Safe →
            gLive1.resolve `Bool = some n ∧ (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).decl n = some d)) ∧
        (∀ cname op x y r occ rc,
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).ClassIs cname .Definition →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).natOp cname = some op →
          (staticWorld inp'.t inp'.env inp'.context inp'.context.known).authorized cname →
          NativeResult (staticWorld inp'.t inp'.env inp'.context inp'.context.known) op x y r →
          B₂.resolve cname = some occ → B₂.coord occ = some rc →
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).natOp cname = some op ∧
          (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1).authorized cname ∧
          NativeResult (staticWorld inp'.t inp'.env synthetic.Context.LIVE knLive1) op x y r))
    (hMono : ∀ n d, env.Environment.get inp.env n = Result.ok (.Ok d) →
      env.Environment.get inp'.env n = Result.ok (.Ok d))
    (hCovNew : ∀ n d, env.Environment.get inp'.env n = Result.ok (.Ok d) →
      (∀ d', env.Environment.get inp.env n ≠ Result.ok (.Ok d')) → d.unsafe_ = false → d.«partial» = false →
      ∃ occ, B₂.resolve n = some occ)
    (hAdmit : ∀ (hE : EnvWF T.E) rows, EnvOK inp.t inp.env inp.context rows →
      ExportIndAdmit inp m1 rows knLive0 knLive1 gLive0 (T.toLogicalWorld inp hE) I gLive1 KLive1 B₁ B₂) :
      ReadStep inst k s T line s' ⟨g₁, K₁, _, T.E.snoc (.inductive I), T.pre.step, B₂, ps₁, hnodup₁, u₁, p₁⟩

/-- A read of the lines `ls`, numbered from `k + 1` on, with the premises of each line. -/
inductive ReadTrace {T0 : Type} (inst : alloc.io.read.Read T0) :
    Nat → ReadState → M1Target → List (Slice U8) → ReadState → M1Target → Prop
  | nil {k : Nat} {s : ReadState} {T : M1Target} : ReadTrace inst k s T List.nil s T
  | cons {k : Nat} {s s₁ s' : ReadState} {T T₁ T' : M1Target} {line : Slice U8} {ls : List (Slice U8)} :
      ReadStep inst k s T line s₁ T₁ → ReadTrace inst (k + 1) s₁ T₁ ls s' T' → ReadTrace inst k s T (line :: ls) s' T'

theorem ReadStep.call {T0 : Type} {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target}
    {line : Slice U8} (h : ReadStep inst k s T line s' T') :
    ∃ (n : U64) (len : Usize) (b0 b1 b2 : ReadState → ReadState), n.val = k + 1 ∧
      parse.Input.read_inner.closure.Insts.CoreOpsFunctionFnMutPairU64Shared3SliceU8ResultUsizeErrorDiagnostic.call_mut
        inst s (n, line) = Result.ok (.Ok len, s', b0, b1, b2) := by
  cases h <;> exact ⟨_, _, _, _, _, ‹_›, ‹_›⟩

/-- The closure is a function: a trace of the stream's lines ends where the run of `ingest::lines` does. -/
theorem ReadTrace.run_eq {T0 : Type} {inst : alloc.io.read.Read T0} {k : Nat} {s s' s'' : ReadState}
    {T T' : M1Target} {ls : List (Slice U8)} (h : ReadTrace inst k s T ls s' T') (hr : LinesFrom inst k s ls s'') :
    s'' = s' := by
  induction h generalizing s'' with
  | nil => cases hr; rfl
  | cons hs _ ih =>
    cases hr with
    | cons hn' hc' hr' =>
      obtain ⟨n, len, b0, b1, b2, hn, hc⟩ := hs.call
      have hnn : n = _ := UScalar.eq_of_val_eq (hn.trans hn'.symm)
      subst hnn
      rw [hc] at hc'
      obtain ⟨-, h2⟩ := Prod.mk.inj (Result.ok_injective hc')
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      exact ih hr'

/-- A line that adds no logical entry moves the logical world by the identity step. -/
theorem readStep_inert {pre post : parse.Input} {T : M1Target} {g₁ : GenContextC} {hE : EnvWF T.E}
    (hI : ReadInv post { T with g := g₁ } hE) :
    ∃ hE' : EnvWF ({ T with g := g₁ } : M1Target).E, ReadInv post { T with g := g₁ } hE' ∧
      Nonempty (Σ' st : DeclStreamStep (T.toCheckedWorld pre hE) (({ T with g := g₁ } : M1Target).toCheckedWorld post hE'),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) :=
  ⟨hE, hI, ⟨⟨⟨.refl, Category.comp_id _, fun _ => hI.2.1⟩, .refl⟩⟩⟩

/-- One line keeps the read invariant, and the logical world moves by a declaration-stream step. -/
theorem ReadStep.sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw) {T0 : Type}
    {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target} {line : Slice U8}
    {hE : EnvWF T.E} (h : ReadStep inst k s T line s' T') (hI : ReadInv s.2.1 T hE) :
    ∃ hE' : EnvWF T'.E, ReadInv s'.2.1 T' hE' ∧
      Nonempty (Σ' st : DeclStreamStep (T.toCheckedWorld s.2.1 hE) (T'.toCheckedWorld s'.2.1 hE'),
        Env.Prefix.ForallEnv (Metalean.StepOK Entry.SetSupported) st.stepPre) := by
  cases h with
    | fast _ _ hfl hA => exact readStep_inert (g₁ := T.g) (readInv_fast_line hI hfl hA)
    | metadata _ _ hgl =>
      rcases general_line_accepted hgl with ⟨-, heq⟩ | ⟨hf, -⟩
      · exact readStep_inert (g₁ := T.g) (by rw [heq]; exact hI)
      · cases hf
    | @fastDecl n len len' b0 b1 b2 i2 d value thm g₁ _ _ hfl hA hfd hdecl hjobs hP =>
      have hI2 := readInv_fast_line hI hfl hA
      have hI20 := hI2
      obtain ⟨⟨rows, -, -, -, hnt, -, -, -, -, -, hloc, -⟩, -, hT, -, -, hclq⟩ := hI20
      obtain ⟨hty, hnm, hval, -, -, -, hk⟩ := fast_declaration_ok hT (show NoLocalViews _ from hloc).visible hfd
      obtain ⟨key, hkey⟩ := hnm
      have hNamed : d.name.val < arenaLen i2.env.names := by
        rw [hnt.2.2.1]; exact arenaCell_some_lt hnt.2.1 hkey
      exact readStep_inert (readInv_declaration hbv hI2 hjobs
        (by rcases hk with ⟨hk, -⟩ | ⟨hints, hk, -⟩
            · exact .inr (.inr hk)
            · exact .inr (.inl ⟨_, hints, hk, rfl⟩))
        hNamed hty (fun v hv => by cases hv; exact hval) hdecl hP).1
    | term _ _ hfl hA hr hc hA' =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      rcases commit_inner_frame hci with hct | ⟨v, self1, nodes, lv, e, self2, written, e1, t, hct, -⟩
      · rcases commit_term_accepted hct with ⟨_, _, _, -, -, hnr⟩ | ⟨_, _, -, -, hlr⟩ | ⟨_, _, -, -, hxr⟩ |
          ⟨_, -, hnone, -⟩
        · exact readStep_inert (g₁ := T.g) (readInv_name_record hI2 hnr hA')
        · exact readStep_inert (g₁ := T.g) (readInv_level_record hI2 hlr hA')
        · exact readStep_inert (g₁ := T.g) (readInv_expr_record hI2 hxr hA')
        · cases hnone
      · rcases commit_term_accepted hct with ⟨_, _, _, -, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, _, -, h, -⟩ | ⟨_, hro, -, -⟩
        · cases h
        · cases h
        · cases h
        · rcases hr with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hro
    | const _ _ hfl hA hc hlog hrec hcd hdecl hjobs hP =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      exact readStep_inert (readInv_const_record hbv hArc hI2 hjobs hci hlog hrec hcd hdecl hP)

    | quotType _ _ hfl hA hc hlog hinp hrec hroot hq hfp hinto hbd hqd hsEq hStoreAuth ηeq hEqBlock hndNew occNew ty₀
        htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
        hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj =>
      subst hinp
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      obtain ⟨hdk, -⟩ := base_decl_ok hbd
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
      have hStrEq := strOfString_stringOfStr hinto
      obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := readStep_quot
        (T₁ := ⟨g₁, K₁, _, T.E.snoc (.quot ηeq), T.pre.step, B₁, ps₁, hnodup₁, u₁, p₁⟩)
        hArc hI2 hroot hci hlog hrec hq hfp hStoreAuth (fun hC hWA =>
        quot_type_step hE hC hWA hroot hdk hsEq hStrEq hqd hfp hStoreAuth ηeq hEqBlock hndNew occNew ty₀ htyD htyP
          gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe hResolvesFoot
          hSpellings hKnown hReservedStep hNatStep hHeadTy hPropProj)
      exact ⟨hE₁, hI₁, ⟨⟨⟨st.stepPre, st.preEq, fun _ => st.preserves hI2.2.1⟩, hst⟩⟩⟩
    | quotMember _ _ hfl hA hc hlog hinp hrec hroot hq hfp hinto hbd hqd hks hStoreAuth η rcNew hqRole hrcKind hndNew
        occNew ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew
        hResolveSafe hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy =>
      subst hinp
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      obtain ⟨hdk, -⟩ := base_decl_ok hbd
      unfold core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str
        alloc.string.String.Insts.CoreConvertFromShared0Str.from at hinto
      have hStrEq := strOfString_stringOfStr hinto
      obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := readStep_quot
        (T₁ := ⟨g₁, K₁, T.ζ, T.E, T.pre, B₁, ps₁, hnodup₁, u₁, p₁⟩)
        hArc hI2 hroot hci hlog hrec hq hfp hStoreAuth (fun hC hWA =>
        ⟨hE, quot_member_step hE hC hWA hroot hdk hks hStrEq hqd hfp hStoreAuth η rcNew hqRole hrcKind hndNew occNew
          ty₀ htyD htyP gCk hCkBridge g₁ K₁ ps₁ hnodup₁ u₁ p₁ B₁ hext hdecInj hcoNew hBResNew hDeclNew hResolveSafe
          hResolvesFoot hSpellings hKnown hReservedStep hNatStep hHeadTy⟩)
      exact ⟨hE₁, hI₁, ⟨⟨⟨st.stepPre, st.preEq, fun _ => st.preserves hI2.2.1⟩, hst⟩⟩⟩

    | cliqueCollect _ _ hfl hA hc hlog hrec hbd hk hx hcm hmid =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      exact readStep_inert (g₁ := T.g) (readInv_clique_collect hArc hI2 hci hlog hrec hbd hk hx hcm hmid)
    | cliqueComplete _ _ hfl hA hc hlog hrec hbd hk hx hcm hmid hjobs hP =>
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      exact readStep_inert (readInv_clique_complete hbv hArc hI2 hjobs hci hlog hrec hbd hk hx hcm hmid hP)

    | exportInd hNP hRA hccr hNR _ _ hfl hA hc hlog hinp hrec hadd hfp hKI hKOut hStoreAuth gLive0 gLive1 g₁ KLive0
        KLive1 K₁ I ps₁ hnodup₁ u₁ p₁ B₁ B₂ hext hLiveBridge0 hLiveBridge1 hMono hCovNew hAdmit =>
      subst hinp
      have hI2 := readInv_fast_line hI hfl hA
      obtain ⟨-, hci⟩ := commit_accepted hc
      obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := readStep_export hNP hRA hbv hccr hNR hArc hI2 hci hlog rfl hrec hadd hfp hKI
        hKOut hStoreAuth gLive0 gLive1 g₁ KLive0 KLive1 K₁ I ps₁ hnodup₁ u₁ p₁ B₁ B₂ hext hLiveBridge0 hLiveBridge1 hMono
        hCovNew (hAdmit hE)
      exact ⟨hE₁, hI₁, ⟨⟨⟨st.stepPre, st.preEq, fun _ => st.preserves hI2.2.1⟩, hst⟩⟩⟩

#print axioms ReadStep.sound

/-- A declaration stream with a step in front. -/
def DeclStream.cons {S₀ S₁ S₂ : CheckedWorld} (st : DeclStreamStep S₀ S₁) : DeclStream S₁ S₂ → DeclStream S₀ S₂
  | .nil _ => .snoc (.nil _) st
  | .snoc tr st' => .snoc (DeclStream.cons st tr) st'

theorem DeclStream.AllStepOK.cons {p : ∀ {ζ sig}, Env ζ → Entry ζ sig → Prop} {S₀ S₁ S₂ : CheckedWorld}
    {st : DeclStreamStep S₀ S₁} (hst : Env.Prefix.ForallEnv p st.stepPre) :
    ∀ {tr : DeclStream S₁ S₂}, DeclStream.AllStepOK p tr → DeclStream.AllStepOK p (DeclStream.cons st tr)
  | .nil _, _ => .snoc (.nil _) hst
  | .snoc _ _, .snoc hprev hp => .snoc (DeclStream.AllStepOK.cons hst hprev) hp

/-- A read of lines keeps the read invariant and moves the logical world by a declaration stream. -/
theorem ReadTrace.sound (hbv : BuiltinsValidateFrame) (hArc : ArcGetMutLaw) {T0 : Type}
    {inst : alloc.io.read.Read T0} {k : Nat} {s s' : ReadState} {T T' : M1Target} {ls : List (Slice U8)}
    (h : ReadTrace inst k s T ls s' T') {hE : EnvWF T.E} (hI : ReadInv s.2.1 T hE) :
    ∃ hE' : EnvWF T'.E, ReadInv s'.2.1 T' hE' ∧
      Nonempty (Σ' tr : DeclStream (T.toCheckedWorld s.2.1 hE) (T'.toCheckedWorld s'.2.1 hE'),
        DeclStream.AllStepOK (Metalean.StepOK Entry.SetSupported) tr) := by
  induction h with
  | nil => exact ⟨hE, hI, ⟨⟨.nil _, .nil _⟩⟩⟩
  | cons hs _ ih =>
    obtain ⟨hE₁, hI₁, ⟨⟨st, hst⟩⟩⟩ := hs.sound hbv hArc hI
    obtain ⟨hE', hI', ⟨⟨tr, htr⟩⟩⟩ := ih hI₁
    exact ⟨hE', hI', ⟨⟨DeclStream.cons st tr, DeclStream.AllStepOK.cons hst htr⟩⟩⟩

#print axioms ReadTrace.sound

end Layered.Check
