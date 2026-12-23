module

public import Model.Reads
public import SessionTheory.Lift
public import SessionTheory.PropProj
public import SessionTheory.RecursorConvention
public import Metalean.SetSemantics.Consistency.Extension
public import Metalean.Builtin.Env

/-!
# Denoting rows and predecessor environments

`RowReadsT`, `RolesBound`, `ReservedRows`, `RowsDenote`, `Pred`, `Pred.seed`, and lifting
`RowReadsT` along an environment prefix.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check
open Leap.SessionTheory (CtxEquiv Ren.toSubst posFields RowFieldExchange PropProjMotiveOKStable
  ctxEquiv_map srcFieldMentioned_map_iff block_map posFields_map ren_toSubst_map ctx_split_map
  decor_map_srcFields decor_map_ctorPerm subst_map_apply params_map rowFieldExchange_map
  envMap_step decor_map_mapHead propProj_none)

/-! ### Tree-level constructor telescope helpers -/

/-- The body of the `k`-th leading Π node of `t`. -/
def Term.piBodyAt : Term → Nat → Option Term
  | .pi _ b, 0 => some b
  | .pi _ b, k + 1 => b.piBodyAt k
  | _, _ => none

/-- The domain of the `k`-th leading Π node of `t`. -/
def Term.piDomainAt : Term → Nat → Option Term
  | .pi d _, 0 => some d
  | .pi _ b, k + 1 => b.piDomainAt k
  | _, _ => none

/-- `t` does not mention the bound variable of de Bruijn index `i`. -/
def Term.avoids : Term → Nat → Bool
  | .bound j, i => j != i
  | .free _, _ => true
  | .sort _, _ => true
  | .const _ _, _ => true
  | .natLit _, _ => true
  | .strLit _, _ => true
  | .byteArrayLit _, _ => true
  | .app f a, i => f.avoids i && a.avoids i
  | .lam d b, i => d.avoids i && b.avoids (i + 1)
  | .pi d b, i => d.avoids i && b.avoids (i + 1)
  | .letE ty v b, i => ty.avoids i && v.avoids i && b.avoids (i + 1)
  | .proj _ _ s, i => s.avoids i

/-- Field `f` of a constructor type `t` with `np` parameters is used by the rest of the type. -/
def Term.rawUses (t : Term) (np f : Nat) : Prop :=
  ∃ b, t.piBodyAt (np + f) = some b ∧ b.avoids 0 = false

/-- The strict prefix support of written field `g` of constructor type `t`. -/
inductive Term.RawSupport (t : Term) (np g : Nat) : Nat → Prop where
  | direct {j d} : j < g → t.piDomainAt (np + g) = some d →
      d.avoids (g - 1 - j) = false → Term.RawSupport t np g j
  | trans {j j' d} : Term.RawSupport t np g j' → j < j' → t.piDomainAt (np + j') = some d →
      d.avoids (j' - 1 - j) = false → Term.RawSupport t np g j

/-- `u` semantically evaluates to `lv` under the parameter list `ps`. -/
def LvlDenotes (ps : List Name) (u : ULevel) (lv : Level ps.length) : Prop :=
  ∀ (ν : Param ps.length → Nat) (φ : Name → Nat), (∀ i : Param ps.length, φ ps[i] = ν i) →
    u.eval φ = lv.eval ν

/-- Tree-level counterpart of `SessionTheory.SupportConv`. -/
def SupportConvT {ζ : Sigs} (E : Env ζ) (t : Term) {nl np k : Nat}
    (PW : Ctx ζ nl 0 (np + k)) (posCtx : Ctx ζ nl 0 (np + k)) (p : Perm k) (nf : Nat)
    (g : Fin k) : Prop :=
  ∃ (m : Nat) (ΓS : Ctx ζ nl 0 (np + m)) (incl : Ren (np + m) (np + g))
    (A : Expr ζ nl (np + m)) (τ : Subst ζ nl (np + (p.toMeta g).val) (np + m)),
    (∀ (v : Var (np + m)) (_ : v.val < np), (incl v).val = v.val) ∧
    (∀ v₁ v₂ : Var (np + m), v₁ < v₂ → incl v₁ < incl v₂) ∧
    (∀ (j : Nat) (_ : j < g.val), Term.RawSupport t np g.val j ↔ ∃ v, (incl v).val = np + j) ∧
    (∀ v : Var (np + m), (ΓS.get v).subst (Ren.toSubst incl) =
      Ctx.get (incl v) (Tele.split (Nat.zero_le _) (k - g.val)
        (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega))).1) ∧
    A.subst (Ren.toSubst incl) = PW.entry (Nat.zero_le _) (by have := g.isLt; omega) ∧
    (∀ (v : Var (np + (p.toMeta g).val)) (hv : v.val < np), τ v = .var ⟨v.val, by omega⟩) ∧
    (∀ (q' : Nat) (hq' : q' < (p.toMeta g).val), q' < nf →
      (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).mentions ⟨np + q', by omega⟩ = true →
      (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val < g.val ∧
      Term.RawSupport t np g.val (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      t.rawUses np (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
      ∃ v, (incl v).val = np + (p.toLean ⟨q', by have := (p.toMeta g).isLt; omega⟩).val ∧
        τ ⟨np + q', by omega⟩ = .var v) ∧
    (E[ΓS] ⊢ A ≡ (posCtx.entry (p := np + (p.toMeta g).val) (Nat.zero_le _)
        (by have := (p.toMeta g).isLt; omega)).subst τ typ)

/-- Tree-level counterpart of `SessionTheory.WrittenCtorTele`. -/
def WrittenCtorTeleT {ζ : Sigs} (E : Env ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    {pre : punitEnv.as ⟶ E.as} (ρ : Roles E pre) (t : Term)
    (sSort : Fin ι.nsorts) (c : Fin (ι.nctors sSort)) (hi : IsEmpty (Fin (ι.nindices sSort)))
    (dec : IndBlockDecor E η) (ty : Expr ζ ι.nlevels 0) : Prop :=
  ∃ (Pw : Ctx ζ ι.nlevels 0 ι.nparams)
    (w : Expr ζ ι.nlevels (ι.nparams + ι.allCtorArity (.inl sSort) c)),
    ty = (Pw ++ dec.srcFields (.inl sSort) c).pi w ∧
    CtxEquiv E Pw (E.get η).block.params ∧
    (E[(E.get η).block.params ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ ok) ∧
    (E[Pw ++ dec.srcFields (.inl sSort) c] ⊢ w ≡
      .ind η sSort Level.param (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩) hi.elim typ) ∧
    (∃ hd : Expr ζ ι.nlevels 0,
      ρ.denote (.ind η sSort) ((List.finRange ι.nlevels).map Level.param) = some hd ∧
      w = hd.wkClosed.apps (fun q : Fin ι.nparams => .var ⟨q.val, by omega⟩)) ∧
    (∀ (f : Nat) (_ : f < ι.allCtorArity (.inl sSort) c),
      t.rawUses ι.nparams f ↔ SrcFieldMentioned (dec.srcFields (.inl sSort) c) f) ∧
    ∀ g : Fin (ι.allCtorArity (.inl sSort) c),
      SupportConvT E t ((E.get η).block.params ++ dec.srcFields (.inl sSort) c)
        ((E.get η).block.params ++ posFields E η (.inl sSort) c)
        (dec.ctorPerm (.inl sSort) c) (ι.allCtorNfields (.inl sSort) c) g

/-! ### Row readings -/

/-- Tree-level counterpart of `SessionTheory.RowReadsWith`. -/
def RowReadsT {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (d : Row) : Prop :=
  ∃ (rc : RoleCoord (ζ := ζ)) (hnd : d.params.Nodup)
    (ty₀ : Expr ζ d.params.length 0) (u : Level d.params.length),
    ρ.coord d.name = some rc ∧
    Reads E .all ρ d.params hnd .nil (fun _ => none) d.type ty₀ ∧
    ProjTeleOK E ρ d.type ty₀ ∧
    (E[.nil] ⊢ ty₀ : .sort u) ∧
    (∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length),
      let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
      ∃ t : Expr ζ ℓ 0,
        ρ.denote rc ls = some t ∧ (E[.nil] ⊢ t : ty₀{lsFun})) ∧
    (∀ val hints, d.kind = .definition val hints → d.unsafeFlag = false → d.partialFlag = false →
      ∃ v₀ : Expr ζ d.params.length 0,
        Reads E .all ρ d.params hnd .nil (fun _ => none) val v₀ ∧
        ProjTeleOK E ρ val v₀ ∧
        (E[.nil] ⊢ v₀ : ty₀) ∧
        ∀ {ℓ : Nat} (ls : List (Level ℓ)) (hlen : ls.length = d.params.length)
          (t : Expr ζ ℓ 0),
          let lsFun : Param d.params.length → Level ℓ := fun i => ls[i.val]'(by omega)
          ρ.denote rc ls = some t → (E[.nil] ⊢ t ≡ v₀{lsFun} : ty₀{lsFun})) ∧
    (∀ np ni ctors rec nst all res idx imp isK hasProj hasEta large,
      d.kind = .former np ni ctors rec nst all res idx imp isK hasProj hasEta large →
      ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (dec : IndBlockDecor E η),
        rc = .ind η sSort ∧ ρ.indDecor η = some dec ∧
        np = ι.nparams ∧ ni = ι.nindices sSort ∧
        all.length = ι.nsorts ∧
        imp = dec.isImpredicative ∧ isK = dec.isK ∧
        hasProj = dec.hasProjections sSort ∧ hasEta = dec.hasEta sSort ∧
        large = !dec.onlyProp ∧
        (∃ hct : ctors.length = ι.nctors sSort,
          ∀ (j : Nat) (hj : j < ctors.length),
            ρ.coord (ctors[j]'hj) = some (.ctor η sSort ⟨j, hct ▸ hj⟩)) ∧
        (rec = false →
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∀ c : Fin (ι.nctors sSort), RowFieldExchange E η dec (.inl sSort) c) ∧
        (imp = false →
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (f : Fin (ι.ctors s' c).nfields),
            (((E.get η).block.ctors s' c).ordinary f).level ≤ (E.get η).block.level) ∧
          (∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')) (r : Fin (ι.ctors s' c).nrecFields),
            ∃ u_r : Level ι.nlevels,
              (E[(E.get η).block.params ++ ((E.get η).block.ctors s' c).ordinaryTele] ⊢
                recFieldBaseType E η s' c r : .sort u_r) ∧
              u_r ≤ (E.get η).block.level)) ∧
        (hasProj = true → imp = false ∧ ι.nctors sSort = 1 ∧ ι.nindices sSort = 0) ∧
        (hasEta = true →
          hasProj = true ∧ imp = false ∧ ι.nctors sSort = 1 ∧ ι.nindices sSort = 0 ∧
          ι.nnested = 0 ∧
          ∀ (s' : Fin ι.nsorts) (c : Fin (ι.nctors s')), (ι.ctors s' c).nrecFields = 0) ∧
        (∃ (hEq : ι.nlevels = d.params.length),
          LvlDenotes d.params res (hEq ▸ (E.get η).block.level))) ∧
    (∀ ind np nf, d.kind = .ctor ind np nf →
      ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (sSort : Fin ι.nsorts)
        (c : Fin (ι.nctors sSort)),
        rc = .ctor η sSort c ∧ ρ.coord ind = some (.ind η sSort) ∧
        np = ι.nparams ∧ nf = ι.allCtorArity (.inl sSort) c ∧
        ((E.get η).block.level = .zero →
          (∀ c' : Fin (ι.nctors sSort), c' = c) →
          (hi : IsEmpty (Fin (ι.nindices sSort))) →
          ∀ dec, ρ.indDecor η = some dec →
            ∃ (hEq : ι.nlevels = d.params.length),
              WrittenCtorTeleT E η ρ d.type sSort c hi dec (hEq ▸ ty₀))) ∧
    (∀ np ni nm nmin rules k ind, d.kind = .recursor np ni nm nmin rules k ind →
      ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (sSort : ι.SortIdx)
        (dec : IndBlockDecor E η)
        (hpsLen : d.params.length = (if dec.onlyProp then ι.nlevels else ι.nlevels + 1)),
        rc = .recr η sSort ∧ ρ.indDecor η = some dec ∧
        (match sSort with
         | .inl s => ρ.coord ind = some (.ind η s)
         | .inr a =>
           let aux := (E.get η).block.auxSorts a
           ρ.coord ind = some (.ind aux.head aux.sort)) ∧
        np = ι.nparams ∧ ni = ι.allNindices sSort ∧
        nm = ι.nsorts + ι.nnested ∧
        nmin = Fin.sum ι.nctors + Fin.sum ι.auxNctors ∧
        RecursorConvention.checked.KMatches dec.isK k
          ((∀ ν, (E.get η).block.level.eval ν = 0) ∧
            ι.nsorts = 1 ∧ ι.nnested = 0 ∧
            ∃ (h0 : 0 < ι.nsorts), ι.nctors ⟨0, h0⟩ = 1 ∧
              ∃ (hc0 : 0 < ι.nctors ⟨0, h0⟩), ι.allCtorArity (.inl ⟨0, h0⟩) ⟨0, hc0⟩ = 0) ∧
        let ls : Fin ι.nlevels → Level d.params.length := fun j =>
          if hop : dec.onlyProp then
            .param ⟨j.val, by have := j.isLt; simp [hop] at hpsLen; omega⟩
          else
            .param ⟨j.val + 1, by have := j.isLt; simp [hop] at hpsLen; omega⟩
        let l : Level d.params.length :=
          if hop : dec.onlyProp then .zero
          else .param ⟨0, by simp [hop] at hpsLen; omega⟩
        ∀ r ∈ rules,
          ∃ (c : Fin (ι.allNctors sSort)) (rhs₀ : Expr ζ d.params.length 0),
            r.nfields = ι.allCtorArity sSort c ∧
            (match sSort, c with
             | .inl s, c => ρ.coord r.ctor = some (.ctor η s c)
             | .inr a, c =>
               let aux := (E.get η).block.auxSorts a
               let c_aux := c.cast aux.nctors_eq.symm
               ρ.coord r.ctor = some (.ctor aux.head aux.sort c_aux) ∧
               ∀ dec_aux, ρ.indDecor aux.head = some dec_aux →
                 (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                   ((dec.ctorPerm (.inr a) c).toMeta j).val =
                     ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                       have hj := j.isLt; have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                       omega⟩).val) ∧
                 (dec.srcFields (.inr a) c =
                   (Ctx.substN ((E.get η).block.auxParams η a Level.param .var)
                     (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                     ((dec_aux.srcFields (.inl aux.sort) c_aux){(E.get η).block.auxLevels a Level.param})).castEnd
                     (by
                       have h := aux.ctorArity_eq c
                       dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                       omega))) ∧
            Reads E .all ρ d.params hnd .nil (fun _ => none) r.rhs rhs₀ ∧
            ProjTeleOK E ρ r.rhs rhs₀ ∧
            (E[.nil] ⊢ rhs₀ : publicRuleRedexPiType E η ls l dec sSort c) ∧
            (E[publicRuleRedexCtx E η ls l dec sSort c] ⊢
              rhs₀.wkClosed.apps (fun v => .var v) ≡
                publicRuleSaturatedRedex E η ls l dec sSort c :
              publicRuleRedexRet E η ls dec sSort c)) ∧
    (∀ q fam eqName, d.kind = .quotient q fam eqName →
      ∃ (η : Head ζ (.quot .raised)),
        (q = .type → rc = .quotTy η) ∧ (q = .ctor → rc = .quotMk η) ∧
        (q = .lift → rc = .quotLift η) ∧ (q = .ind → rc = .quotInd η))

/-! ### `RolesBound`, `ReservedRows`, `RowsDenote`, and `Pred` -/

/-- Every public role of every head other than the private seed block is bound by `ρ`; the seed
block has no decoration. Each installed quotient head uses the raised formation rule. -/
def RolesBound {ζ : Sigs} (E : Env ζ) (pre : punitEnv.as ⟶ E.as) (ρ : Roles E pre) :
    (sig : Sig) → Head ζ sig → Prop
  | .const kind nl, η => ∃ n, ρ.coord n = some (.const kind nl η)
  | .inductive ι, η =>
    if η.position = ((Head.here : Head punitSigs (.inductive PUnit.sig)).map pre.sigs).position then
      ρ.indDecor η = none
    else
      (∃ d, ρ.indDecor η = some d) ∧ (∀ s : Fin ι.nsorts, ∃ n, ρ.coord n = some (.ind η s)) ∧
      (∀ (s : Fin ι.nsorts) (c : Fin (ι.nctors s)), ∃ n, ρ.coord n = some (.ctor η s c)) ∧
      (∀ s : ι.SortIdx, ∃ n, ρ.coord n = some (.recr η s))
  | .quot qr, η => qr = .raised ∧ ∃ n, ρ.coord n = some (.quotTy η)

/-- Reserved-type invariants maintained across every step, covering the seven reserved inductives
(`Nat`, `Bool`, `Eq`, `Iff`, `Nonempty`, plus `False`/`True` checked by `ReservedOK`). -/
structure ReservedRows {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (rows : List Row) : Prop where
  nat : `Nat ∈ rows.map (·.name) →
    ∃ natT zeroT succT : Expr ζ 0 0,
      ρ.head `Nat List.nil = some natT ∧
      ρ.head `Nat.zero List.nil = some zeroT ∧
      ρ.head `Nat.succ List.nil = some succT ∧
      (E[.nil] ⊢ zeroT : natT) ∧
      (E[.nil] ⊢ succT : .forallE natT natT.wk)
  zero : `Nat.zero ∈ rows.map (·.name) →
    ∃ t : Expr ζ 0 0, ρ.head `Nat.zero List.nil = some t
  succ : `Nat.succ ∈ rows.map (·.name) →
    ∃ t : Expr ζ 0 0, ρ.head `Nat.succ List.nil = some t
  bool : `Bool ∈ rows.map (·.name) →
    ∃ boolT bt bf : Expr ζ 0 0,
      ρ.head `Bool List.nil = some boolT ∧
      ρ.head `Bool.true List.nil = some bt ∧
      ρ.head `Bool.false List.nil = some bf ∧
      (E[.nil] ⊢ bt : boolT) ∧ (E[.nil] ⊢ bf : boolT)
  eq : ∀ rc, ρ.coord `Eq = some rc →
    ∃ ηEq : Head ζ (.inductive Eq.sig),
      rc = .ind ηEq ⟨0, by decide⟩ ∧ (E.get ηEq).block = Eq.block
  iff : ∀ rc, ρ.coord `Iff = some rc →
    ∃ ηIff : Head ζ (.inductive Iff.sig),
      rc = .ind ηIff ⟨0, by decide⟩ ∧ (E.get ηIff).block = Iff.block
  nonempty : ∀ rc, ρ.coord `Nonempty = some rc →
    ∃ ηNe : Head ζ (.inductive Nonempty.sig),
      rc = .ind ηNe ⟨0, by decide⟩ ∧ (E.get ηNe).block = Nonempty.block
  quot : ∀ rc, ρ.coord `Quot = some rc →
    ∃ ηQ : Head ζ (.quot .raised), rc = .quotTy ηQ
  quotMk : ∀ rc, ρ.coord `Quot.mk = some rc →
    ∃ ηQ : Head ζ (.quot .raised), rc = .quotMk ηQ ∧ ρ.coord `Quot = some (.quotTy ηQ)

/-- What it means for a list of safe rows to denote a calculus environment `E` via `ρ`. -/
structure RowsDenote {ζ : Sigs} (E : Env ζ) {pre : punitEnv.as ⟶ E.as}
    (ρ : Roles E pre) (rows : List Row) : Prop where
  nodup : (rows.map (·.name)).Nodup
  safe : ∀ r ∈ rows, r.unsafeFlag = false ∧ r.partialFlag = false
  dom : ∀ n, (∃ rc, ρ.coord n = some rc) ↔ n ∈ rows.map (·.name)
  bound : ∀ (sig : Sig) (η : Head ζ sig), RolesBound E pre ρ sig η
  reads : ∀ r ∈ rows, RowReadsT E ρ r
  ctorKind : ∀ r ∈ rows, ∀ {ι} (η : Head ζ (.inductive ι)) s c,
    ρ.coord r.name = some (.ctor η s c) → ∃ parent np nf, r.kind = .ctor parent np nf
  quotName : ∀ r ∈ rows, ∀ (η : Head ζ (.quot .raised)),
    (ρ.coord r.name = some (.quotTy η) → ∃ eqName, r.kind = .quotient .type r.name eqName) ∧
    (ρ.coord r.name = some (.quotMk η) →
      ∃ fam eqName, r.kind = .quotient .ctor fam eqName ∧ ρ.coord fam = some (.quotTy η)) ∧
    (ρ.coord r.name = some (.quotLift η) →
      ∃ fam eqName, r.kind = .quotient .lift fam eqName ∧ ρ.coord fam = some (.quotTy η)) ∧
    (ρ.coord r.name = some (.quotInd η) →
      ∃ fam eqName, r.kind = .quotient .ind fam eqName ∧ ρ.coord fam = some (.quotTy η))
  quotOne : ∀ r₁ ∈ rows, ∀ r₂ ∈ rows, ∀ qk fam eq₁ eq₂,
    r₁.kind = .quotient qk fam eq₁ → r₂.kind = .quotient qk fam eq₂ → r₁.name = r₂.name
  quotEq : ∀ r ∈ rows, ∀ fam eqName (ηQ : Head ζ (.quot .raised)),
    r.kind = .quotient .type fam eqName →
    ρ.coord r.name = some (.quotTy ηQ) →
    ρ.coord eqName = some (.ind (E.get ηQ).eqHead ⟨0, by decide⟩)
  canonicalEq : ∀ eqName, HasCanonicalEqAt eqName rows →
    ∃ ηEq : Head ζ (.inductive Eq.sig),
      ρ.coord eqName = some (.ind ηEq ⟨0, by decide⟩) ∧ (E.get ηEq).block = Eq.block
  reserved : ReservedRows E ρ rows
  propProj : PropProjMotiveOKStable E pre ρ.indDecor
  axioms : ∀ {ℓ : Nat} (η : Head ζ (.const .axiom ℓ)),
    ∃ r ∈ rows, r.kind = .axiom ∧ ρ.coord r.name = some (.const .axiom ℓ η) ∧
      ∃ (hnd : r.params.Nodup) (hlen : r.params.length = ℓ),
        Reads E .all ρ r.params hnd .nil (fun _ => none) r.type (hlen.symm ▸ (E.get η).constType)

theorem RowsDenote.quotEq_head {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}
    {ρ : Roles E pre} {rows : List Row} (h : RowsDenote E ρ rows)
    {r : Row} (hr : r ∈ rows) {fam eqName : Name} {ηQ : Head ζ (.quot .raised)}
    {ηEq : Head ζ (.inductive Eq.sig)}
    (hk : r.kind = .quotient .type fam eqName)
    (hcoQ : ρ.coord r.name = some (.quotTy ηQ))
    (hcoEq : ρ.coord eqName = some (.ind ηEq ⟨0, by decide⟩)) :
    (E.get ηQ).eqHead = ηEq := by
  have h1 := h.quotEq r hr fam eqName ηQ hk hcoQ
  rw [hcoEq] at h1
  cases h1
  rfl

/-- A well-formed environment that the rows denote, with model support at every entry. -/
structure Pred where
  ζ : Sigs
  E : Env ζ
  pre : Env.Prefix punitEnv E
  wf : EnvWF E
  rows : List Row
  ρ : Roles E pre
  denotes : RowsDenote E ρ rows
  supported : Env.Prefix.ForallEnv (fun E e => e.SetSupported E) pre

/-! ### Seed predecessor (`punitEnv`, empty rows) -/

def Roles.seed : Roles punitEnv (Env.Prefix.refl (E := punitEnv)) where
  coord _ := none
  indDecor _ := none
  coordInj _ _ _ h := by cases h
  seedPriv _ _ h := by cases h

def Pred.seed : Pred where
  ζ := punitSigs
  E := punitEnv
  pre := .refl
  wf := punitEnv_wf
  rows := []
  ρ := Roles.seed
  denotes := {
    nodup := List.nodup_nil
    safe := fun _ h => by cases h
    dom := fun _ => by simp [Roles.seed]
    bound := fun sig η => by
      cases η with
      | here => simp [RolesBound, Roles.seed]
      | there η => cases η
    reads := fun _ h => by cases h
    ctorKind := fun _ h => by cases h
    quotName := fun _ h => by cases h
    quotOne := fun _ h => by cases h
    quotEq := fun _ h => by cases h
    canonicalEq := fun _ ⟨_, _, h, _⟩ => by cases h
    reserved := {
      nat := fun h => by cases h
      zero := fun h => by cases h
      succ := fun h => by cases h
      bool := fun h => by cases h
      eq := fun _ h => by cases h
      iff := fun _ h => by cases h
      nonempty := fun _ h => by cases h
      quot := fun _ h => by cases h
      quotMk := fun _ h => by cases h
    }
    propProj := propProj_none punitEnv _ Roles.seed.indDecor (fun _ => rfl)
    axioms := fun η => by cases η with | there η => cases η
  }
  supported := .refl

/-! ### Lifting `RowReadsT` along an environment prefix -/

theorem supportConvT_map {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁} (ext : E₀.as ⟶ E₁.as)
    {t : Term} {nl np k : Nat} {PW posCtx : Ctx ζ₀ nl 0 (np + k)} {p : Perm k} {nf : Nat}
    {g : Fin k} (h : SupportConvT E₀ t PW posCtx p nf g) :
    SupportConvT E₁ t (PW.map ext.sigs) (posCtx.map ext.sigs) p nf g := by
  have hK : HeadRuleSet.MapsTo ext.sigs (.all : HeadRuleSet ζ₀) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  obtain ⟨m, ΓS, incl, A, τ, hpar, hmono, hS, hent, hA, hτp, hτm, hconv⟩ := h
  refine ⟨m, ΓS.map ext.sigs, incl, A.map ext.sigs, Subst.map ext.sigs τ,
    hpar, hmono, hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [Ctx.get_map, ← ren_toSubst_map ext, hent v]
    have hc : (PW.map ext.sigs).castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega) =
        Ctx.map ext.sigs (PW.castEnd (b' := np + g.val + (k - g.val)) (by have := g.isLt; omega)) := by
      simp only [Ctx.map, Tele.map_castEnd]
    rw [hc, ctx_split_map, Ctx.get_map]
  · rw [← ren_toSubst_map ext, hA, Ctx.entry_map]
  · intro v hv; simp [Subst.map, hτp v hv]
  · intro q' hq' hqf hmen
    rw [← Ctx.entry_map, Expr.mentions_map] at hmen
    obtain ⟨hlt, hsup, huse, v, hv, hτ⟩ := hτm q' hq' hqf hmen
    exact ⟨hlt, hsup, huse, v, hv, by simp [Subst.map, hτ]⟩
  · have := TypeEqR.map ext hK hconv
    simpa [Ctx.entry_map, Expr.map_subst] using this

theorem writtenCtorTeleT_lift {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ext : E₀.as ⟶ E₁.as}
    (hext : Roles.Extends ρ₀ ρ₁ ext)
    {ι : IndSig} {η : Head ζ₀ (.inductive ι)} {sSort : Fin ι.nsorts} {c : Fin (ι.nctors sSort)}
    {hi : IsEmpty (Fin (ι.nindices sSort))} {dec : IndBlockDecor E₀ η} {t : Term}
    {ty : Expr ζ₀ ι.nlevels 0}
    (h : WrittenCtorTeleT E₀ η ρ₀ t sSort c hi dec ty) :
    WrittenCtorTeleT E₁ (η.map ext.sigs) ρ₁ t sSort c hi (dec.map ext) (ty.map ext.sigs) := by
  have hK : HeadRuleSet.MapsTo ext.sigs (.all : HeadRuleSet ζ₀) .all :=
    HeadRuleSet.MapsTo.all_right _ _
  obtain ⟨Pw, w, hty, hPw, hok₁, hok₂, hw, ⟨hd, hhd, hwhd⟩, huses, hsupp⟩ := h
  have hP := params_map ext η
  have hF := posFields_map ext η (.inl sSort) c
  refine ⟨Pw.map ext.sigs, w.map ext.sigs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hty, Ctx.map_pi, Ctx.map_append]; rfl
  · rw [hP]; exact ctxEquiv_map ext hPw
  · rw [hP, decor_map_srcFields, ← Ctx.map_append]; exact CtxWF.map ext hok₁
  · rw [decor_map_srcFields, ← Ctx.map_append]; exact CtxWF.map ext hok₂
  · have := TypeEqR.map ext hK hw
    rw [decor_map_srcFields, ← Ctx.map_append]
    simp only [Expr.map.ind, Expr.map.var] at this
    convert this using 3
  · refine ⟨hd.map ext.sigs, ?_, ?_⟩
    · simpa [RoleCoord.map] using Roles.denote_map hext (rc := .ind η sSort) hhd
    · rw [hwhd, Expr.map_apps, Expr.map_wkClosed]; rfl
  · intro f hf
    exact (huses f hf).trans (srcFieldMentioned_map_iff ext _ f).symm
  · intro g
    have := supportConvT_map ext (hsupp g)
    rw [Ctx.map_append, Ctx.map_append, ← hP, ← hF] at this
    exact this

theorem rowReadsT_lift {ζ₀ ζ₁ : Sigs} {E₀ : Env ζ₀} {E₁ : Env ζ₁}
    {pre₀ : punitEnv.as ⟶ E₀.as} {pre₁ : punitEnv.as ⟶ E₁.as}
    {ρ₀ : Roles E₀ pre₀} {ρ₁ : Roles E₁ pre₁} {ext : E₀.as ⟶ E₁.as}
    (hext : Roles.Extends ρ₀ ρ₁ ext)
    (hdecInj : ∀ {ι : IndSig} (η : Head ζ₀ (.inductive ι)) (dec₁ : IndBlockDecor E₁ (η.map ext.sigs)),
      ρ₁.indDecor (η.map ext.sigs) = some dec₁ →
      ∃ dec₀ : IndBlockDecor E₀ η, ρ₀.indDecor η = some dec₀ ∧ dec₁ = dec₀.map ext)
    {d : Row} (hr : RowReadsT E₀ ρ₀ d) :
    RowReadsT E₁ ρ₁ d := by
  obtain ⟨rc, hndp, ty₀, u, hco, htyD, htyP, htyTy, hdenAll, hdef, hind, hctor, hrec, hquot⟩ := hr
  refine ⟨rc.map ext.sigs, hndp, ty₀.map ext.sigs, u,
    hext.coord_mono d.name rc hco,
    Reads.map hext htyD,
    ProjTeleOK.map hext htyP,
    by simpa using htyTy.map ext,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    obtain ⟨t, hdt, hty⟩ := hdenAll ls hlen
    refine ⟨t.map ext.sigs, Roles.denote_map hext hdt, ?_⟩
    have hty' := hty.map ext
    rwa [Expr.map_instL] at hty'
  · intro val hints hk hs₁ hs₂
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val hints hk hs₁ hs₂
    refine ⟨v₀.map ext.sigs, Reads.map hext hvD, ProjTeleOK.map hext hvP,
      by simpa using hvTy.map ext, ?_⟩
    intro ℓ ls hlen t
    dsimp only
    intro hdt
    obtain ⟨t₀, hdt₀, _⟩ := hdenAll ls hlen
    have hdt₁ := Roles.denote_map hext hdt₀
    rw [hdt] at hdt₁; cases hdt₁
    have hEq := (hunf ls hlen t₀ hdt₀).map ext
    rwa [Expr.map_instL, Expr.map_instL] at hEq
  · intro np ni ctors rec nst all res idx imp isK hasProj hasEta large hk
    obtain ⟨ι, η, sSort, dec, rfl, hdec, hnp, hni, hall, himp, hisK, hproj, heta, hlarge,
      ⟨hct, hctors⟩, hnorec, hfx, hpred, hprojOK, hetaOK, ⟨hEq, hlvD⟩⟩ :=
      hind np ni ctors rec nst all res idx imp isK hasProj hasEta large hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, dec.map ext, rfl,
      hext.indDecor_mono η dec hdec, hnp, hni, hall,
      himp, hisK, hproj, heta, hlarge,
      ⟨hct, fun j hj => by simpa [RoleCoord.map] using hext.coord_mono _ _ (hctors j hj)⟩,
      hnorec, fun c => rowFieldExchange_map ext (hfx c), ?_, hprojOK, hetaOK,
      ⟨hEq, by simpa [hblk, Inductive.map] using hlvD⟩⟩
    intro himpF
    obtain ⟨hord, hrecf⟩ := hpred himpF
    refine ⟨?_, ?_⟩
    · intro s' c f
      simpa [hblk, Inductive.map, Ctor.map, Field.map] using hord s' c f
    · intro s' c r
      obtain ⟨ur, hty, hle⟩ := hrecf s' c r
      have hty' := hty.map ext
      refine ⟨ur, ?_, by simpa [hblk, Inductive.map] using hle⟩
      rw [recFieldBaseType_map ext] at hty'
      simpa [hblk, Inductive.map, Ctor.map, Ctor.ordinaryTele_map, Ctx.map_append] using hty'
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, rfl, hcoInd, hnp, hnf, hwr⟩ := hctor ind np nf hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, c, rfl,
      by simpa [RoleCoord.map] using hext.coord_mono _ _ hcoInd, hnp, hnf, ?_⟩
    intro hzero huniq hi dec₁ hdec₁
    have hzero₀ : (E₀.get η).block.level = .zero := by
      simpa [hblk, Inductive.map] using hzero
    obtain ⟨dec₀, hdec₀, rfl⟩ := hdecInj η dec₁ hdec₁
    obtain ⟨hEq, hW⟩ := hwr hzero₀ huniq hi dec₀ hdec₀
    refine ⟨hEq, ?_⟩
    have hcast : ∀ {nl : Nat} (hE : ι.nlevels = nl) (e : Expr ζ₀ nl 0),
        (hE ▸ e.map ext.sigs : Expr ζ₁ ι.nlevels 0) = (hE ▸ e : Expr ζ₀ ι.nlevels 0).map ext.sigs := by
      intro nl hE e; subst hE; rfl
    have hW' := writtenCtorTeleT_lift hext hW
    rw [← hcast hEq ty₀] at hW'
    exact hW'
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, hpsLen, rfl, hdec, hindCo, hnp, hni, hnm, hnmin, hk_prop, hrules⟩ :=
      hrec np ni nm nmin rules k ind hk
    have hblk := block_map ext η
    refine ⟨ι, η.map ext.sigs, sSort, dec.map ext, hpsLen, rfl,
      hext.indDecor_mono η dec hdec, ?_, hnp, hni, hnm, hnmin, ?_, ?_⟩
    · cases sSort with
      | inl s => simpa [RoleCoord.map] using hext.coord_mono _ _ hindCo
      | inr a =>
        have hco' := hext.coord_mono _ _ hindCo
        change ρ₁.coord ind = some (.ind ((E₁.get (η.map ext.sigs)).block.auxSorts a).head
          ((E₁.get (η.map ext.sigs)).block.auxSorts a).sort)
        rw [hblk]; exact hco'
    · exact ⟨hk_prop.1, fun hk' => by simpa [hblk, Inductive.map] using hk_prop.2 hk'⟩
    · dsimp only
      intro r hr
      obtain ⟨c, rhs₀, hnf, hctorCo, hrhsD, hrhsP, hrhsTy, hrhsBeta⟩ := hrules r hr
      refine ⟨c, rhs₀.map ext.sigs, hnf, ?_,
        Reads.map hext hrhsD, ProjTeleOK.map hext hrhsP, ?_, ?_⟩
      · cases sSort with
        | inl s => simpa [RoleCoord.map] using hext.coord_mono _ _ hctorCo
        | inr a =>
          obtain ⟨hcoC, hauxDec⟩ := hctorCo
          have hcoC' := hext.coord_mono _ _ hcoC
          have hAuxLift : ∀ (B₁ : Inductive ζ₁ ι),
              B₁ = (E₀.get η).block.map ext.sigs →
              let aux := B₁.auxSorts a
              let c_aux := c.cast aux.nctors_eq.symm
              ρ₁.coord r.ctor = some (.ctor aux.head aux.sort c_aux) ∧
              ∀ dec_aux, ρ₁.indDecor aux.head = some dec_aux →
                (∀ (j : Fin (ι.allCtorArity (.inr a) c)),
                  (((dec.map ext).ctorPerm (.inr a) c).toMeta j).val =
                    ((dec_aux.ctorPerm (.inl aux.sort) c_aux).toMeta ⟨j.val, by
                      have hj := j.isLt; have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at hj h ⊢
                      omega⟩).val) ∧
                ((dec.map ext).srcFields (.inr a) c =
                  (Ctx.substN (B₁.auxParams (η.map ext.sigs) a Level.param .var)
                    (aux.containerSig.allCtorArity (.inl aux.sort) c_aux)
                    ((dec_aux.srcFields (.inl aux.sort) c_aux){B₁.auxLevels a Level.param})).castEnd
                    (by
                      have h := aux.ctorArity_eq c
                      dsimp only [IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, c_aux] at h ⊢
                      omega)) := by
            intro B₁ hB₁; subst hB₁
            refine ⟨hcoC', fun dec_aux₁ hdec_aux₁ => ?_⟩
            obtain ⟨dec_aux₀, hdec_aux₀, rfl⟩ := hdecInj ((E₀.get η).block.auxSorts a).head dec_aux₁ hdec_aux₁
            obtain ⟨hperm, hsrc⟩ := hauxDec dec_aux₀ hdec_aux₀
            refine ⟨fun j => hperm j, ?_⟩
            simp only [IndBlockDecor.map, hsrc]
            rw [Ctx.map, Tele.map_castEnd]
            congr 1
            change (Ctx.substN _ _ _).map ext.sigs = _
            rw [ctx_map_substN, Ctx.map_instL]
            simp only [Inductive.auxParams_map]
            rfl
          exact hAuxLift (E₁.get (η.map ext.sigs)).block hblk
      · have hty' := hrhsTy.map ext
        rw [publicRuleRedexPiType_map_env ext] at hty'
        exact hty'
      · have hb' := hrhsBeta.map ext
        rw [publicRuleRedexCtx_map_env ext, publicRuleRedexRet_map_env ext,
          publicRuleSaturatedRedex_map_env ext, Expr.map_apps, Expr.map_wkClosed] at hb'
        exact hb'
  · intro q fam eqName hk
    obtain ⟨η, hq⟩ := hquot q fam eqName hk
    exact ⟨η.map ext.sigs,
      fun h => by rw [hq.1 h]; rfl,
      fun h => by rw [hq.2.1 h]; rfl,
      fun h => by rw [hq.2.2.1 h]; rfl,
      fun h => by rw [hq.2.2.2 h]; rfl⟩

end Model
