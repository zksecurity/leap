module

public import LeapRefinement.Image.Decode
public import LeapRefinement.Image.Catalogue
public import LeapRefinement.Decode
public import LeapRefinement.Image.WriterSource
public import LeapRefinement.Image.LoaderAgrees

/-!
# The rows a fresh image writer encodes

The rows of an input as the fresh branch of the encoder writes them, read off the input's arenas: the name keys
and display strings of its name arenas, the levels of its universe arena and the nodes of its term store, each in
handle order; its declarations, whose lookups the image's records reproduce at every key; its group count; and no
registry. `WriterRows input r` says that decoded rows `r` are these; `Layered.Check.FreshWriterDecodes` states that the
fresh writer's stream decodes to them.
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Leap.EndStatement Leap.SessionTheory

/-- The cells of an arena in handle order. -/
noncomputable def arenaList {α : Type} [ArenaRecord α] (a : Kernel.verified_arena.Arena α) : List (Option α) :=
  (List.range (arenaLen a)).map (arenaCell a)

/-- The unpacked nodes of a term store in handle order. -/
noncomputable def termList (sc : Kernel.scope_backend.Storage) : List (Option Kernel.expr_ast.Node) :=
  (List.range (arenaLen sc.packed)).map (termCell sc)

/-- A name key as its view: the text of a string component as UTF-8, a numeric component as its value. -/
def keyView : Kernel.env.NameKey → Option (KeyView Nat)
  | .Root => some .root
  | .Str p s => (String.fromUTF8? ⟨(s.val.map (·.val.toUInt8)).toArray⟩).map (.str p.val ·)
  | .Num p n => some (.num p.val n.val)

/-- A level as its view. -/
def levelView : Kernel.level_ast.Univ → LevelView Nat
  | .Zero => .zero
  | .Param n => .param n.val
  | .Succ a => .succ a.val
  | .Max a b => .max a.val b.val
  | .IMax a b => .imax a.val b.val

/-- The universe arguments of a constant node. -/
def universeArgs (us : Kernel.expr_ast.universe_args.UniverseArgs) : List Nat :=
  match us with
  | none => []
  | some v => v.val.map (·.val)

/-- A node as its view. -/
def nodeView : Kernel.expr_ast.Node → Option (NodeView Nat)
  | .Bound i => some (.bound i.val)
  | .Free i => some (.free i.val)
  | .«Sort» l => some (.sort l.val)
  | .Const c us => some (.const c.val (universeArgs us))
  | .App f a => some (.app f.val a.val)
  | .Lam t b => some (.lam t.val b.val)
  | .Pi t b => some (.pi t.val b.val)
  | .Let t v b => some (.letE t.val v.val b.val)
  | .Proj s i a => some (.proj s.val i.val a.val)
  | .Nat n => some (.natLit n.val)
  | .Str s => some (.strLit s)
  | .ByteArray bs => some (.byteArrayLit (bs.val.map fun b => UInt8.ofNat b.val))

/-- A display string as text. -/
def displayView (s : Str) : Option String := String.fromUTF8? ⟨(s.val.map (·.val.toUInt8)).toArray⟩

/-- The format a load checks against, parameterized by whether a bootstrap registry is expected
(`formatOfWith false source fp = formatOf source fp`). -/
def formatOfWith (bootstrap : Bool) (source : U64 × U64) (fp : U64) : ImageFormat :=
  { formatOf source fp with bootstrap := bootstrap }

/-- The 4-table tail of `readModule nameBound` (`Image/Bootstrap.lean`) that decodes
`MappedArtifactRows.encoded_tables` (`storage/packed.rs:343-345`), consuming all bytes. -/
def decodeArtifactTables (nameBound : Nat) (bs : List UInt8) :
    Option (List Nat × List (Nat × Nat) × List Nat × List BootRow) :=
  let go : Cursor (List Nat × List (Nat × Nat) × List Nat × List BootRow) := do
    let names ← readU32Table
    let levels ← readLevelTable
    let terms ← readU32Table
    let n ← readCount 44
    let rows ← (List.range n).mapM fun _ => readRow nameBound
    pure (names, levels, terms, rows)
  (go.run bs).bind fun (v, rest) => if rest = [] then some v else none

/-- The wire byte of a manifest provenance (`artifact/io/bootstrap.rs:35-39`). -/
def provenanceByte : Kernel.parse.artifact.manifest.Provenance → Nat
  | .Source => 0
  | .StandIn => 1
  | .StockBootstrap => 2

/-- The decoded rows `r` are the rows the image encoder writes from `input` with registry `reg`. -/
structure WriterRowsWith (input : Kernel.parse.Input) (reg : Option RegistryProjection)
    (r : ImageRows) : Prop where
  keys : (arenaList input.env.name_keys).map (·.bind keyView) = r.keys.toList.map some
  display : (arenaList input.env.names).map (·.bind displayView) = r.display.toList.map some
  levels : (arenaList input.t.u.levels).map (·.map levelView) = r.levels.toList.map some
  nodes : (termList input.t.scope).map (·.bind nodeView) = r.nodes.toList.map some
  decls : ∀ k : U32, observe (lookupDeclInMap input.env.decls k) =
    match r.decls.find? (·.name = k.val) with
    | some row => match declK row with
      | some d => .present d
      | none => .nonreturn
    | none => .absent
  count : r.count = input.count.val
  registry : r.registry = reg

/-- The decoded rows `r` are the rows the encoder writes from `input` with an empty bootstrap section. -/
abbrev WriterRows (input : Kernel.parse.Input) (r : ImageRows) : Prop :=
  WriterRowsWith input none r

/-- Every name text of the input is UTF-8: each display string, and each string component of a name key. Rust
guarantees it by the type `str`, which the extraction represents as bytes. -/
def NamesUTF8 (input : Kernel.parse.Input) : Prop :=
  (∀ i s, arenaCell input.env.names i = some s → (displayView s).isSome) ∧
  (∀ i k, arenaCell input.env.name_keys i = some k → (keyView k).isSome)

/-- A kernel hint as its view. -/
def hintsV : Kernel.env.Hints → Metalean.Export.Hints
  | .Opaque => .opaque
  | .Abbrev => .abbrev
  | .Regular h => .regular h.val

/-- A kernel kind as its view. -/
def kindV : Kernel.env.Kind → KindView Nat
  | .Axiom => .axiomRow
  | .Definition v h => .definition v.val (hintsV h)
  | .Opaque => .opaqueRow
  | .Inductive np ni ctors rec nst all res idx imp isK hasProj hasEta large =>
    .former np.val ni.val (ctors.val.map (·.val)) rec nst.val (all.val.map (·.val)) res.val idx.val
      imp isK hasProj hasEta large
  | .Constructor p np nf => .ctor p.val np.val nf.val
  | .Recursor np ni nm nmin rules k parent =>
    .recursor np.val ni.val nm.val nmin.val (rules.val.map fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) k
      parent.val
  | .Quot tag => .quotient tag

/-- A kernel identity as its view. -/
def identityV : Kernel.env.Identity → IdentityView Nat
  | .Body v th => .body v.val th
  | .Theorem f => .theoremHash f.val
  | .Inductive np ni ctors all nst rec uns imp isK hasProj hasEta large =>
    .former np.val ni.val (ctors.val.map (·.val)) (all.val.map (·.val)) nst.val rec uns
      imp isK hasProj hasEta large
  | .Constructor p np nf uns => .ctor p.val np.val nf.val uns

/-- A kernel declaration as the row it is read from: the inverse of `declK` on its image. -/
def declV (d : Kernel.env.Decl) : RowView Nat where
  «name» := d.«name».val
  params := d.params.val.map (·.val)
  ty := d.ty.val
  kind := kindV d.kind
  unsafeFlag := d.unsafe_
  partialFlag := d.«partial»
  identity := d.identity.map identityV

theorem u32?_some {n : Nat} {x : U32} (h : u32? n = some x) : x.val = n := by
  unfold u32? at h
  split at h
  · cases h; rfl
  · cases h

theorem usize?_some {n : Nat} {x : Usize} (h : usize? n = some x) : x.val = n := by
  unfold usize? at h
  split at h
  · cases h; rfl
  · cases h

theorem u128?_some {n : Nat} {x : U128} (h : u128? n = some x) : x.val = n := by
  unfold u128? at h
  split at h
  · cases h; rfl
  · cases h

theorem vec?_some {α : Type} {xs : List α} {v : alloc.vec.Vec α} (h : vec? xs = some v) : v.val = xs := by
  unfold vec? at h
  split at h
  · cases h; simp [alloc.vec.Vec.from_val]
  · cases h

theorem mapM_u32?_some : ∀ {xs : List Nat} {ys : List U32}, xs.mapM u32? = some ys → ys.map (·.val) = xs
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    simp [u32?_some hy, mapM_u32?_some hys]

theorem u32Vec?_some {xs : List Nat} {v : alloc.vec.Vec U32} (h : u32Vec? xs = some v) : v.val.map (·.val) = xs := by
  unfold u32Vec? at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ys, hys, hv⟩ := h
  rw [vec?_some hv]
  exact mapM_u32?_some hys

theorem hintsK_some {h : Metalean.Export.Hints} {k : Kernel.env.Hints} (e : hintsK h = some k) : hintsV k = h := by
  cases h with
  | «opaque» => cases e; rfl
  | «abbrev» => cases e; rfl
  | regular n =>
    simp only [hintsK, Option.map_eq_some_iff] at e
    obtain ⟨x, hx, rfl⟩ := e
    simp [hintsV, u32?_some hx]

theorem rules_some : ∀ {rs : List (RuleView Nat)} {ks : List Kernel.env.Rule},
    rs.mapM (fun r => (u32? r.ctor).bind fun c => (usize? r.nfields).bind fun nf => (u32? r.rhs).bind fun rhs =>
      some ({ ctor := c, nfields := nf, rhs := rhs } : Kernel.env.Rule)) = some ks →
    ks.map (fun r => (⟨r.ctor.val, r.nfields.val, r.rhs.val⟩ : RuleView Nat)) = rs
  | [], ks, h => by simp at h; subst h; rfl
  | r :: rs, ks, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨k, ⟨c, hc, nf, hnf, rhs, hrhs, rfl⟩, ks', hks, rfl⟩ := h
    simp only [List.map_cons, u32?_some hc, usize?_some hnf, u32?_some hrhs, rules_some hks]

theorem kindK_some {r : KindView Nat} {k : Kernel.env.Kind} (e : kindK r = some k) : kindV k = r := by
  cases r <;>
    simp only [kindK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  case axiomRow => subst e; rfl
  case opaqueRow => subst e; rfl
  case quotient => subst e; rfl
  case definition =>
    obtain ⟨a, ha, b, hb, rfl⟩ := e
    simp only [kindV, u32?_some ha, hintsK_some hb]
  case former =>
    obtain ⟨a, ha, b, hb, c, hc, d, hd, f, hf, g, hg, i, hi, rfl⟩ := e
    simp only [kindV, usize?_some ha, usize?_some hb, u32Vec?_some hc, usize?_some hd, u32Vec?_some hf,
      u32?_some hg, u32?_some hi]
  case ctor =>
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := e
    simp only [kindV, u32?_some ha, usize?_some hb, usize?_some hc]
  case recursor =>
    obtain ⟨rs, hrs, a, ha, b, hb, c, hc, d, hd, v, hv, g, hg, rfl⟩ := e
    simp only [kindV, usize?_some ha, usize?_some hb, usize?_some hc, usize?_some hd, u32?_some hg, vec?_some hv,
      rules_some hrs]

theorem identityK_some {r : IdentityView Nat} {k : Kernel.env.Identity} (e : identityK r = some k) :
    identityV k = r := by
  cases r <;>
    simp only [identityK, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  case body =>
    obtain ⟨a, ha, rfl⟩ := e
    simp only [identityV, u32?_some ha]
  case theoremHash =>
    obtain ⟨a, ha, rfl⟩ := e
    simp only [identityV, u128?_some ha]
  case former =>
    obtain ⟨a, ha, b, hb, c, hc, d, hd, f, hf, rfl⟩ := e
    simp only [identityV, usize?_some ha, usize?_some hb, u32Vec?_some hc, u32Vec?_some hd, usize?_some hf]
  case ctor =>
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := e
    simp only [identityV, u32?_some ha, usize?_some hb, usize?_some hc]

/-- `declV` inverts `declK` on its image. -/
theorem declK_some {r : RowView Nat} {d : Kernel.env.Decl} (e : declK r = some d) : declV d = r := by
  obtain ⟨⟨nm, params, ty⟩, kind, unsafeFlag, partialFlag, identity⟩ := r
  unfold declK at e
  cases identity with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨_, rfl, a, ha, b, hb, c, hc, f, hf, rfl⟩ := e
    simp only [declV, u32?_some ha, u32Vec?_some hb, u32?_some hc, kindK_some hf, Option.map_none]
  | some i =>
    cases hj : identityK i with
    | none => simp [hj] at e
    | some j =>
      simp only [hj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, rfl, _, rfl, a, ha, b, hb, c, hc, f, hf, rfl⟩ := e
      simp only [declV, u32?_some ha, u32Vec?_some hb, u32?_some hc, kindK_some hf, Option.map_some,
        identityK_some hj]

/-- Two rows that denote the same declaration are equal. -/
theorem declK_injective {r r' : RowView Nat} {d : Kernel.env.Decl} (e : declK r = some d) (e' : declK r' = some d) :
    r = r' :=
  (declK_some e).symm.trans (declK_some e')

theorem find?_name_of_mem : ∀ {l : List (RowView Nat)} {x : RowView Nat}, l.Pairwise (·.name < ·.name) → x ∈ l →
    l.find? (·.name = x.name) = some x := by
  intro l x
  induction l with
  | nil => intro _ hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    intro hs hx
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.find?_cons_of_pos (decide_eq_true rfl)
    · have hne : a.name ≠ x.name := Nat.ne_of_lt (hs.1 x hx)
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hs.2 hx

/-- Two lists of rows with strictly increasing names and the same members are equal. -/
theorem rows_ext : ∀ {l l' : List (RowView Nat)}, l.Pairwise (·.name < ·.name) → l'.Pairwise (·.name < ·.name) →
    (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hm => absurd ((hm b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, hm => absurd ((hm a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: t, b :: u, hs, hs', hm => by
    rw [List.pairwise_cons] at hs hs'
    have hab : a = b := by
      rcases List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..)) with h | ha
      · exact h
      rcases List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..)) with h | hb
      · exact h.symm
      exact absurd (Nat.lt_trans (hs.1 b hb) (hs'.1 a ha)) (Nat.lt_irrefl _)
    subst hab
    have : t = u := rows_ext hs.2 hs'.2 fun x => by
      constructor
      · intro hx
        rcases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem _ hx)) with rfl | hu
        · exact absurd (hs.1 _ hx) (Nat.lt_irrefl _)
        · exact hu
      · intro hx
        rcases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem _ hx)) with rfl | ht
        · exact absurd (hs'.1 _ hx) (Nat.lt_irrefl _)
        · exact ht
    rw [this]

/-- `WriterRows` determines the rows a decode can return: two rows with strictly increasing declaration names (as
`IndexIntegrity` has them) whose declarations each have a 32-bit name and denote a kernel declaration are equal. -/
theorem writerRowsWith_unique {input : Kernel.parse.Input} {reg : Option RegistryProjection}
    {r r' : ImageRows} (h : WriterRowsWith input reg r)
    (h' : WriterRowsWith input reg r') (hs : r.decls.toList.Pairwise (·.name < ·.name))
    (hs' : r'.decls.toList.Pairwise (·.name < ·.name))
    (hk : ∀ row ∈ r.decls.toList, (u32? row.name).isSome ∧ (declK row).isSome)
    (hk' : ∀ row ∈ r'.decls.toList, (u32? row.name).isSome ∧ (declK row).isSome) : r = r' := by
  have lift : ∀ {α : Type} {a b : Array α}, a.toList.map some = b.toList.map some → a = b := fun e =>
    Array.ext' (List.map_injective_iff.mpr (fun _ _ h => Option.some.inj h) e)
  have hdecls : r.decls = r'.decls := by
    -- each row of one side is a row of the other, read through the lookup at its key
    have side : ∀ {r r' : ImageRows}, WriterRowsWith input reg r → WriterRowsWith input reg r' →
        r.decls.toList.Pairwise (·.name < ·.name) →
        (∀ row ∈ r.decls.toList, (u32? row.name).isSome ∧ (declK row).isSome) →
        ∀ x ∈ r.decls.toList, x ∈ r'.decls.toList := by
      intro r r' h h' hs hk x hx
      obtain ⟨hn, hd⟩ := hk x hx
      obtain ⟨k, hkx⟩ := Option.isSome_iff_exists.mp hn
      obtain ⟨d, hdx⟩ := Option.isSome_iff_exists.mp hd
      have hkv : k.val = x.name := u32?_some hkx
      have e := (h.decls k).symm.trans (h'.decls k)
      have hf : r.decls.find? (·.name = k.val) = some x := by
        rw [← Array.find?_toList, hkv]; exact find?_name_of_mem hs hx
      rw [hf] at e
      simp only [hdx] at e
      split at e
      · rename_i y hy
        split at e
        · rename_i d' hd'
          cases e
          rw [declK_injective hdx hd']
          rw [← Array.find?_toList] at hy
          exact List.mem_of_find?_eq_some hy
        · cases e
      · cases e
    exact Array.ext' (rows_ext hs hs' fun x => ⟨side h h' hs hk x, side h' h hs' hk' x⟩)
  cases r; cases r'
  simp only [ImageRows.mk.injEq]
  exact ⟨lift (h.keys.symm.trans h'.keys), lift (h.display.symm.trans h'.display),
    lift (h.levels.symm.trans h'.levels), lift (h.nodes.symm.trans h'.nodes), hdecls,
    h.count.trans h'.count.symm, h.registry.trans h'.registry.symm⟩

/-- `WriterRows` determines the rows a decode can return. -/
theorem writerRows_unique {input : Kernel.parse.Input} {r r' : ImageRows} (h : WriterRows input r)
    (h' : WriterRows input r') (hs : r.decls.toList.Pairwise (·.name < ·.name))
    (hs' : r'.decls.toList.Pairwise (·.name < ·.name))
    (hk : ∀ row ∈ r.decls.toList, (u32? row.name).isSome ∧ (declK row).isSome)
    (hk' : ∀ row ∈ r'.decls.toList, (u32? row.name).isSome ∧ (declK row).isSome) : r = r' :=
  writerRowsWith_unique h h' hs hs' hk hk'

end Leap.Image
