import Layered.Check.ModuleManifest
import Layered.Check.ModuleWriterFields

/-! # Independent decoding of the emitted section manifest -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Models (slice_index_val usize_wrapping_succ_val)
open Leap.EndStatement.ModuleWire

namespace Layered.Check.ModuleCodec

private abbrev Writer := parse.artifact.wire.Writer
private abbrev Import := alloc.sync.Arc parse.artifact.Installed

private theorem digest_output {before after : Writer} {raw : Array U8 32#usize}
    (call : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 before.bytes (Array.to_slice raw) =
      Result.ok after.bytes) :
    ∃ (digest : Digest) (bytes : WireBytes),
      digest.toArray = (raw.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      bytes.length = 32 ∧ writerBytes after = writerBytes before ++ bytes ∧
      ∀ tail, reads readDigest (bytes ++ tail) digest tail := by
  let bytes := raw.val.map (fun b => UInt8.ofNat b.val)
  have size : bytes.length = 32 := by simp [bytes, raw.property]
  let digest : Digest := ⟨bytes.toArray, by simpa using size⟩
  have wrote : writerBytes after = writerBytes before ++ bytes := by
    simp only [writerBytes, append_bytes call, List.map_append, Array.to_slice, Slice.from_val, bytes]
  refine ⟨digest, bytes, rfl, size, wrote, fun tail => ?_⟩
  have take : (bytes ++ tail).take 32 = bytes := by rw [← size, List.take_left]
  have drop : (bytes ++ tail).drop 32 = tail := by rw [← size, List.drop_left]
  simp [reads, readDigest, size, take, drop, digest]

private theorem text_output_width {before after : Writer} {moduleText : String}
    (field : FieldOutput before after readText moduleText) :
    ∃ bytes, writerBytes after = writerBytes before ++ bytes ∧
      4 ≤ bytes.length ∧ ∀ tail, reads readText (bytes ++ tail) moduleText tail := by
  obtain ⟨bytes, appended, read⟩ := field
  refine ⟨bytes, appended, ?_, read⟩
  by_contra short
  have empty := read ([] : List _)
  simp [reads, readText, readCount, readU32, takeBytes, Bind.bind, StateT.bind, short] at empty

private abbrev ImportsResult :=
  (core.result.Result Unit (error_ast.Error error.Diagnostic) × Writer) ⊕ Writer

private def ImportsOutputs (start : Writer) (entries : List Import) : ImportsResult → Prop
  | .inl (.Ok (), _) => False
  | .inl (.Err _, _) => True
  | .inr finish =>
    ∃ (bytes : WireBytes) (refs : List (String × Digest)),
      writerBytes finish = writerBytes start ++ bytes ∧
      36 * entries.length ≤ bytes.length ∧
      List.Forall₂ DirectRefAt entries refs ∧
      ∀ tail, reads (readMany entries.length readDependency) (bytes ++ tail) refs tail

private theorem write_imports_loop_fields (imports : Slice Import)
    (names : ∀ entry ∈ imports.val, ∃ moduleText,
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some moduleText) :
    ∀ start index result,
      parse.artifact.manifest.write_imports_loop imports start index = Result.ok result →
      ImportsOutputs start (imports.val.drop index.val) result := by
  partial_induct parse.artifact.manifest.write_imports_loop
  intro loop ih start index result call
  dsimp only at call
  split at call
  · obtain ⟨entry, atIndex, call⟩ := bind_eq_ok call
    simp only [lift, alloc.sync.Arc.as_ref, alloc.sync.Arc.deref, bind_ok] at call
    obtain ⟨bytes, asBytes, call⟩ := bind_eq_ok call
    simp only [core.str.Str.as_bytes] at asBytes
    cases Result.ok_injective asBytes
    obtain ⟨⟨status, middle⟩, wroteName, call⟩ := bind_eq_ok call
    cases status with
    | Err _ =>
      cases Result.ok_injective call
      trivial
    | Ok value =>
      cases value
      obtain ⟨blob, wroteDigest, call⟩ := bind_eq_ok call
      let next := index.wrapping_add 1#usize
      have ⟨within, entryAt⟩ := slice_index_val atIndex
      have head : imports.val.drop index.val = entry :: imports.val.drop next.val := by
        rw [usize_wrapping_succ_val index within imports.property, List.drop_eq_getElem_cons within, entryAt]
      have rest := ih { bytes := blob } next result call
      cases result with
      | inl stopped =>
        rcases stopped with ⟨status, _⟩
        cases status
        · exact rest.elim
        · trivial
      | inr finish =>
        obtain ⟨suffix, refs, appended, width, bindings, decoded⟩ := rest
        obtain ⟨moduleText, encoding⟩ := names entry (entryAt ▸ List.getElem_mem within)
        obtain ⟨textBytes, wroteText, textWidth, parsedText⟩ :=
          text_output_width (text_output wroteName encoding)
        obtain ⟨digest, digestBytes, digestAt, digestWidth, digestAppend, parsedDigest⟩ :=
          digest_output (after := { bytes := blob }) wroteDigest
        rw [head]
        refine ⟨textBytes ++ digestBytes ++ suffix, (moduleText, digest) :: refs,
          by simp only [appended, digestAppend, wroteText, List.append_assoc], ?_,
          .cons ⟨encoding, digestAt⟩ bindings, ?_⟩
        · simp only [List.length_cons, List.length_append]
          omega
        · intro tail
          have text := parsedText (digestBytes ++ (suffix ++ tail))
          have hash := parsedDigest (suffix ++ tail)
          have following := decoded tail
          simp only [reads] at text hash following
          have dependency : readDependency (textBytes ++ (digestBytes ++ (suffix ++ tail))) =
              some ((moduleText, digest), suffix ++ tail) := by
            simp only [readDependency, Bind.bind, StateT.bind, text, Option.bind_some, hash, Pure.pure, StateT.pure]
          simp only [reads, readMany, List.length_cons, Bind.bind, StateT.bind,
            List.append_assoc, dependency, Option.bind_some, Pure.pure, StateT.pure, following]
  · rename_i done
    cases Result.ok_injective call
    have past : imports.val.length ≤ index.val := by
      have order := le_of_not_gt done
      change (Slice.len imports).val ≤ index.val at order
      simpa only [Slice.len_val] using order
    rw [List.drop_eq_nil_of_le past]
    exact ⟨[], [], by simp, by simp, .nil, fun _ => rfl⟩

/-- The counted imports decode in the order of the writer's actual registry entries. -/
theorem write_imports_decoded {imports : Slice Import} {start finish : Writer}
    (names : ∀ entry ∈ imports.val, ∃ moduleText,
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some moduleText)
    (call : parse.artifact.manifest.write_imports start imports = Result.ok (.Ok (), finish)) :
    ∃ refs, List.Forall₂ DirectRefAt imports.val refs ∧
      FieldOutput start finish (readVec 36 readDependency) refs := by
  unfold parse.artifact.manifest.write_imports at call
  obtain ⟨⟨status, middle⟩, counted, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨result, iterated, call⟩ := bind_eq_ok call
    have output := write_imports_loop_fields imports names _ _ _ iterated
    simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at output
    cases result with
    | inl stopped =>
      cases Result.ok_injective call
      exact output.elim
    | inr ending =>
      cases Result.ok_injective call
      obtain ⟨bytes, refs, appended, enough, bindings, decoded⟩ := output
      refine ⟨refs, bindings, ?_⟩
      exact counted_output (field := fun n => readMany n readDependency) (by decide)
        counted (by simpa only [Slice.len_val, Nat.mul_comm] using enough) appended
        (by simpa only [Slice.len_val] using decoded)

private theorem magic_output {start finish : Writer}
    (call : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 start.bytes parse.artifact.wire.MAGIC =
      Result.ok finish.bytes) :
    FieldOutput start finish (takeBytes 19) "leap-kernel-section".toUTF8.data.toList := by
  have width : parse.artifact.wire.MAGIC.val.length = 19 := by
    rw [parse.artifact.wire.MAGIC]
    rfl
  have bytes : parse.artifact.wire.MAGIC.val.map (fun b => UInt8.ofNat b.val) =
      "leap-kernel-section".toUTF8.data.toList := by
    rw [parse.artifact.wire.MAGIC]
    decide
  simpa only [width, bytes] using raw_output call

private def manifestTagByte : parse.artifact.manifest.Provenance → U8
  | .Source => 0#u8
  | .StandIn => 1#u8
  | .StockBootstrap => 2#u8

private theorem manifest_tag_output {start finish : Writer}
    {tag : parse.artifact.manifest.Provenance}
    (written : start.byte (manifestTagByte tag) = Result.ok finish) :
    FieldOutput start finish readProvenance (provenanceView tag) := by
  obtain ⟨byte, appended, read⟩ := byte_output written
  exact ⟨byte, appended, fun tail => by
    have readAt := read tail
    simp only [reads] at readAt
    simp only [reads, readProvenance, Bind.bind, StateT.bind, readAt, Option.bind_some]
    cases tag <;> rfl⟩

/-- The actual manifest writer emits the independently readable prefix followed
by the sparse references in first-use order. -/
theorem write_manifest_decoded {start finish : Writer} {source : Str}
    {toolchain : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    {direct sparse : Slice Import} {moduleText : String}
    (sourceAt : Leap.EndStatement.strToUTF8? source = some moduleText)
    (names : ∀ entry ∈ direct.val ++ sparse.val, ∃ text,
      Leap.EndStatement.strToUTF8? (alloc.sync.Arc.as_ref (alloc.sync.Arc.as_ref entry).name) = some text)
    (call : parse.artifact.manifest.write start source toolchain tag direct sparse = Result.ok (.Ok (), finish)) :
    ∃ middle header references, header.name = moduleText ∧ header.tag = provenanceView tag ∧
      header.toolchain.toArray = (toolchain.val.map (fun b => UInt8.ofNat b.val)).toArray ∧
      List.Forall₂ DirectRefAt direct.val header.direct ∧
      List.Forall₂ DirectRefAt sparse.val references ∧
      FieldOutput start middle readManifestPrefix header ∧
      FieldOutput middle finish (readVec 36 readDependency) references := by
  unfold parse.artifact.manifest.write at call
  obtain ⟨magicEnd, magicAt, call⟩ := bind_eq_ok call
  obtain ⟨versionEnd, versionAt, call⟩ := bind_eq_ok call
  simp only [lift, bind_ok] at call
  obtain ⟨toolchainEnd, toolchainAt, call⟩ := bind_eq_ok call
  obtain ⟨byte, tagAt, call⟩ := bind_eq_ok call
  have tagByte : byte = manifestTagByte tag := by
    cases tag <;> exact (Result.ok_injective tagAt).symm
  subst byte
  obtain ⟨tagEnd, writeTag, call⟩ := bind_eq_ok call
  obtain ⟨nameBytes, nameAt, call⟩ := bind_eq_ok call
  simp only [core.str.Str.as_bytes] at nameAt
  cases Result.ok_injective nameAt
  obtain ⟨⟨status, nameEnd⟩, wroteName, call⟩ := bind_eq_ok call
  cases status with
  | Err _ => cases Result.ok_injective call
  | Ok _ =>
    obtain ⟨⟨parentStatus, directEnd⟩, wroteDirect, call⟩ := bind_eq_ok call
    cases parentStatus with
    | Err _ => cases Result.ok_injective call
    | Ok _ =>
      obtain ⟨parents, directBinding, directOutput⟩ :=
        write_imports_decoded (fun entry found => names entry (List.mem_append_left _ found)) wroteDirect
      obtain ⟨references, sparseBinding, sparseOutput⟩ :=
        write_imports_decoded (fun entry found => names entry (List.mem_append_right _ found)) call
      obtain ⟨digest, digestBytes, digestAt, _, digestAppend, digestRead⟩ :=
        digest_output (after := { bytes := toolchainEnd }) toolchainAt
      refine ⟨directEnd, ⟨digest, provenanceView tag, moduleText, parents, []⟩, references,
        rfl, rfl, digestAt, directBinding, sparseBinding, ?_, sparseOutput⟩
      unfold readManifestPrefix
      apply FieldOutput.bind (magic_output (finish := { bytes := magicEnd }) magicAt)
      simp only [guard, ↓reduceIte, pure_bind]
      have wireVersion : parse.artifact.wire.VERSION.val = 4 := by
        rw [parse.artifact.wire.VERSION]
        rfl
      have version : FieldOutput {bytes := magicEnd} versionEnd readU32 4 := by
        simpa only [wireVersion] using word_output versionAt
      apply FieldOutput.bind version
      simp only [↓reduceIte, pure_bind]
      apply FieldOutput.bind (show FieldOutput versionEnd { bytes := toolchainEnd } readDigest digest from
        ⟨digestBytes, digestAppend, digestRead⟩)
      apply FieldOutput.bind (manifest_tag_output writeTag)
      apply FieldOutput.bind (text_output wroteName sourceAt)
      apply FieldOutput.bind directOutput
      exact FieldOutput.pure _

end Layered.Check.ModuleCodec
