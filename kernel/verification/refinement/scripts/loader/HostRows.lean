namespace LoaderHostRows

theorem mappedClone (mapped : flat.mapped.Mapped) :
    flat.mapped.Mapped.Insts.CoreCloneClone.clone mapped = ok mapped := rfl
#check_case_reference LoaderHostRows.mappedClone flat.mapped.Mapped.Insts.CoreCloneClone.clone

theorem mappedRead (mapped : flat.mapped.Mapped) : flat.mapped.Mapped.read mapped = mapped.bytes := rfl
#check_case_reference LoaderHostRows.mappedRead flat.mapped.Mapped.read

theorem mappedNew (backing : alloc.sync.Arc (Dyn (fun t => core.convert.AsRef t (Slice U8)))) :
    flat.mapped.Mapped.new backing = ok ⟨(alloc.sync.Arc.deref backing).inst.as_ref (alloc.sync.Arc.deref backing).value⟩ := rfl
#check_case_reference LoaderHostRows.mappedNew flat.mapped.Mapped.new

theorem bad (message : Str) :
    flat.bad message = ok (flat.invalidDataError message) := rfl
#check_case_reference LoaderHostRows.bad flat.bad

theorem refused (message : Str) :
    snapshot.thaw.refused message = ok (snapshot.thaw.otherError message) := rfl
#check_case_reference LoaderHostRows.refused snapshot.thaw.refused

theorem sectionHash (bytes : Slice U8) :
    parse.artifact.io.section_hash bytes = ok (parse.artifact.io.blake3Digest bytes) := rfl
#check_case_reference LoaderHostRows.sectionHash parse.artifact.io.section_hash


theorem limitsNever :
    limits.NEVER = ok ⟨1, false⟩ := rfl
#check_case_reference LoaderHostRows.limitsNever limits.NEVER

theorem cancelTokenNever :
    limits.CancelToken.never = (do let f ← limits.NEVER; ok ⟨f⟩) := rfl
#check_case_reference LoaderHostRows.cancelTokenNever limits.CancelToken.never

theorem limitsDeclaringKey :
    limits.DECLARING = ok ⟨0⟩ := rfl
#check_case_reference LoaderHostRows.limitsDeclaringKey limits.DECLARING

theorem limitsDeclaring :
    limits.Limits.declaring = (do let k ← limits.DECLARING; std.thread.local.LocalKeyCell.get limits.DECLARING.limitsCopy k) := rfl
#check_case_reference LoaderHostRows.limitsDeclaring limits.Limits.declaring

theorem atomicU64New (v : U64) :
    core.sync.atomic.AtomicU64Align8U64.new v = ok ⟨0, v⟩ := rfl
#check_case_reference LoaderHostRows.atomicU64New core.sync.atomic.AtomicU64Align8U64.new

theorem openOptionsNew :
    std.fs.OpenOptions.new = ok ⟨false, false, false, false, false, false⟩ := rfl
#check_case_reference LoaderHostRows.openOptionsNew std.fs.OpenOptions.new

theorem openOptionsWrite (o : std.fs.OpenOptions) (b : Bool) :
    std.fs.OpenOptions.write o b = ok ({ o with writeFlag := b }, fun o' => o') := rfl
#check_case_reference LoaderHostRows.openOptionsWrite std.fs.OpenOptions.write

theorem openOptionsCreateNew (o : std.fs.OpenOptions) (b : Bool) :
    std.fs.OpenOptions.create_new o b = ok ({ o with createNewFlag := b }, fun o' => o') := rfl
#check_case_reference LoaderHostRows.openOptionsCreateNew std.fs.OpenOptions.create_new

theorem builderNew :
    std.thread.builder.Builder.new = ok ⟨none, none⟩ := rfl
#check_case_reference LoaderHostRows.builderNew std.thread.builder.Builder.new

theorem builderName (b : std.thread.builder.Builder) (n : String) :
    std.thread.builder.Builder.name b n = ok { b with threadName := some n } := rfl
#check_case_reference LoaderHostRows.builderName std.thread.builder.Builder.name

theorem builderStackSize (b : std.thread.builder.Builder) (n : Usize) :
    std.thread.builder.Builder.stack_size b n = ok { b with stackSize := some n } := rfl
#check_case_reference LoaderHostRows.builderStackSize std.thread.builder.Builder.stack_size

end LoaderHostRows
