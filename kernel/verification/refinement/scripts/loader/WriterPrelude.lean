private noncomputable def writerSeekProbe : core.io.seek.Seek Nat where
  seek' := fun count origin => match origin with
    | .Current offset => if offset ≠ 0#i64 then fail .panic else
        if count = 0 then ok (.Ok 23#u64, count + 1) else ok (.Err alloc.io.read.readExactEof, count + 1)
    | _ => fail .panic
  stream_position := fun _ => fail .panic

private def writerDefault : core.ops.function.FnOnce Unit Unit Nat where
  call_once := fun _ _ => ok 7

private def writerSuccessor : core.ops.function.FnOnce Unit Nat Nat where
  call_once := fun _ n => ok (n + 1)

local macro "writer_pair_le" : tactic => `(tactic|
  (simp only [Pair.Insts.CoreCmpPartialOrdPair.le, core.cmp.PartialOrdU64,
    core.cmp.impls.PartialOrdU64.partial_cmp, liftFun2, bind_ok]
   rfl))
