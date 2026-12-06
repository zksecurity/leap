module
public import Kernel.Types
@[expose] public section
open Aeneas Aeneas.Std
set_option linter.dupNamespace false

namespace KernelModel.Fx

/-- Little-endian interpretation of a byte sequence. -/
def littleEndian (bytes : List U8) : Nat :=
  bytes.foldr (fun b n => b.val + 256 * n) 0

/-- The x86-64 widening multiply and XOR compression used by rustc-hash 2.1.3. -/
def multiplyMix (x y : Nat) : Nat :=
  let full := x * y
  Nat.xor (full % 2 ^ 64) (full / 2 ^ 64)

/-- Compress the complete 16-byte blocks preceding the last byte. The suffix is mixed separately and may overlap the final complete block. -/
def bulk : Nat → List U8 → Nat → Nat → Nat × Nat
  | 0, _, s0, s1 => (s0, s1)
  | count + 1, bytes, s0, s1 =>
    let x := littleEndian (bytes.take 8)
    let y := littleEndian ((bytes.drop 8).take 8)
    bulk count (bytes.drop 16) s1
      (multiplyMix (Nat.xor s0 x) (Nat.xor 0xa4093822299f31d0 y))

/-- Byte compression for the pinned rustc-hash 2.1.3 x86-64 ABI. Short inputs use overlapping head/tail loads; long inputs use the crate's bulk loop and final suffix. -/
def hashBytes (bytes : List U8) : Nat :=
  let len := bytes.length
  let seed0 := 0x243f6a8885a308d3
  let seed1 := 0x13198a2e03707344
  let (s0, s1) :=
    if len ≤ 16 then
      if 8 ≤ len then
        (Nat.xor seed0 (littleEndian (bytes.take 8)),
         Nat.xor seed1 (littleEndian (bytes.drop (len - 8))))
      else if 4 ≤ len then
        (Nat.xor seed0 (littleEndian (bytes.take 4)),
         Nat.xor seed1 (littleEndian (bytes.drop (len - 4))))
      else if 0 < len then
        (Nat.xor seed0 (bytes[0]!.val),
         Nat.xor seed1 (bytes[len - 1]!.val * 256 + bytes[len / 2]!.val))
      else (seed0, seed1)
    else
      let (s0, s1) := bulk ((len - 1) / 16) bytes seed0 seed1
      let suffix := bytes.drop (len - 16)
      (Nat.xor s0 (littleEndian (suffix.take 8)),
       Nat.xor s1 (littleEndian (suffix.drop 8)))
  Nat.xor (multiplyMix s0 s1) len

/-- Accumulate one complete `Hasher::write` call. Write boundaries affect the result. -/
def write (state : Nat) (bytes : List U8) : Nat :=
  ((state + hashBytes bytes) * 0xf1357aea2e62a9c5) % 2 ^ 64

/-- Rotate the 64-bit accumulator left by the crate's 26-bit finalization rotation. -/
def finish (state : Nat) : U64 :=
  U64.ofNatCore (((state * 2 ^ 26) % 2 ^ 64 + state / 2 ^ 38) % 2 ^ 64)
    (by apply Nat.mod_lt; decide)

end KernelModel.Fx

/-- The numeric result of the pinned rustc-hash 2.1.3 byte-write transcript on x86-64. This definition specifies byte writes only; the imported Hasher dictionary erases the crate's primitive-write overrides. -/
def KernelModel.fxFinish (writes : List (List U8)) : U64 :=
  Fx.finish (writes.foldl Fx.write 0)

@[simp] theorem KernelModel.fxFinish_empty : fxFinish [] = 0#u64 := by decide
