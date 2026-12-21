import Lean

open Lean Elab Term

elab "rawBytes%" : term =>
  return .lit (.byteArrayVal ⟨#[0, 0x7f, 0x80, 0xff]⟩)

def rawBytes : ByteArray := rawBytes%
