//! Lean 4.38 `Meta/StringLitProof`: kernel-cheap proofs about `String` and `ByteArray` literals.
use super::Elab;
use crate::core::Core;
use crate::expr::{E, Expr};
use num_bigint::BigUint;

impl<C: Core> Elab<C> {
    /// Lean 4.38's `mkLitNeProof`: builds a proof of `a ≠ b` from distinct byte sequences `ba` and `bb`
    /// using `sizeThm` when their lengths differ and `idxThm` at the first differing byte otherwise.
    fn mk_lit_ne_proof(&mut self, size_thm: &str, idx_thm: &str, a: Expr, b: Expr, ba: &[u8], bb: &[u8]) -> Expr {
        let h = self.eq_refl_false();
        if ba.len() != bb.len() {
            let thm = self.m.n(size_thm);
            let thm = self.m.st().cnst(thm, &[]);
            self.m.st().apps(thm, &[a, b, h])
        } else {
            let i = ba.iter().zip(bb).take_while(|(x, y)| x == y).count();
            let i = self.mk_raw_nat(BigUint::from(i));
            let thm = self.m.n(idx_thm);
            let thm = self.m.st().cnst(thm, &[]);
            self.m.st().apps(thm, &[a, b, i, h])
        }
    }

    /// Lean 4.38's `mkStringLitNeProof s₁ s₂`: proof of `s₁ ≠ s₂` for distinct string literals.
    pub(super) fn mk_string_lit_ne_proof(&mut self, s1: &str, s2: &str) -> Expr {
        let a = self.mk_str_lit(s1);
        let b = self.mk_str_lit(s2);
        self.mk_lit_ne_proof(
            "String.Internal.ne_of_toByteArray_size_beq_false",
            "String.Internal.ne_of_toByteArray_getAsNat!_beq_false",
            a,
            b,
            s1.as_bytes(),
            s2.as_bytes(),
        )
    }

    /// Lean 4.38's `mkByteArrayLitNeProof a b`: proof of `a ≠ b` for distinct byte array literals.
    pub(super) fn mk_byte_array_lit_ne_proof(&mut self, ba: &[u8], bb: &[u8]) -> Expr {
        let ia = self.m.st().ex.byte_arrays.intern(ba.to_vec().into_boxed_slice());
        let ib = self.m.st().ex.byte_arrays.intern(bb.to_vec().into_boxed_slice());
        let a = self.m.st().mk(E::ByteArray(ia));
        let b = self.m.st().mk(E::ByteArray(ib));
        self.mk_lit_ne_proof(
            "ByteArray.Internal.ne_of_size_beq_false",
            "ByteArray.Internal.ne_of_getAsNat!_beq_false",
            a,
            b,
            ba,
            bb,
        )
    }

    /// `Eq.refl false : false = false`.
    pub(super) fn eq_refl_false(&mut self) -> Expr {
        let bool_t = self.m.n("Bool");
        let bool_t = self.m.st().cnst(bool_t, &[]);
        let ff = self.m.n("Bool.false");
        let ff = self.m.st().cnst(ff, &[]);
        let refl = self.m.n("Eq.refl");
        let one = self.m.st().lv.one();
        let refl = self.m.st().cnst(refl, &[one]);
        self.m.st().apps(refl, &[bool_t, ff])
    }
}
