//! Direct LLVM IR lowering of every `static inline` C function in Lean 4.37's `include/lean/lean.h`
//! that Lean `@[extern "..."]` declarations target (`#![forbid(unsafe_code)]`).
//!
//! All slow paths call `LEAN_EXPORT` symbols in stock `libleanrt.a`, with `zeroext`/`signext`
//! attributes matching C ABI on x86-64 and AArch64.
#![forbid(unsafe_code)]

use crate::exe::{ExeFun, MAX_SMALL_NAT, box_const};
use lean_rt::ir::Ty;
use lean_rt::layout;

const LEAN_LINEAR_MARK_MASK: u64 = 0x80;
const LEAN_MAX_CTOR_TAG: u64 = 243;
const LEAN_MAX_CTOR_NUM_OBJS: u64 = 255;
const LEAN_MAX_CTOR_SCALARS_SIZE: u64 = 1023;
const LEAN_MAX_SMALL_INT: i64 = i32::MAX as i64;
const LEAN_MIN_SMALL_INT: i64 = i32::MIN as i64;
const TAG_ARRAY: u8 = 246;
const TAG_SARRAY: u8 = 248;
const TAG_THUNK: u8 = 251;

/// Try to lower a `static inline` `lean.h` C function directly to LLVM IR.
///
/// `c_args` contains the non-`Void`, non-`Erased` arguments already evaluated to internal 64-bit
/// words (matching `EmitC.lean:644`), and `ret_ty` is the IR return type.
/// Returns `Some(val_i64)` if handled, or `None` if `c_sym` is an exported C symbol to call.
pub(crate) fn emit_lean_h_inline(
    f: &mut ExeFun<'_, '_>,
    c_sym: &str,
    c_args: &[String],
    _ret_ty: Ty,
) -> Option<String> {
    // 1. Bool -> fixed-width integer conversions (`lean.h:2237-2246`).
    // In internal 64-bit word representation, Bool is already 0 or 1 zero-extended to i64.
    if matches!(
        c_sym,
        "lean_bool_to_uint8"
            | "lean_bool_to_uint16"
            | "lean_bool_to_uint32"
            | "lean_bool_to_uint64"
            | "lean_bool_to_usize"
            | "lean_bool_to_int8"
            | "lean_bool_to_int16"
            | "lean_bool_to_int32"
            | "lean_bool_to_int64"
            | "lean_bool_to_isize"
    ) {
        return Some(c_args[0].clone());
    }

    // 2. Unsigned fixed-width integers (`lean.h:2249-2476`).
    if let Some(res) = emit_uint_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 3. Signed fixed-width integers (`lean.h:2498-3204`).
    if let Some(res) = emit_int_fixed_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 4. Float & Float32 primitives (`lean.h:3383-3715`).
    if let Some(res) = emit_float_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 5. Nat primitives (`lean.h:1686-1919`).
    if let Some(res) = emit_nat_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 6. Int primitives (`lean.h:1921-2232`).
    if let Some(res) = emit_int_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 7. Array, ScalarArray, ByteArray, FloatArray (`lean.h:1032-1428`).
    if let Some(res) = emit_array_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 8. Strings (`lean.h:1430-1575`).
    if let Some(res) = emit_string_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 9. Thunks & Tasks (`lean.h:1576-1642`).
    if let Some(res) = emit_thunk_task_inline(f, c_sym, c_args) {
        return Some(res);
    }

    // 10. Misc header inlines (`lean.h:768-805, 3300-3803`).
    emit_misc_inline(f, c_sym, c_args)
}

fn width_mask(bits: u8) -> u64 {
    if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 }
}

fn mask_bits(f: &mut ExeFun<'_, '_>, v: &str, bits: u8) -> String {
    if bits == 64 {
        v.to_owned()
    } else {
        let r = f.t();
        f.line(&format!("{r} = and i64 {v}, {}", width_mask(bits)));
        r
    }
}

fn sext_to_i64(f: &mut ExeFun<'_, '_>, v: &str, bits: u8) -> String {
    if bits == 64 {
        v.to_owned()
    } else {
        let tr = f.t();
        f.line(&format!("{tr} = trunc i64 {v} to i{bits}"));
        let sx = f.t();
        f.line(&format!("{sx} = sext i{bits} {tr} to i64"));
        sx
    }
}

fn box_nat_u64(f: &mut ExeFun<'_, '_>, n: &str, big_fn: &str) -> String {
    let fits = f.t();
    f.line(&format!("{fits} = icmp ule i64 {n}, {MAX_SMALL_NAT}"));
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {fits}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    let vf = f.bx(n);
    let fast_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    f.declare_c(big_fn, &format!("declare ptr @{big_fn}(i64)"));
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @{big_fn}(i64 {n})"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((&vf, &fast_end), (&vr, &slow_end))
}

fn int64_to_lean_int(f: &mut ExeFun<'_, '_>, s: &str) -> String {
    let ge = f.t();
    f.line(&format!("{ge} = icmp sge i64 {s}, {LEAN_MIN_SMALL_INT}"));
    let le = f.t();
    f.line(&format!("{le} = icmp sle i64 {s}, {LEAN_MAX_SMALL_INT}"));
    let ok = f.t();
    f.line(&format!("{ok} = and i1 {ge}, {le}"));
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {ok}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    let lo32 = f.t();
    f.line(&format!("{lo32} = and i64 {s}, 4294967295"));
    let vf = f.bx(&lo32);
    let fast_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    f.declare_c("lean_big_int64_to_int", "declare ptr @lean_big_int64_to_int(i64)");
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @lean_big_int64_to_int(i64 {s})"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((&vf, &fast_end), (&vr, &slow_end))
}

fn scalar_to_int64(f: &mut ExeFun<'_, '_>, a: &str) -> String {
    let u = f.unbx(a);
    let t32 = f.t();
    f.line(&format!("{t32} = trunc i64 {u} to i32"));
    let s64 = f.t();
    f.line(&format!("{s64} = sext i32 {t32} to i64"));
    s64
}

fn emit_uint_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let (bits, big_of_nat, big_to_nat, rest) = if let Some(r) = c_sym.strip_prefix("lean_uint8_") {
        (8u8, "lean_uint8_of_big_nat", "lean_big_usize_to_nat", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_uint16_") {
        (16u8, "lean_uint16_of_big_nat", "lean_big_usize_to_nat", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_uint32_") {
        (32u8, "lean_uint32_of_big_nat", "lean_big_usize_to_nat", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_uint64_") {
        (64u8, "lean_uint64_of_big_nat", "lean_big_uint64_to_nat", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_usize_") {
        (64u8, "lean_usize_of_big_nat", "lean_big_usize_to_nat", r)
    } else {
        return None;
    };

    let ret_decl_ty = match bits {
        8 => "zeroext i8",
        16 => "zeroext i16",
        32 => "i32",
        _ => "i64",
    };

    let res = match rest {
        "of_nat" | "of_nat_mk" => {
            let a = &vs[0];
            let sc = f.is_scalar(a);
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let u = f.unbx(a);
            let vf = mask_bits(f, &u, bits);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c(big_of_nat, &format!("declare {ret_decl_ty} @{big_of_nat}(ptr)"));
            let raw = f.t();
            f.line(&format!("{raw} = call {ret_decl_ty} @{big_of_nat}(ptr {a})"));
            let vr = if bits < 64 {
                let z = f.t();
                f.line(&format!("{z} = zext i{bits} {raw} to i64"));
                z
            } else {
                raw
            };
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let out = f.phi((&vf, &fast_end), (&vr, &slow_end));
            if rest == "of_nat_mk" {
                f.dec_obj(a);
            }
            out
        }
        "to_nat" => {
            if bits < 64 {
                f.bx(&vs[0])
            } else {
                box_nat_u64(f, &vs[0], big_to_nat)
            }
        }
        "add" => {
            let r = f.t();
            f.line(&format!("{r} = add i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "sub" => {
            let r = f.t();
            f.line(&format!("{r} = sub i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "mul" => {
            let r = f.t();
            f.line(&format!("{r} = mul i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "mul_hi" if bits == 64 => {
            let (a128, b128, p, hi, r) = (f.t(), f.t(), f.t(), f.t(), f.t());
            f.line(&format!("{a128} = zext i64 {} to i128", vs[0]));
            f.line(&format!("{b128} = zext i64 {} to i128", vs[1]));
            f.line(&format!("{p} = mul nuw i128 {a128}, {b128}"));
            f.line(&format!("{hi} = lshr i128 {p}, 64"));
            f.line(&format!("{r} = trunc i128 {hi} to i64"));
            r
        }
        "div_wide" if bits == 64 => {
            let (hi, lo, d) = (&vs[0], &vs[1], &vs[2]);
            let is_z = f.t();
            f.line(&format!("{is_z} = icmp eq i64 {d}, 0"));
            let (l_z, l_nz, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_z}, label %{l_z}, label %{l_nz}"));
            f.begin(&l_z);
            f.line(&format!("br label %{done}"));
            f.begin(&l_nz);
            let (hi128, sh, lo128, num, d128, q128, q64) = (f.t(), f.t(), f.t(), f.t(), f.t(), f.t(), f.t());
            f.line(&format!("{hi128} = zext i64 {hi} to i128"));
            f.line(&format!("{sh} = shl nuw i128 {hi128}, 64"));
            f.line(&format!("{lo128} = zext i64 {lo} to i128"));
            f.line(&format!("{num} = or disjoint i128 {sh}, {lo128}"));
            f.line(&format!("{d128} = zext i64 {d} to i128"));
            f.line(&format!("{q128} = udiv i128 {num}, {d128}"));
            f.line(&format!("{q64} = trunc i128 {q128} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi(("0", &l_z), (&q64, &l_nz))
        }
        "mul_mod" if bits == 64 => {
            let (a, b, m) = (&vs[0], &vs[1], &vs[2]);
            let is_m0 = f.t();
            f.line(&format!("{is_m0} = icmp eq i64 {m}, 0"));
            let (l_m0, l_nz, l_m1, l_div, done) = (f.l(), f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_m0}, label %{l_m0}, label %{l_nz}"));
            f.begin(&l_m0);
            let v0 = f.t();
            f.line(&format!("{v0} = mul i64 {a}, {b}"));
            f.line(&format!("br label %{done}"));
            f.begin(&l_nz);
            let is_m1 = f.t();
            f.line(&format!("{is_m1} = icmp eq i64 {m}, 1"));
            f.line(&format!("br i1 {is_m1}, label %{l_m1}, label %{l_div}"));
            f.begin(&l_m1);
            f.line(&format!("br label %{done}"));
            f.begin(&l_div);
            let a128 = f.t();
            f.line(&format!("{a128} = zext i64 {a} to i128"));
            let b128 = f.t();
            f.line(&format!("{b128} = zext i64 {b} to i128"));
            let m128 = f.t();
            f.line(&format!("{m128} = zext i64 {m} to i128"));
            let p128 = f.t();
            f.line(&format!("{p128} = mul i128 {a128}, {b128}"));
            let r128 = f.t();
            f.line(&format!("{r128} = urem i128 {p128}, {m128}"));
            let vd = f.t();
            f.line(&format!("{vd} = trunc i128 {r128} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let r = f.t();
            f.line(&format!("{r} = phi i64 [ {v0}, %{l_m0} ], [ 0, %{l_m1} ], [ {vd}, %{l_div} ]"));
            r
        }
        "div" => {
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {}, 0", vs[1]));
            let (z_lbl, nz_lbl, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let q = f.t();
            f.line(&format!("{q} = udiv i64 {}, {}", vs[0], vs[1]));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi(("0", &z_lbl), (&q, &nz_lbl))
        }
        "mod" => {
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {}, 0", vs[1]));
            let (z_lbl, nz_lbl, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let r = f.t();
            f.line(&format!("{r} = urem i64 {}, {}", vs[0], vs[1]));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vs[0], &z_lbl), (&r, &nz_lbl))
        }
        "land" => {
            let r = f.t();
            f.line(&format!("{r} = and i64 {}, {}", vs[0], vs[1]));
            r
        }
        "lor" => {
            let r = f.t();
            f.line(&format!("{r} = or i64 {}, {}", vs[0], vs[1]));
            r
        }
        "xor" => {
            let r = f.t();
            f.line(&format!("{r} = xor i64 {}, {}", vs[0], vs[1]));
            r
        }
        "shift_left" => {
            let m = f.t();
            f.line(&format!("{m} = and i64 {}, {}", vs[1], (bits as u64) - 1));
            let r = f.t();
            f.line(&format!("{r} = shl i64 {}, {m}", vs[0]));
            mask_bits(f, &r, bits)
        }
        "shift_right" => {
            let m = f.t();
            f.line(&format!("{m} = and i64 {}, {}", vs[1], (bits as u64) - 1));
            let r = f.t();
            f.line(&format!("{r} = lshr i64 {}, {m}", vs[0]));
            r
        }
        "complement" => {
            let r = f.t();
            f.line(&format!("{r} = xor i64 {}, -1", vs[0]));
            mask_bits(f, &r, bits)
        }
        "neg" => {
            let r = f.t();
            f.line(&format!("{r} = sub i64 0, {}", vs[0]));
            mask_bits(f, &r, bits)
        }
        "log2" => {
            f.declare_c("llvm.ctlz.i64", "declare i64 @llvm.ctlz.i64(i64, i1 immarg) nounwind");
            let ge2 = f.t();
            f.line(&format!("{ge2} = icmp uge i64 {}, 2", vs[0]));
            let lz = f.t();
            f.line(&format!("{lz} = call i64 @llvm.ctlz.i64(i64 {}, i1 false)", vs[0]));
            let bit = f.t();
            f.line(&format!("{bit} = sub i64 63, {lz}"));
            let r = f.t();
            f.line(&format!("{r} = select i1 {ge2}, i64 {bit}, i64 0"));
            r
        }
        "dec_eq" => {
            let c = f.t();
            f.line(&format!("{c} = icmp eq i64 {}, {}", vs[0], vs[1]));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "dec_lt" => {
            let c = f.t();
            f.line(&format!("{c} = icmp ult i64 {}, {}", vs[0], vs[1]));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "dec_le" => {
            let c = f.t();
            f.line(&format!("{c} = icmp ule i64 {}, {}", vs[0], vs[1]));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "mix_hash" if bits == 64 => {
            let m: i64 = -4132994306676758123i64; // 0xc6a4a7935bd1e995u64 as i64
            let k1 = f.t();
            f.line(&format!("{k1} = mul i64 {}, {m}", vs[1]));
            let kr = f.t();
            f.line(&format!("{kr} = lshr i64 {k1}, 47"));
            let k2 = f.t();
            f.line(&format!("{k2} = xor i64 {k1}, {kr}"));
            let k3 = f.t();
            f.line(&format!("{k3} = xor i64 {k2}, {m}"));
            let h1 = f.t();
            f.line(&format!("{h1} = xor i64 {}, {k3}", vs[0]));
            let h2 = f.t();
            f.line(&format!("{h2} = mul i64 {h1}, {m}"));
            h2
        }
        "mix_hash" if bits == 32 => {
            let h0 = f.t();
            f.line(&format!("{h0} = trunc i64 {} to i32", vs[0]));
            let k0 = f.t();
            f.line(&format!("{k0} = trunc i64 {} to i32", vs[1]));
            let k1 = f.t();
            f.line(&format!("{k1} = mul i32 {k0}, -862048943")); // 0xcc9e2d51
            let kr = f.t();
            f.line(&format!("{kr} = lshr i32 {k1}, 15"));
            let k2 = f.t();
            f.line(&format!("{k2} = xor i32 {k1}, {kr}"));
            let k3 = f.t();
            f.line(&format!("{k3} = mul i32 {k2}, 461845907")); // 0x1b873593
            let h1 = f.t();
            f.line(&format!("{h1} = xor i32 {h0}, {k3}"));
            let hl = f.t();
            f.line(&format!("{hl} = shl i32 {h1}, 13"));
            let hr = f.t();
            f.line(&format!("{hr} = lshr i32 {h1}, 19"));
            let h2 = f.t();
            f.line(&format!("{h2} = or i32 {hl}, {hr}"));
            let h3 = f.t();
            f.line(&format!("{h3} = mul i32 {h2}, 5"));
            let h4 = f.t();
            f.line(&format!("{h4} = add i32 {h3}, -430675100")); // 0xe6546b64
            let r = f.t();
            f.line(&format!("{r} = zext i32 {h4} to i64"));
            r
        }
        "to_uint8" => mask_bits(f, &vs[0], 8),
        "to_uint16" => mask_bits(f, &vs[0], 16),
        "to_uint32" => mask_bits(f, &vs[0], 32),
        "to_uint64" | "to_usize" => vs[0].clone(),
        "to_float" => {
            let d = f.t();
            f.line(&format!("{d} = uitofp i64 {} to double", vs[0]));
            let r = f.t();
            f.line(&format!("{r} = bitcast double {d} to i64"));
            r
        }
        "to_float32" => {
            let fl = f.t();
            f.line(&format!("{fl} = uitofp i64 {} to float", vs[0]));
            let i32v = f.t();
            f.line(&format!("{i32v} = bitcast float {fl} to i32"));
            let r = f.t();
            f.line(&format!("{r} = zext i32 {i32v} to i64"));
            r
        }
        _ => return None,
    };
    Some(res)
}

fn emit_int_fixed_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let (bits, big_of_int, rest) = if let Some(r) = c_sym.strip_prefix("lean_int8_") {
        (8u8, "lean_int8_of_big_int", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_int16_") {
        (16u8, "lean_int16_of_big_int", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_int32_") {
        (32u8, "lean_int32_of_big_int", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_int64_") {
        (64u8, "lean_int64_of_big_int", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_isize_") {
        (64u8, "lean_isize_of_big_int", r)
    } else {
        return None;
    };

    let ret_decl_ty = match bits {
        8 => "signext i8",
        16 => "signext i16",
        32 => "i32",
        _ => "i64",
    };

    let res = match rest {
        "of_int" | "of_nat" => {
            let a = &vs[0];
            let sc = f.is_scalar(a);
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let u = if rest == "of_int" {
                scalar_to_int64(f, a)
            } else {
                f.unbx(a)
            };
            let vf = mask_bits(f, &u, bits);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c(big_of_int, &format!("declare {ret_decl_ty} @{big_of_int}(ptr)"));
            let raw = f.t();
            f.line(&format!("{raw} = call {ret_decl_ty} @{big_of_int}(ptr {a})"));
            let vr = if bits < 64 {
                let z = f.t();
                f.line(&format!("{z} = zext i{bits} {raw} to i64"));
                z
            } else {
                raw
            };
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vf, &fast_end), (&vr, &slow_end))
        }
        "to_int" | "to_int_sint" => {
            let s = sext_to_i64(f, &vs[0], bits);
            if bits <= 32 {
                let lo32 = f.t();
                f.line(&format!("{lo32} = and i64 {s}, 4294967295"));
                f.bx(&lo32)
            } else {
                int64_to_lean_int(f, &s)
            }
        }
        "neg" => {
            let r = f.t();
            f.line(&format!("{r} = sub i64 0, {}", vs[0]));
            mask_bits(f, &r, bits)
        }
        "add" => {
            let r = f.t();
            f.line(&format!("{r} = add i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "sub" => {
            let r = f.t();
            f.line(&format!("{r} = sub i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "mul" => {
            let r = f.t();
            f.line(&format!("{r} = mul i64 {}, {}", vs[0], vs[1]));
            mask_bits(f, &r, bits)
        }
        "div" | "mod" => {
            let sa = sext_to_i64(f, &vs[0], bits);
            let sb = sext_to_i64(f, &vs[1], bits);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {sb}, 0"));
            let (z_lbl, nz_lbl, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            let zval = if rest == "div" { "0".to_owned() } else { vs[0].clone() };
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let out_nz = if bits == 64 {
                let is_min = f.t();
                f.line(&format!("{is_min} = icmp eq i64 {sa}, {}", i64::MIN));
                let is_m1 = f.t();
                f.line(&format!("{is_m1} = icmp eq i64 {sb}, -1"));
                let ov = f.t();
                f.line(&format!("{ov} = and i1 {is_min}, {is_m1}"));
                let (ov_lbl, ok_lbl) = (f.l(), f.l());
                f.line(&format!("br i1 {ov}, label %{ov_lbl}, label %{ok_lbl}, !prof !0"));
                f.begin(&ov_lbl);
                let ov_val = if rest == "div" { i64::MIN.to_string() } else { "0".to_owned() };
                f.line(&format!("br label %{done}"));
                f.begin(&ok_lbl);
                let op = if rest == "div" { "sdiv" } else { "srem" };
                let q = f.t();
                f.line(&format!("{q} = {op} i64 {sa}, {sb}"));
                f.line(&format!("br label %{done}"));
                f.begin(&done);
                let r = f.t();
                f.line(&format!("{r} = phi i64 [ {zval}, %{z_lbl} ], [ {ov_val}, %{ov_lbl} ], [ {q}, %{ok_lbl} ]"));
                return Some(r);
            } else {
                let op = if rest == "div" { "sdiv" } else { "srem" };
                let q = f.t();
                f.line(&format!("{q} = {op} i64 {sa}, {sb}"));
                mask_bits(f, &q, bits)
            };
            let nz_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&zval, &z_lbl), (&out_nz, &nz_end))
        }
        "land" => {
            let r = f.t();
            f.line(&format!("{r} = and i64 {}, {}", vs[0], vs[1]));
            r
        }
        "lor" => {
            let r = f.t();
            f.line(&format!("{r} = or i64 {}, {}", vs[0], vs[1]));
            r
        }
        "xor" => {
            let r = f.t();
            f.line(&format!("{r} = xor i64 {}, {}", vs[0], vs[1]));
            r
        }
        "shift_left" => {
            // `((a2 % bits) + bits) % bits` equals `a2 & (bits - 1)` for power-of-2 widths.
            let m = f.t();
            f.line(&format!("{m} = and i64 {}, {}", vs[1], (bits as u64) - 1));
            let r = f.t();
            f.line(&format!("{r} = shl i64 {}, {m}", vs[0]));
            mask_bits(f, &r, bits)
        }
        "shift_right" => {
            let sa = sext_to_i64(f, &vs[0], bits);
            let m = f.t();
            f.line(&format!("{m} = and i64 {}, {}", vs[1], (bits as u64) - 1));
            let r = f.t();
            f.line(&format!("{r} = ashr i64 {sa}, {m}"));
            mask_bits(f, &r, bits)
        }
        "complement" => {
            let r = f.t();
            f.line(&format!("{r} = xor i64 {}, -1", vs[0]));
            mask_bits(f, &r, bits)
        }
        "abs" => {
            let sa = sext_to_i64(f, &vs[0], bits);
            let neg = f.t();
            f.line(&format!("{neg} = icmp slt i64 {sa}, 0"));
            let m = f.t();
            f.line(&format!("{m} = sub i64 0, {}", vs[0]));
            let sel = f.t();
            f.line(&format!("{sel} = select i1 {neg}, i64 {m}, i64 {}", vs[0]));
            mask_bits(f, &sel, bits)
        }
        "dec_eq" => {
            let c = f.t();
            f.line(&format!("{c} = icmp eq i64 {}, {}", vs[0], vs[1]));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "dec_lt" => {
            let sa = sext_to_i64(f, &vs[0], bits);
            let sb = sext_to_i64(f, &vs[1], bits);
            let c = f.t();
            f.line(&format!("{c} = icmp slt i64 {sa}, {sb}"));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "dec_le" => {
            let sa = sext_to_i64(f, &vs[0], bits);
            let sb = sext_to_i64(f, &vs[1], bits);
            let c = f.t();
            f.line(&format!("{c} = icmp sle i64 {sa}, {sb}"));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "to_int8" => {
            let s = sext_to_i64(f, &vs[0], bits);
            mask_bits(f, &s, 8)
        }
        "to_int16" => {
            let s = sext_to_i64(f, &vs[0], bits);
            mask_bits(f, &s, 16)
        }
        "to_int32" => {
            let s = sext_to_i64(f, &vs[0], bits);
            mask_bits(f, &s, 32)
        }
        "to_int64" | "to_isize" => sext_to_i64(f, &vs[0], bits),
        "to_float" => {
            let s = sext_to_i64(f, &vs[0], bits);
            let d = f.t();
            f.line(&format!("{d} = sitofp i64 {s} to double"));
            let r = f.t();
            f.line(&format!("{r} = bitcast double {d} to i64"));
            r
        }
        "to_float32" => {
            let s = sext_to_i64(f, &vs[0], bits);
            let fl = f.t();
            f.line(&format!("{fl} = sitofp i64 {s} to float"));
            let i32v = f.t();
            f.line(&format!("{i32v} = bitcast float {fl} to i32"));
            let r = f.t();
            f.line(&format!("{r} = zext i32 {i32v} to i64"));
            r
        }
        _ => return None,
    };
    Some(res)
}

fn word_to_fp(f: &mut ExeFun<'_, '_>, v: &str, f32_mode: bool) -> String {
    if f32_mode {
        let t32 = f.t();
        f.line(&format!("{t32} = trunc i64 {v} to i32"));
        let fl = f.t();
        f.line(&format!("{fl} = bitcast i32 {t32} to float"));
        fl
    } else {
        let d = f.t();
        f.line(&format!("{d} = bitcast i64 {v} to double"));
        d
    }
}

fn fp_to_word(f: &mut ExeFun<'_, '_>, v: &str, f32_mode: bool) -> String {
    if f32_mode {
        let i32v = f.t();
        f.line(&format!("{i32v} = bitcast float {v} to i32"));
        let z = f.t();
        f.line(&format!("{z} = zext i32 {i32v} to i64"));
        z
    } else {
        let r = f.t();
        f.line(&format!("{r} = bitcast double {v} to i64"));
        r
    }
}

fn emit_float_to_uint(f: &mut ExeFun<'_, '_>, v: &str, f32_mode: bool, bits: u8) -> String {
    // Match `lean.h:3392-3409, 3552-3569` by widening float32 to double so the exact double bounds
    // (`0. <= a ? (a < 2^bits ? (uintN_t)a : UINTN_MAX) : 0`) apply identically.
    let fp = word_to_fp(f, v, f32_mode);
    let d = if f32_mode {
        let e = f.t();
        f.line(&format!("{e} = fpext float {fp} to double"));
        e
    } else {
        fp
    };
    let (hi_hex, umax): (&str, u64) = match bits {
        8 => ("0x4070000000000000", u8::MAX as u64),    // 256.0
        16 => ("0x40F0000000000000", u16::MAX as u64),  // 65536.0
        32 => ("0x41F0000000000000", u32::MAX as u64),  // 4294967296.0
        _ => ("0x43F0000000000000", u64::MAX),          // 18446744073709551616.0
    };
    let ge0 = f.t();
    f.line(&format!("{ge0} = fcmp ole double 0.0, {d}"));
    let (l_nonneg, l_neg, l_fit, l_hi, done) = (f.l(), f.l(), f.l(), f.l(), f.l());
    f.line(&format!("br i1 {ge0}, label %{l_nonneg}, label %{l_neg}"));
    f.begin(&l_neg);
    f.line(&format!("br label %{done}"));
    f.begin(&l_nonneg);
    let lt_hi = f.t();
    f.line(&format!("{lt_hi} = fcmp olt double {d}, {hi_hex}"));
    f.line(&format!("br i1 {lt_hi}, label %{l_fit}, label %{l_hi}"));
    f.begin(&l_fit);
    let raw = f.t();
    f.line(&format!("{raw} = fptoui double {d} to i64"));
    let vf = mask_bits(f, &raw, bits);
    let fit_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&l_hi);
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    let r = f.t();
    f.line(&format!(
        "{r} = phi i64 [ 0, %{l_neg} ], [ {vf}, %{fit_end} ], [ {}, %{l_hi} ]",
        umax as i64
    ));
    r
}

fn emit_float_to_int(f: &mut ExeFun<'_, '_>, v: &str, f32_mode: bool, bits: u8) -> String {
    // Match `lean.h:3410-3442, 3570-3602`.
    let fp = word_to_fp(f, v, f32_mode);
    let d = if f32_mode {
        let e = f.t();
        f.line(&format!("{e} = fpext float {fp} to double"));
        e
    } else {
        fp
    };
    let (lo_hex, hi_hex, imin, imax): (&str, &str, i64, i64) = match bits {
        8 => ("0xC060200000000000", "0x4060000000000000", i8::MIN as i64, i8::MAX as i64),       // -129.0, 128.0
        16 => ("0xC0E0002000000000", "0x40E0000000000000", i16::MIN as i64, i16::MAX as i64),    // -32769.0, 32768.0
        32 => ("0xC1E0000000200000", "0x41E0000000000000", i32::MIN as i64, i32::MAX as i64),    // -2147483649.0, 2147483648.0
        _ => ("0xC3E0000000000000", "0x43E0000000000000", i64::MIN, i64::MAX),                   // -9223372036854775808.0 (exact in double), 9223372036854775808.0
    };
    let is_nan = f.t();
    f.line(&format!("{is_nan} = fcmp uno double {d}, {d}"));
    let (l_nan, l_num, l_gt_lo, l_lo, l_fit, l_hi, done) =
        (f.l(), f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
    f.line(&format!("br i1 {is_nan}, label %{l_nan}, label %{l_num}"));
    f.begin(&l_nan);
    f.line(&format!("br label %{done}"));
    f.begin(&l_num);
    let gt_lo = f.t();
    if bits == 64 {
        // `-9223372036854775809.` rounds to `-2^63` in IEEE 754 double, so `-2^63 < d` excludes -2^63
        // which then returns `INT64_MIN` via `l_lo` (same result either way!).
        f.line(&format!("{gt_lo} = fcmp ogt double {d}, {lo_hex}"));
    } else {
        f.line(&format!("{gt_lo} = fcmp ogt double {d}, {lo_hex}"));
    }
    f.line(&format!("br i1 {gt_lo}, label %{l_gt_lo}, label %{l_lo}"));
    f.begin(&l_lo);
    f.line(&format!("br label %{done}"));
    f.begin(&l_gt_lo);
    let lt_hi = f.t();
    f.line(&format!("{lt_hi} = fcmp olt double {d}, {hi_hex}"));
    f.line(&format!("br i1 {lt_hi}, label %{l_fit}, label %{l_hi}"));
    f.begin(&l_fit);
    let raw = f.t();
    f.line(&format!("{raw} = fptosi double {d} to i64"));
    let vf = mask_bits(f, &raw, bits);
    let fit_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&l_hi);
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    let min_bits = (imin as u64) & width_mask(bits);
    let max_bits = (imax as u64) & width_mask(bits);
    let r = f.t();
    f.line(&format!(
        "{r} = phi i64 [ 0, %{l_nan} ], [ {}, %{l_lo} ], [ {vf}, %{fit_end} ], [ {}, %{l_hi} ]",
        min_bits as i64, max_bits as i64
    ));
    r
}

fn emit_float_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let (f32_mode, fp_ty, rest) = if let Some(r) = c_sym.strip_prefix("lean_float32_") {
        (true, "float", r)
    } else if let Some(r) = c_sym.strip_prefix("lean_float_") {
        (false, "double", r)
    } else {
        return None;
    };
    let sfx = if f32_mode { "f32" } else { "f64" };
    let res = match rest {
        "add" | "sub" | "mul" | "div" => {
            let op = match rest {
                "add" => "fadd",
                "sub" => "fsub",
                "mul" => "fmul",
                _ => "fdiv",
            };
            let a = word_to_fp(f, &vs[0], f32_mode);
            let b = word_to_fp(f, &vs[1], f32_mode);
            let r = f.t();
            f.line(&format!("{r} = {op} {fp_ty} {a}, {b}"));
            fp_to_word(f, &r, f32_mode)
        }
        "negate" => {
            let a = word_to_fp(f, &vs[0], f32_mode);
            let r = f.t();
            f.line(&format!("{r} = fneg {fp_ty} {a}"));
            fp_to_word(f, &r, f32_mode)
        }
        "beq" | "decLt" | "decLe" => {
            let pred = match rest {
                "beq" => "oeq",
                "decLt" => "olt",
                _ => "ole",
            };
            let a = word_to_fp(f, &vs[0], f32_mode);
            let b = word_to_fp(f, &vs[1], f32_mode);
            let c = f.t();
            f.line(&format!("{c} = fcmp {pred} {fp_ty} {a}, {b}"));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "minimum" | "maximum" | "minimum_number" | "maximum_number" => {
            let intr = match rest {
                "minimum" => format!("llvm.minimum.{sfx}"),
                "maximum" => format!("llvm.maximum.{sfx}"),
                "minimum_number" => format!("llvm.minimumnum.{sfx}"),
                _ => format!("llvm.maximumnum.{sfx}"),
            };
            f.declare_c(&intr, &format!("declare {fp_ty} @{intr}({fp_ty}, {fp_ty}) nounwind"));
            let a = word_to_fp(f, &vs[0], f32_mode);
            let b = word_to_fp(f, &vs[1], f32_mode);
            let r = f.t();
            f.line(&format!("{r} = call {fp_ty} @{intr}({fp_ty} {a}, {fp_ty} {b})"));
            fp_to_word(f, &r, f32_mode)
        }
        "to_float32" if !f32_mode => {
            let a = word_to_fp(f, &vs[0], false);
            let fl = f.t();
            f.line(&format!("{fl} = fptrunc double {a} to float"));
            fp_to_word(f, &fl, true)
        }
        "to_float" if f32_mode => {
            let a = word_to_fp(f, &vs[0], true);
            let d = f.t();
            f.line(&format!("{d} = fpext float {a} to double"));
            fp_to_word(f, &d, false)
        }
        "to_uint8" => emit_float_to_uint(f, &vs[0], f32_mode, 8),
        "to_uint16" => emit_float_to_uint(f, &vs[0], f32_mode, 16),
        "to_uint32" => emit_float_to_uint(f, &vs[0], f32_mode, 32),
        "to_uint64" | "to_usize" => emit_float_to_uint(f, &vs[0], f32_mode, 64),
        "to_int8" => emit_float_to_int(f, &vs[0], f32_mode, 8),
        "to_int16" => emit_float_to_int(f, &vs[0], f32_mode, 16),
        "to_int32" => emit_float_to_int(f, &vs[0], f32_mode, 32),
        "to_int64" | "to_isize" => emit_float_to_int(f, &vs[0], f32_mode, 64),
        "of_bits" => {
            let a = word_to_fp(f, &vs[0], f32_mode);
            let is_nan = f.t();
            f.line(&format!("{is_nan} = fcmp uno {fp_ty} {a}, 0.0"));
            let canon_nan = if f32_mode { f32::NAN.to_bits() as u64 } else { f64::NAN.to_bits() };
            let bits = fp_to_word(f, &a, f32_mode);
            let r = f.t();
            f.line(&format!("{r} = select i1 {is_nan}, i64 {canon_nan}, i64 {bits}"));
            r
        }
        _ => return None,
    };
    Some(res)
}

/// Short-circuit check `lean_is_scalar(a) && lean_is_scalar(b)` branching to distinct slow blocks
/// (`slow_a` when `a` is non-scalar, `slow_b` when `a` is scalar and `b` is non-scalar).
/// Keeping the two slow targets distinct stops SimplifyCFG from collapsing the pair into a single
/// `select`, allowing LLVM JumpThreading to propagate each operand's scalarness independently
/// into subsequent ops (such as `nat_dec_lt` -> `nat_add` -> `lean_dec`).
fn br_both_scalars_split(
    f: &mut ExeFun<'_, '_>,
    a: &str,
    b: &str,
    fast: &str,
    slow_a: &str,
    slow_b: &str,
) {
    let sa = f.is_scalar(a);
    let chk_b = f.l();
    f.line(&format!("br i1 {sa}, label %{chk_b}, label %{slow_a}, !prof !2"));
    f.begin(&chk_b);
    let sb = f.is_scalar(b);
    f.line(&format!("br i1 {sb}, label %{fast}, label %{slow_b}, !prof !2"));
}

fn emit_big_bin_slow_pair(
    f: &mut ExeFun<'_, '_>,
    sym: &str,
    a: &str,
    b: &str,
    bool_ret: bool,
    slow_a: &str,
    slow_b: &str,
    done: &str,
) -> ((String, String), (String, String)) {
    f.begin(slow_a);
    let va = call_big_bin(f, sym, a, b, bool_ret);
    let end_a = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(slow_b);
    let vb = call_big_bin(f, sym, a, b, bool_ret);
    let end_b = f.cur();
    f.line(&format!("br label %{done}"));
    ((va, end_a), (vb, end_b))
}

fn call_big_bin(f: &mut ExeFun<'_, '_>, sym: &str, a: &str, b: &str, bool_ret: bool) -> String {
    if bool_ret {
        f.declare_c(sym, &format!("declare zeroext i1 @{sym}(ptr, ptr)"));
        let raw = f.t();
        f.line(&format!("{raw} = call zeroext i1 @{sym}(ptr {a}, ptr {b})"));
        let z = f.t();
        f.line(&format!("{z} = zext i1 {raw} to i64"));
        z
    } else {
        f.declare_c(sym, &format!("declare ptr @{sym}(ptr, ptr)"));
        let r = f.t();
        f.line(&format!("{r} = call ptr @{sym}(ptr {a}, ptr {b})"));
        r
    }
}

fn emit_nat_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let res = match c_sym {
        "lean_nat_add" => {
            // Both operands are tagged scalars `2*n + 1` (`0 <= n <= MAX_SMALL_NAT`).
            // Clearing the tag bit on one operand gives `even = 2*n2`:
            //   - `t1 + even = 2*(n1 + n2) + 1`, which overflows `u64` iff `n1 + n2 > MAX_SMALL_NAT`
            //   - when it fits, the sum is already `box(n1 + n2)` with no shifts or retagging
            //   - on overflow, `(t1 >> 1) + (t2 >> 1) = n1 + n2 < 2^64` passes straight to `lean_big_usize_to_nat`
            let (fast, fit, ov_lbl, slow_a, slow_b, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let t1 = f.coerce(&vs[0], true, false);
            let t2 = f.coerce(&vs[1], true, false);
            let even = f.t();
            f.line(&format!("{even} = xor i64 {t2}, 1"));
            f.declare_c(
                "llvm.uadd.with.overflow.i64",
                "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) nounwind",
            );
            let w = f.t();
            f.line(&format!(
                "{w} = call {{ i64, i1 }} @llvm.uadd.with.overflow.i64(i64 {t1}, i64 {even})"
            ));
            let sum = f.t();
            f.line(&format!("{sum} = extractvalue {{ i64, i1 }} {w}, 0"));
            let ov = f.t();
            f.line(&format!("{ov} = extractvalue {{ i64, i1 }} {w}, 1"));
            f.line(&format!("br i1 {ov}, label %{ov_lbl}, label %{fit}, !prof !0"));
            f.begin(&fit);
            let vf = f.coerce(&sum, false, true);
            let fit_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&ov_lbl);
            let n1 = f.t();
            f.line(&format!("{n1} = lshr i64 {t1}, 1"));
            let n2 = f.t();
            f.line(&format!("{n2} = lshr i64 {t2}, 1"));
            let u = f.t();
            f.line(&format!("{u} = add i64 {n1}, {n2}"));
            f.declare_c("lean_big_usize_to_nat", "declare ptr @lean_big_usize_to_nat(i64)");
            let vo = f.t();
            f.line(&format!("{vo} = call ptr @lean_big_usize_to_nat(i64 {u})"));
            let ov_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, "lean_nat_big_add", &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fit_end} ], [ {vo}, %{ov_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_sub" => {
            // Both operands are tagged scalars `2*n + 1` (`0 <= n <= MAX_SMALL_NAT`).
            // Clearing the tag bit on the subtrahend gives `even_b = 2*n2`:
            //   - `n1 < n2`  <=> `2*n1 + 1 < 2*n2`  (`ult`), saturated result is `box(0) = 1`
            //   - `n1 >= n2` <=> `2*n1 + 1 > 2*n2`, `(2*n1 + 1) - 2*n2 = 2*(n1 - n2) + 1 = box(n1 - n2)`
            // Operating directly on the tagged representation avoids `lshr`/`shl`/`or` in the fast
            // path and lowers to `subs` + `csinc`/`cmovb` on AArch64 and x86-64.
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let t1 = f.coerce(&vs[0], true, false);
            let t2 = f.coerce(&vs[1], true, false);
            let even_b = f.t();
            f.line(&format!("{even_b} = xor i64 {t2}, 1"));
            let lt = f.t();
            f.line(&format!("{lt} = icmp ult i64 {t1}, {even_b}"));
            let diff = f.t();
            f.line(&format!("{diff} = sub i64 {t1}, {even_b}"));
            let d = f.t();
            f.line(&format!("{d} = select i1 {lt}, i64 1, i64 {diff}"));
            let vf = f.coerce(&d, false, true);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, "lean_nat_big_sub", &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_pred" => emit_nat_inline(f, "lean_nat_sub", &[vs[0].clone(), box_const(1)])?,
        "lean_nat_mul" => {
            let (fast, fit, ov_lbl, slow_a, slow_b, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let n1 = f.unbx(&vs[0]);
            let n2 = f.unbx(&vs[1]);
            let w = f.t();
            f.line(&format!("{w} = call {{ i64, i1 }} @llvm.umul.with.overflow.i64(i64 {n1}, i64 {n2})"));
            let prod = f.t();
            f.line(&format!("{prod} = extractvalue {{ i64, i1 }} {w}, 0"));
            let ov = f.t();
            f.line(&format!("{ov} = extractvalue {{ i64, i1 }} {w}, 1"));
            let big = f.t();
            f.line(&format!("{big} = icmp ugt i64 {prod}, {MAX_SMALL_NAT}"));
            let need_ov = f.t();
            f.line(&format!("{need_ov} = or i1 {ov}, {big}"));
            f.line(&format!("br i1 {need_ov}, label %{ov_lbl}, label %{fit}, !prof !0"));
            f.begin(&fit);
            let vf = f.bx(&prod);
            let fit_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&ov_lbl);
            f.declare_c("lean_nat_overflow_mul", "declare ptr @lean_nat_overflow_mul(i64, i64)");
            let vo = f.t();
            f.line(&format!("{vo} = call ptr @lean_nat_overflow_mul(i64 {n1}, i64 {n2})"));
            let ov_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, "lean_nat_big_mul", &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fit_end} ], [ {vo}, %{ov_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_div" | "lean_nat_div_exact" | "lean_nat_mod" => {
            let big_sym = match c_sym {
                "lean_nat_div" => "lean_nat_big_div",
                "lean_nat_div_exact" => "lean_nat_big_div_exact",
                _ => "lean_nat_big_mod",
            };
            let is_mod = c_sym == "lean_nat_mod";
            let (fast, z_lbl, nz_lbl, slow_a, slow_b, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let n1 = f.unbx(&vs[0]);
            let n2 = f.unbx(&vs[1]);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {n2}, 0"));
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            let vz = if is_mod { vs[0].clone() } else { box_const(0) };
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let op = if is_mod { "urem" } else { "udiv" };
            let q = f.t();
            f.line(&format!("{q} = {op} i64 {n1}, {n2}"));
            let vnz = f.bx(&q);
            let nz_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vz}, %{z_lbl} ], [ {vnz}, %{nz_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_dec_eq" | "lean_nat_dec_le" | "lean_nat_dec_lt" => {
            let (pred, big_sym) = match c_sym {
                "lean_nat_dec_eq" => ("eq", "lean_nat_big_eq"),
                "lean_nat_dec_le" => ("ule", "lean_nat_big_le"),
                _ => ("ult", "lean_nat_big_lt"),
            };
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let c = f.t();
            f.line(&format!("{c} = icmp {pred} ptr {}, {}", vs[0], vs[1]));
            let vf = f.t();
            f.line(&format!("{vf} = zext i1 {c} to i64"));
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], true, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi i64 [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_land" | "lean_nat_lor" | "lean_nat_lxor" => {
            let big_sym = match c_sym {
                "lean_nat_land" => "lean_nat_big_land",
                "lean_nat_lor" => "lean_nat_big_lor",
                _ => "lean_nat_big_xor",
            };
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let vf = match c_sym {
                "lean_nat_land" => {
                    let i1 = f.coerce(&vs[0], true, false);
                    let i2 = f.coerce(&vs[1], true, false);
                    let r = f.t();
                    f.line(&format!("{r} = and i64 {i1}, {i2}"));
                    f.coerce(&r, false, true)
                }
                "lean_nat_lor" => {
                    let i1 = f.coerce(&vs[0], true, false);
                    let i2 = f.coerce(&vs[1], true, false);
                    let r = f.t();
                    f.line(&format!("{r} = or i64 {i1}, {i2}"));
                    f.coerce(&r, false, true)
                }
                _ => {
                    let n1 = f.unbx(&vs[0]);
                    let n2 = f.unbx(&vs[1]);
                    let x = f.t();
                    f.line(&format!("{x} = xor i64 {n1}, {n2}"));
                    f.bx(&x)
                }
            };
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_shiftl" => {
            // Match `lean.h:1892-1909`.
            let sc1 = f.is_scalar(&vs[0]);
            let (l_sc1, l_z, l_chk2, l_sh, slow, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc1}, label %{l_sc1}, label %{slow}, !prof !2"));
            f.begin(&l_sc1);
            let s1 = f.unbx(&vs[0]);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {s1}, 0"));
            f.line(&format!("br i1 {is0}, label %{l_z}, label %{l_chk2}"));
            f.begin(&l_z);
            f.line(&format!("br label %{done}"));
            f.begin(&l_chk2);
            let sc2 = f.is_scalar(&vs[1]);
            f.line(&format!("br i1 {sc2}, label %{l_sh}, label %{slow}, !prof !2"));
            f.begin(&l_sh);
            let s2 = f.unbx(&vs[1]);
            let lt64 = f.t();
            f.line(&format!("{lt64} = icmp ult i64 {s2}, 64"));
            let (l_do, l_fit) = (f.l(), f.l());
            f.line(&format!("br i1 {lt64}, label %{l_do}, label %{slow}, !prof !2"));
            f.begin(&l_do);
            let r = f.t();
            f.line(&format!("{r} = shl i64 {s1}, {s2}"));
            let back = f.t();
            f.line(&format!("{back} = lshr i64 {r}, {s2}"));
            let ok1 = f.t();
            f.line(&format!("{ok1} = icmp ule i64 {r}, {MAX_SMALL_NAT}"));
            let ok2 = f.t();
            f.line(&format!("{ok2} = icmp eq i64 {back}, {s1}"));
            let ok = f.t();
            f.line(&format!("{ok} = and i1 {ok1}, {ok2}"));
            f.line(&format!("br i1 {ok}, label %{l_fit}, label %{slow}, !prof !2"));
            f.begin(&l_fit);
            let vf = f.bx(&r);
            let fit_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            // Lean 4.37 split `lean_nat_shiftl` into inline fast path + `lean_nat_big_shiftl`;
            // Lean 4.36 exports `lean_nat_shiftl` directly with the same signature.
            let slow_sym = if lean_rt::patches::base().version.starts_with("4.36.") {
                "lean_nat_shiftl"
            } else {
                "lean_nat_big_shiftl"
            };
            let vr = call_big_bin(f, slow_sym, &vs[0], &vs[1], false);
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let out = f.t();
            f.line(&format!(
                "{out} = phi ptr [ {}, %{l_z} ], [ {vf}, %{fit_end} ], [ {vr}, %{slow_end} ]",
                vs[0]
            ));
            out
        }
        "lean_nat_shiftr" => {
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let s1 = f.unbx(&vs[0]);
            let s2 = f.unbx(&vs[1]);
            let lt64 = f.t();
            f.line(&format!("{lt64} = icmp ult i64 {s2}, 64"));
            let m = f.t();
            f.line(&format!("{m} = select i1 {lt64}, i64 {s2}, i64 0"));
            let sh = f.t();
            f.line(&format!("{sh} = lshr i64 {s1}, {m}"));
            let sel = f.t();
            f.line(&format!("{sel} = select i1 {lt64}, i64 {sh}, i64 0"));
            let vf = f.bx(&sel);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, "lean_nat_big_shiftr", &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_nat_hash" => {
            let sc = f.is_scalar(&vs[0]);
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let vf = f.unbx(&vs[0]);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_nat_big_hash", "declare i64 @lean_nat_big_hash(ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call i64 @lean_nat_big_hash(ptr {})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vf, &fast_end), (&vr, &slow_end))
        }
        "lean_nat_to_int" => {
            // Consumes `a` (`lean.h:1994-2003`).
            let a = &vs[0];
            let sc = f.is_scalar(a);
            let (l_sc, l_big_s, l_keep, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_keep}, !prof !2"));
            f.begin(&l_sc);
            let v = f.unbx(a);
            let fits = f.t();
            f.line(&format!("{fits} = icmp ule i64 {v}, {LEAN_MAX_SMALL_INT}"));
            f.line(&format!("br i1 {fits}, label %{l_keep}, label %{l_big_s}, !prof !2"));
            f.begin(&l_big_s);
            f.declare_c("lean_big_size_t_to_int", "declare ptr @lean_big_size_t_to_int(i64)");
            let vb = f.t();
            f.line(&format!("{vb} = call ptr @lean_big_size_t_to_int(i64 {v})"));
            let big_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_keep);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&vb, &big_end), (a, &l_keep))
        }
        "lean_nat_abs" => {
            // Match `lean.h:2204-2211`: borrowed `i`.
            let i = &vs[0];
            let is_neg = emit_int_inline(f, "lean_int_dec_lt", &[i.clone(), box_const(0)])?;
            let neg_b = f.t();
            f.line(&format!("{neg_b} = icmp ne i64 {is_neg}, 0"));
            let (l_neg, l_pos, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {neg_b}, label %{l_neg}, label %{l_pos}"));
            f.begin(&l_neg);
            let ni = emit_int_inline(f, "lean_int_neg", &[i.clone()])?;
            let vn = int_to_nat_owned(f, &ni);
            let neg_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_pos);
            f.inc_n(i, 1);
            let vp = int_to_nat_owned(f, i);
            let pos_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&vn, &neg_end), (&vp, &pos_end))
        }
        _ => return None,
    };
    Some(res)
}

fn int_to_nat_owned(f: &mut ExeFun<'_, '_>, a: &str) -> String {
    let sc = f.is_scalar(a);
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    f.declare_c("lean_big_int_to_nat", "declare ptr @lean_big_int_to_nat(ptr)");
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @lean_big_int_to_nat(ptr {a})"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((a, &fast), (&vr, &slow_end))
}

fn emit_int_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let res = match c_sym {
        "lean_int_neg" => {
            let sc = f.is_scalar(&vs[0]);
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let s = scalar_to_int64(f, &vs[0]);
            let ns = f.t();
            f.line(&format!("{ns} = sub i64 0, {s}"));
            let vf = int64_to_lean_int(f, &ns);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_int_big_neg", "declare ptr @lean_int_big_neg(ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_int_big_neg(ptr {})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&vf, &fast_end), (&vr, &slow_end))
        }
        "lean_int_neg_succ_of_nat" => {
            // Consumes `a` (`lean.h:2013-2018`): `s = nat_succ(a); dec(a); i = nat_to_int(s); r = int_neg(i); dec(i); r`.
            let a = &vs[0];
            let s = emit_nat_inline(f, "lean_nat_add", &[a.clone(), box_const(1)])?;
            f.dec_obj(a);
            let i = emit_nat_inline(f, "lean_nat_to_int", &[s])?;
            let r = emit_int_inline(f, "lean_int_neg", &[i.clone()])?;
            f.dec_obj(&i);
            r
        }
        "lean_int_add" | "lean_int_sub" | "lean_int_mul" => {
            let (op, big_sym) = match c_sym {
                "lean_int_add" => ("add", "lean_int_big_add"),
                "lean_int_sub" => ("sub", "lean_int_big_sub"),
                _ => ("mul", "lean_int_big_mul"),
            };
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let s1 = scalar_to_int64(f, &vs[0]);
            let s2 = scalar_to_int64(f, &vs[1]);
            let v = f.t();
            f.line(&format!("{v} = {op} i64 {s1}, {s2}"));
            let vf = int64_to_lean_int(f, &v);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_int_div" | "lean_int_div_exact" | "lean_int_mod" => {
            let big_sym = match c_sym {
                "lean_int_div" => "lean_int_big_div",
                "lean_int_div_exact" => "lean_int_big_div_exact",
                _ => "lean_int_big_mod",
            };
            let is_mod = c_sym == "lean_int_mod";
            let (fast, z_lbl, nz_lbl, slow_a, slow_b, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let s1 = scalar_to_int64(f, &vs[0]);
            let s2 = scalar_to_int64(f, &vs[1]);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {s2}, 0"));
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            let vz = if is_mod { vs[0].clone() } else { box_const(0) };
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let op = if is_mod { "srem" } else { "sdiv" };
            let q = f.t();
            f.line(&format!("{q} = {op} i64 {s1}, {s2}"));
            let vnz = int64_to_lean_int(f, &q);
            let nz_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi ptr [ {vz}, %{z_lbl} ], [ {vnz}, %{nz_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_int_ediv" | "lean_int_emod" => {
            let is_emod = c_sym == "lean_int_emod";
            let big_sym = if is_emod { "lean_int_big_emod" } else { "lean_int_big_ediv" };
            let (fast, z_lbl, nz_lbl, slow_a, slow_b, done) =
                (f.l(), f.l(), f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let n = scalar_to_int64(f, &vs[0]);
            let d = scalar_to_int64(f, &vs[1]);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {d}, 0"));
            f.line(&format!("br i1 {is0}, label %{z_lbl}, label %{nz_lbl}, !prof !0"));
            f.begin(&z_lbl);
            let vz = if is_emod { vs[0].clone() } else { box_const(0) };
            f.line(&format!("br label %{done}"));
            f.begin(&nz_lbl);
            let r_rem = f.t();
            f.line(&format!("{r_rem} = srem i64 {n}, {d}"));
            let r_neg = f.t();
            f.line(&format!("{r_neg} = icmp slt i64 {r_rem}, 0"));
            let d_pos = f.t();
            f.line(&format!("{d_pos} = icmp sgt i64 {d}, 0"));
            let v64 = if is_emod {
                let rp = f.t();
                f.line(&format!("{rp} = add i64 {r_rem}, {d}"));
                let rm = f.t();
                f.line(&format!("{rm} = sub i64 {r_rem}, {d}"));
                let adj = f.t();
                f.line(&format!("{adj} = select i1 {d_pos}, i64 {rp}, i64 {rm}"));
                let res = f.t();
                f.line(&format!("{res} = select i1 {r_neg}, i64 {adj}, i64 {r_rem}"));
                res
            } else {
                let q = f.t();
                f.line(&format!("{q} = sdiv i64 {n}, {d}"));
                let qm = f.t();
                f.line(&format!("{qm} = sub i64 {q}, 1"));
                let qp = f.t();
                f.line(&format!("{qp} = add i64 {q}, 1"));
                let adj = f.t();
                f.line(&format!("{adj} = select i1 {d_pos}, i64 {qm}, i64 {qp}"));
                let res = f.t();
                f.line(&format!("{res} = select i1 {r_neg}, i64 {adj}, i64 {q}"));
                res
            };
            let vnz = int64_to_lean_int(f, &v64);
            let nz_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], false, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let out = f.t();
            f.line(&format!(
                "{out} = phi ptr [ {vz}, %{z_lbl} ], [ {vnz}, %{nz_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            out
        }
        "lean_int_dec_eq" | "lean_int_dec_le" | "lean_int_dec_lt" => {
            let (pred, big_sym) = match c_sym {
                "lean_int_dec_eq" => ("eq", "lean_int_big_eq"),
                "lean_int_dec_le" => ("sle", "lean_int_big_le"),
                _ => ("slt", "lean_int_big_lt"),
            };
            let (fast, slow_a, slow_b, done) = (f.l(), f.l(), f.l(), f.l());
            br_both_scalars_split(f, &vs[0], &vs[1], &fast, &slow_a, &slow_b);
            f.begin(&fast);
            let c = if pred == "eq" {
                let c = f.t();
                f.line(&format!("{c} = icmp eq ptr {}, {}", vs[0], vs[1]));
                c
            } else {
                let s1 = scalar_to_int64(f, &vs[0]);
                let s2 = scalar_to_int64(f, &vs[1]);
                let c = f.t();
                f.line(&format!("{c} = icmp {pred} i64 {s1}, {s2}"));
                c
            };
            let vf = f.t();
            f.line(&format!("{vf} = zext i1 {c} to i64"));
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            let ((va, ea), (vb, eb)) = emit_big_bin_slow_pair(
                f, big_sym, &vs[0], &vs[1], true, &slow_a, &slow_b, &done,
            );
            f.begin(&done);
            let r = f.t();
            f.line(&format!(
                "{r} = phi i64 [ {vf}, %{fast_end} ], [ {va}, %{ea} ], [ {vb}, %{eb} ]"
            ));
            r
        }
        "lean_int_dec_nonneg" => {
            let sc = f.is_scalar(&vs[0]);
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let s = scalar_to_int64(f, &vs[0]);
            let c = f.t();
            f.line(&format!("{c} = icmp sge i64 {s}, 0"));
            let vf = f.t();
            f.line(&format!("{vf} = zext i1 {c} to i64"));
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_int_big_nonneg", "declare zeroext i1 @lean_int_big_nonneg(ptr)");
            let raw = f.t();
            f.line(&format!("{raw} = call zeroext i1 @lean_int_big_nonneg(ptr {})", vs[0]));
            let vr = f.t();
            f.line(&format!("{vr} = zext i1 {raw} to i64"));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vf, &fast_end), (&vr, &slow_end))
        }
        _ => return None,
    };
    Some(res)
}

fn ensure_exclusive_array(f: &mut ExeFun<'_, '_>, a: &str) -> String {
    let rc = f.t();
    f.line(&format!("{rc} = load i32, ptr {a}, align 4"));
    let excl = f.t();
    f.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {excl}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    f.declare_c(
        "lean_copy_expand_array_nonlinear",
        "declare ptr @lean_copy_expand_array_nonlinear(ptr, i8 zeroext)",
    );
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @lean_copy_expand_array_nonlinear(ptr {a}, i8 zeroext 0)"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((a, &fast), (&vr, &slow_end))
}

fn ensure_exclusive_sarray(f: &mut ExeFun<'_, '_>, a: &str) -> String {
    let rc = f.t();
    f.line(&format!("{rc} = load i32, ptr {a}, align 4"));
    let excl = f.t();
    f.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {excl}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    let cap = f.load("i64", a, layout::ARRAY_CAPACITY);
    f.declare_c(
        "lean_copy_sarray_nonlinear",
        "declare ptr @lean_copy_sarray_nonlinear(ptr, i64)",
    );
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @lean_copy_sarray_nonlinear(ptr {a}, i64 {cap})"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((a, &fast), (&vr, &slow_end))
}

fn alloc_checked_array(f: &mut ExeFun<'_, '_>, cap_obj: &str, tag: u8, elem_sz: u64) -> String {
    let sc = f.is_scalar(cap_obj);
    let (ok, oom) = (f.l(), f.l());
    f.line(&format!("br i1 {sc}, label %{ok}, label %{oom}, !prof !2"));
    f.begin(&oom);
    f.declare_c(
        "lean_internal_panic_out_of_memory",
        "declare void @lean_internal_panic_out_of_memory() noreturn",
    );
    f.line("call void @lean_internal_panic_out_of_memory()");
    f.line("unreachable");
    f.begin(&ok);
    let cap = f.unbx(cap_obj);
    let w = f.t();
    f.line(&format!("{w} = call {{ i64, i1 }} @llvm.umul.with.overflow.i64(i64 {cap}, i64 {elem_sz})"));
    let bytes = f.t();
    f.line(&format!("{bytes} = extractvalue {{ i64, i1 }} {w}, 0"));
    let ov1 = f.t();
    f.line(&format!("{ov1} = extractvalue {{ i64, i1 }} {w}, 1"));
    f.declare_c(
        "llvm.uadd.with.overflow.i64",
        "declare { i64, i1 } @llvm.uadd.with.overflow.i64(i64, i64) nounwind",
    );
    let w2 = f.t();
    f.line(&format!(
        "{w2} = call {{ i64, i1 }} @llvm.uadd.with.overflow.i64(i64 {bytes}, i64 {})",
        layout::ARRAY_DATA
    ));
    let total = f.t();
    f.line(&format!("{total} = extractvalue {{ i64, i1 }} {w2}, 0"));
    let ov2 = f.t();
    f.line(&format!("{ov2} = extractvalue {{ i64, i1 }} {w2}, 1"));
    let ov = f.t();
    f.line(&format!("{ov} = or i1 {ov1}, {ov2}"));
    let (do_alloc, oom2) = (f.l(), f.l());
    f.line(&format!("br i1 {ov}, label %{oom2}, label %{do_alloc}, !prof !0"));
    f.begin(&oom2);
    f.line("call void @lean_internal_panic_out_of_memory()");
    f.line("unreachable");
    f.begin(&do_alloc);
    let obj = f.t();
    f.line(&format!(
        "{obj} = call noalias noundef nonnull align 8 ptr @lean_alloc_object(i64 {total})"
    ));
    // Set ST header (`m_rc = 1`, `m_other = elem_sz_or_0`, `m_tag = tag`), leaving `m_cs_sz` set by
    // `lean_alloc_object` intact.
    let other = if tag == TAG_SARRAY { elem_sz } else { 0 };
    f.store("i32", &obj, 0, "1");
    f.store("i8", &obj, layout::OTHER, &other.to_string());
    f.store("i8", &obj, layout::TAG, &tag.to_string());
    f.store("i64", &obj, layout::ARRAY_SIZE, "0");
    f.store("i64", &obj, layout::ARRAY_CAPACITY, &cap);
    obj
}

fn mark_linear_header(f: &mut ExeFun<'_, '_>, obj: &str) {
    let old = f.load("i8", obj, layout::OTHER);
    let new = f.t();
    f.line(&format!("{new} = or i64 {old}, {LEAN_LINEAR_MARK_MASK}"));
    f.store("i8", obj, layout::OTHER, &new);
}

fn emit_array_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let res = match c_sym {
        "lean_array_size" => f.load("i64", &vs[0], layout::ARRAY_SIZE),
        "lean_array_get_size" => {
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            f.bx(&sz)
        }
        "lean_mk_empty_array_with_capacity" => {
            alloc_checked_array(f, &vs[0], TAG_ARRAY, 8)
        }
        "lean_array_uget" | "lean_array_uget_borrowed" | "lean_array_fget" | "lean_array_fget_borrowed" => {
            let owned = matches!(c_sym, "lean_array_uget" | "lean_array_fget");
            let idx = if matches!(c_sym, "lean_array_fget" | "lean_array_fget_borrowed") {
                f.unbx(&vs[1])
            } else {
                vs[1].clone()
            };
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {idx}"));
            let r = f.t();
            f.line(&format!("{r} = load ptr, ptr {ep}, align 8"));
            if owned {
                f.inc_n(&r, 1);
            }
            r
        }
        "lean_array_get" | "lean_array_get_borrowed" => {
            let owned = c_sym == "lean_array_get";
            let (def_val, arr, idx_obj) = (&vs[0], &vs[1], &vs[2]);
            let sc = f.is_scalar(idx_obj);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(idx_obj);
            let sz = f.load("i64", arr, layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let base = f.at(arr, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {idx}"));
            let vf = f.t();
            f.line(&format!("{vf} = load ptr, ptr {ep}, align 8"));
            if owned {
                f.inc_n(&vf, 1);
            }
            let in_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            let vo = f.t();
            if owned {
                f.inc_n(def_val, 1);
                f.declare_c("lean_array_get_panic", "declare ptr @lean_array_get_panic(ptr)");
                f.line(&format!("{vo} = call ptr @lean_array_get_panic(ptr {def_val})"));
            } else {
                f.declare_c("lean_array_get_borrowed_panic", "declare ptr @lean_array_get_borrowed_panic(ptr)");
                f.line(&format!("{vo} = call ptr @lean_array_get_borrowed_panic(ptr {def_val})"));
            }
            let oob_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&vf, &in_end), (&vo, &oob_end))
        }
        "lean_ensure_exclusive_array" => ensure_exclusive_array(f, &vs[0]),
        "lean_array_uset_exclusive_no_dec" | "lean_array_fset_exclusive_no_dec" => {
            let idx = if c_sym == "lean_array_fset_exclusive_no_dec" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {idx}"));
            f.line(&format!("store ptr {}, ptr {ep}, align 8", vs[2]));
            vs[0].clone()
        }
        "lean_array_uset" | "lean_array_fset" => {
            let idx = if c_sym == "lean_array_fset" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let r = ensure_exclusive_array(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {idx}"));
            let old = f.t();
            f.line(&format!("{old} = load ptr, ptr {ep}, align 8"));
            f.dec_obj(&old);
            f.line(&format!("store ptr {}, ptr {ep}, align 8", vs[2]));
            r
        }
        "lean_array_set" => {
            let (arr, idx_obj, val) = (&vs[0], &vs[1], &vs[2]);
            let sc = f.is_scalar(idx_obj);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(idx_obj);
            let sz = f.load("i64", arr, layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let r = ensure_exclusive_array(f, arr);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {idx}"));
            let old = f.t();
            f.line(&format!("{old} = load ptr, ptr {ep}, align 8"));
            f.dec_obj(&old);
            f.line(&format!("store ptr {val}, ptr {ep}, align 8"));
            let in_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            f.declare_c("lean_array_set_panic", "declare ptr @lean_array_set_panic(ptr, ptr)");
            let vo = f.t();
            f.line(&format!("{vo} = call ptr @lean_array_set_panic(ptr {arr}, ptr {val})"));
            let oob_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &in_end), (&vo, &oob_end))
        }
        "lean_array_pop" => {
            let r = ensure_exclusive_array(f, &vs[0]);
            let sz = f.load("i64", &r, layout::ARRAY_SIZE);
            let is0 = f.t();
            f.line(&format!("{is0} = icmp eq i64 {sz}, 0"));
            let (l_nz, done) = (f.l(), f.l());
            f.line(&format!("br i1 {is0}, label %{done}, label %{l_nz}, !prof !0"));
            f.begin(&l_nz);
            let sz1 = f.t();
            f.line(&format!("{sz1} = sub i64 {sz}, 1"));
            f.store("i64", &r, layout::ARRAY_SIZE, &sz1);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr ptr, ptr {base}, i64 {sz1}"));
            let old = f.t();
            f.line(&format!("{old} = load ptr, ptr {ep}, align 8"));
            f.dec_obj(&old);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            r
        }
        "lean_array_uswap" | "lean_array_fswap" | "lean_array_swap" => {
            let (arr, i_obj, j_obj) = (&vs[0], &vs[1], &vs[2]);
            let checked = c_sym == "lean_array_swap";
            if checked {
                let (l_sc, l_in, l_noop, done) = (f.l(), f.l(), f.l(), f.l());
                br_both_scalars_split(f, i_obj, j_obj, &l_sc, &l_noop, &l_noop);
                f.begin(&l_sc);
                let ui = f.unbx(i_obj);
                let uj = f.unbx(j_obj);
                let sz = f.load("i64", arr, layout::ARRAY_SIZE);
                let ci = f.t();
                f.line(&format!("{ci} = icmp ult i64 {ui}, {sz}"));
                let cj = f.t();
                f.line(&format!("{cj} = icmp ult i64 {uj}, {sz}"));
                let ok = f.t();
                f.line(&format!("{ok} = and i1 {ci}, {cj}"));
                f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_noop}, !prof !2"));
                f.begin(&l_in);
                let r = ensure_exclusive_array(f, arr);
                let base = f.at(&r, layout::ARRAY_DATA);
                let pi = f.t();
                f.line(&format!("{pi} = getelementptr ptr, ptr {base}, i64 {ui}"));
                let pj = f.t();
                f.line(&format!("{pj} = getelementptr ptr, ptr {base}, i64 {uj}"));
                let vi = f.t();
                f.line(&format!("{vi} = load ptr, ptr {pi}, align 8"));
                let vj = f.t();
                f.line(&format!("{vj} = load ptr, ptr {pj}, align 8"));
                f.line(&format!("store ptr {vj}, ptr {pi}, align 8"));
                f.line(&format!("store ptr {vi}, ptr {pj}, align 8"));
                let in_end = f.cur();
                f.line(&format!("br label %{done}"));
                f.begin(&l_noop);
                f.line(&format!("br label %{done}"));
                f.begin(&done);
                f.phi_ptr((&r, &in_end), (arr, &l_noop))
            } else {
                let ui = if c_sym == "lean_array_uswap" { i_obj.clone() } else { f.unbx(i_obj) };
                let uj = if c_sym == "lean_array_uswap" { j_obj.clone() } else { f.unbx(j_obj) };
                let r = ensure_exclusive_array(f, arr);
                let base = f.at(&r, layout::ARRAY_DATA);
                let pi = f.t();
                f.line(&format!("{pi} = getelementptr ptr, ptr {base}, i64 {ui}"));
                let pj = f.t();
                f.line(&format!("{pj} = getelementptr ptr, ptr {base}, i64 {uj}"));
                let vi = f.t();
                f.line(&format!("{vi} = load ptr, ptr {pi}, align 8"));
                let vj = f.t();
                f.line(&format!("{vj} = load ptr, ptr {pj}, align 8"));
                f.line(&format!("store ptr {vj}, ptr {pi}, align 8"));
                f.line(&format!("store ptr {vi}, ptr {pj}, align 8"));
                r
            }
        }
        "lean_array_mark_linear" => {
            let r = ensure_exclusive_array(f, &vs[0]);
            mark_linear_header(f, &r);
            r
        }
        "lean_array_propagate_mark" => {
            let other = f.load("i8", &vs[0], layout::OTHER);
            let bit = f.t();
            f.line(&format!("{bit} = and i64 {other}, {LEAN_LINEAR_MARK_MASK}"));
            let marked = f.t();
            f.line(&format!("{marked} = icmp ne i64 {bit}, 0"));
            let (l_mk, l_no, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {marked}, label %{l_mk}, label %{l_no}"));
            f.begin(&l_mk);
            let r = ensure_exclusive_array(f, &vs[1]);
            mark_linear_header(f, &r);
            let mk_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_no);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &mk_end), (&vs[1], &l_no))
        }
        "lean_sarray_size" => f.load("i64", &vs[0], layout::ARRAY_SIZE),
        "lean_sarray_dec_eq" => {
            let eqp = f.t();
            f.line(&format!("{eqp} = icmp eq ptr {}, {}", vs[0], vs[1]));
            let (l_t, l_chk, l_cold, l_f, done) = (f.l(), f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {eqp}, label %{l_t}, label %{l_chk}"));
            f.begin(&l_t);
            f.line(&format!("br label %{done}"));
            f.begin(&l_chk);
            let sz1 = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let sz2 = f.load("i64", &vs[1], layout::ARRAY_SIZE);
            let eqs = f.t();
            f.line(&format!("{eqs} = icmp eq i64 {sz1}, {sz2}"));
            f.line(&format!("br i1 {eqs}, label %{l_cold}, label %{l_f}"));
            f.begin(&l_f);
            f.line(&format!("br label %{done}"));
            f.begin(&l_cold);
            let vc = call_big_bin(f, "lean_sarray_eq_cold", &vs[0], &vs[1], true);
            let cold_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let r = f.t();
            f.line(&format!("{r} = phi i64 [ 1, %{l_t} ], [ 0, %{l_f} ], [ {vc}, %{cold_end} ]"));
            r
        }
        "lean_sarray_mark_linear" => {
            let r = ensure_exclusive_sarray(f, &vs[0]);
            mark_linear_header(f, &r);
            r
        }
        "lean_sarray_propagate_mark" => {
            let other = f.load("i8", &vs[0], layout::OTHER);
            let bit = f.t();
            f.line(&format!("{bit} = and i64 {other}, {LEAN_LINEAR_MARK_MASK}"));
            let marked = f.t();
            f.line(&format!("{marked} = icmp ne i64 {bit}, 0"));
            let (l_mk, l_no, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {marked}, label %{l_mk}, label %{l_no}"));
            f.begin(&l_mk);
            let r = ensure_exclusive_sarray(f, &vs[1]);
            mark_linear_header(f, &r);
            let mk_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_no);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &mk_end), (&vs[1], &l_no))
        }
        "lean_mk_empty_byte_array" => alloc_checked_array(f, &vs[0], TAG_SARRAY, 1),
        "lean_mk_empty_float_array" => alloc_checked_array(f, &vs[0], TAG_SARRAY, 8),
        "lean_byte_array_size" | "lean_float_array_size" => {
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            f.bx(&sz)
        }
        "lean_byte_array_uget" | "lean_byte_array_fget" => {
            let idx = if c_sym == "lean_byte_array_fget" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let b = f.t();
            f.line(&format!("{b} = load i8, ptr {ep}"));
            let z = f.t();
            f.line(&format!("{z} = zext i8 {b} to i64"));
            z
        }
        "lean_byte_array_get" | "lean_byte_array_get_as_nat" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let b = f.t();
            f.line(&format!("{b} = load i8, ptr {ep}"));
            let z = f.t();
            f.line(&format!("{z} = zext i8 {b} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            f.declare_c("lean_byte_array_get_panic", "declare zeroext i8 @lean_byte_array_get_panic()");
            let pb = f.t();
            f.line(&format!("{pb} = call zeroext i8 @lean_byte_array_get_panic()"));
            let pz = f.t();
            f.line(&format!("{pz} = zext i8 {pb} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let byte = f.phi((&z, &l_in), (&pz, &l_oob));
            if c_sym == "lean_byte_array_get_as_nat" { f.bx(&byte) } else { byte }
        }
        "lean_byte_array_shrink" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_sh, l_keep, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_keep}, !prof !2"));
            f.begin(&l_sc);
            let n = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let lt = f.t();
            f.line(&format!("{lt} = icmp ult i64 {n}, {sz}"));
            f.line(&format!("br i1 {lt}, label %{l_sh}, label %{l_keep}"));
            f.begin(&l_sh);
            let r = ensure_exclusive_sarray(f, &vs[0]);
            f.store("i64", &r, layout::ARRAY_SIZE, &n);
            let sh_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_keep);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &sh_end), (&vs[0], &l_keep))
        }
        "lean_byte_array_uget_uint16_le"
        | "lean_byte_array_uget_uint32_le"
        | "lean_byte_array_uget_uint64_le"
        | "lean_byte_array_uget_uint16_be"
        | "lean_byte_array_uget_uint32_be"
        | "lean_byte_array_uget_uint64_be"
        | "lean_byte_array_fget_uint16_le"
        | "lean_byte_array_fget_uint32_le"
        | "lean_byte_array_fget_uint64_le"
        | "lean_byte_array_fget_uint16_be"
        | "lean_byte_array_fget_uint32_be"
        | "lean_byte_array_fget_uint64_be" => {
            let bits: u8 = if c_sym.contains("16") { 16 } else if c_sym.contains("32") { 32 } else { 64 };
            let is_be = c_sym.ends_with("_be");
            let idx = if c_sym.contains("_fget_") { f.unbx(&vs[1]) } else { vs[1].clone() };
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let raw = f.t();
            f.line(&format!("{raw} = load i{bits}, ptr {ep}, align 1"));
            let v = if is_be {
                let intr = format!("llvm.bswap.i{bits}");
                f.declare_c(&intr, &format!("declare i{bits} @{intr}(i{bits})"));
                let swapped = f.t();
                f.line(&format!("{swapped} = call i{bits} @{intr}(i{bits} {raw})"));
                swapped
            } else {
                raw
            };
            if bits < 64 {
                let z = f.t();
                f.line(&format!("{z} = zext i{bits} {v} to i64"));
                z
            } else {
                v
            }
        }
        "lean_byte_array_uset_uint16_le"
        | "lean_byte_array_uset_uint32_le"
        | "lean_byte_array_uset_uint64_le"
        | "lean_byte_array_uset_uint16_be"
        | "lean_byte_array_uset_uint32_be"
        | "lean_byte_array_uset_uint64_be"
        | "lean_byte_array_fset_uint16_le"
        | "lean_byte_array_fset_uint32_le"
        | "lean_byte_array_fset_uint64_le"
        | "lean_byte_array_fset_uint16_be"
        | "lean_byte_array_fset_uint32_be"
        | "lean_byte_array_fset_uint64_be" => {
            let bits: u8 = if c_sym.contains("16") { 16 } else if c_sym.contains("32") { 32 } else { 64 };
            let is_be = c_sym.ends_with("_be");
            let idx = if c_sym.contains("_fset_") { f.unbx(&vs[1]) } else { vs[1].clone() };
            let r = ensure_exclusive_sarray(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let val = if bits < 64 {
                let v = f.t();
                f.line(&format!("{v} = trunc i64 {} to i{bits}", vs[2]));
                v
            } else {
                vs[2].clone()
            };
            let stored = if is_be {
                let intr = format!("llvm.bswap.i{bits}");
                f.declare_c(&intr, &format!("declare i{bits} @{intr}(i{bits})"));
                let swapped = f.t();
                f.line(&format!("{swapped} = call i{bits} @{intr}(i{bits} {val})"));
                swapped
            } else {
                val
            };
            f.line(&format!("store i{bits} {stored}, ptr {ep}, align 1"));
            r
        }
        "lean_byte_array_uset" | "lean_byte_array_fset" => {
            let idx = if c_sym == "lean_byte_array_fset" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let r = ensure_exclusive_sarray(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let bv = f.t();
            f.line(&format!("{bv} = trunc i64 {} to i8", vs[2]));
            f.line(&format!("store i8 {bv}, ptr {ep}"));
            r
        }
        "lean_byte_array_set" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let r = ensure_exclusive_sarray(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let bv = f.t();
            f.line(&format!("{bv} = trunc i64 {} to i8", vs[2]));
            f.line(&format!("store i8 {bv}, ptr {ep}"));
            let in_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            f.declare_c("lean_byte_array_set_panic", "declare ptr @lean_byte_array_set_panic(ptr)");
            let po = f.t();
            f.line(&format!("{po} = call ptr @lean_byte_array_set_panic(ptr {})", vs[0]));
            let oob_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &in_end), (&po, &oob_end))
        }
        "lean_byte_array_dec_lt" => call_big_bin(f, "lean_byte_array_lt", &vs[0], &vs[1], true),
        "lean_float_array_uget" | "lean_float_array_fget" => {
            let idx = if c_sym == "lean_float_array_fget" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i64, ptr {base}, i64 {idx}"));
            let r = f.t();
            f.line(&format!("{r} = load i64, ptr {ep}, align 8"));
            r
        }
        "lean_float_array_get" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let base = f.at(&vs[0], layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i64, ptr {base}, i64 {idx}"));
            let r = f.t();
            f.line(&format!("{r} = load i64, ptr {ep}, align 8"));
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            f.declare_c("lean_float_array_get_panic", "declare double @lean_float_array_get_panic()");
            let pd = f.t();
            f.line(&format!("{pd} = call double @lean_float_array_get_panic()"));
            let pb = f.t();
            f.line(&format!("{pb} = bitcast double {pd} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&r, &l_in), (&pb, &l_oob))
        }
        "lean_float_array_uset" | "lean_float_array_fset" => {
            let idx = if c_sym == "lean_float_array_fset" { f.unbx(&vs[1]) } else { vs[1].clone() };
            let r = ensure_exclusive_sarray(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i64, ptr {base}, i64 {idx}"));
            f.line(&format!("store i64 {}, ptr {ep}, align 8", vs[2]));
            r
        }
        "lean_float_array_set" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_in, l_oob, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_oob}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let ok = f.t();
            f.line(&format!("{ok} = icmp ult i64 {idx}, {sz}"));
            f.line(&format!("br i1 {ok}, label %{l_in}, label %{l_oob}, !prof !2"));
            f.begin(&l_in);
            let r = ensure_exclusive_sarray(f, &vs[0]);
            let base = f.at(&r, layout::ARRAY_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i64, ptr {base}, i64 {idx}"));
            f.line(&format!("store i64 {}, ptr {ep}, align 8", vs[2]));
            let in_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_oob);
            f.declare_c("lean_float_array_set_panic", "declare ptr @lean_float_array_set_panic(ptr)");
            let po = f.t();
            f.line(&format!("{po} = call ptr @lean_float_array_set_panic(ptr {})", vs[0]));
            let oob_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &in_end), (&po, &oob_end))
        }
        _ => return None,
    };
    Some(res)
}

fn ensure_exclusive_string(f: &mut ExeFun<'_, '_>, s: &str) -> String {
    let rc = f.t();
    f.line(&format!("{rc} = load i32, ptr {s}, align 4"));
    let excl = f.t();
    f.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
    let (fast, slow, done) = (f.l(), f.l(), f.l());
    f.line(&format!("br i1 {excl}, label %{fast}, label %{slow}, !prof !2"));
    f.begin(&fast);
    f.line(&format!("br label %{done}"));
    f.begin(&slow);
    let cap = f.load("i64", s, layout::STRING_CAPACITY);
    f.declare_c(
        "lean_copy_string_nonlinear",
        "declare ptr @lean_copy_string_nonlinear(ptr, i64)",
    );
    let vr = f.t();
    f.line(&format!("{vr} = call ptr @lean_copy_string_nonlinear(ptr {s}, i64 {cap})"));
    let slow_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    f.phi_ptr((s, &fast), (&vr, &slow_end))
}

fn emit_string_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let res = match c_sym {
        "lean_string_length" => {
            let len = f.load("i64", &vs[0], layout::STRING_LENGTH);
            f.bx(&len)
        }
        "lean_string_utf8_byte_size" => {
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let n = f.t();
            f.line(&format!("{n} = sub i64 {sz}, 1"));
            f.bx(&n)
        }
        "lean_string_utf8_at_end" => {
            let sc = f.is_scalar(&vs[1]);
            let (l_sc, l_big, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_big}, !prof !2"));
            f.begin(&l_sc);
            let idx = f.unbx(&vs[1]);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let end = f.t();
            f.line(&format!("{end} = sub i64 {sz}, 1"));
            let c = f.t();
            f.line(&format!("{c} = icmp uge i64 {idx}, {end}"));
            let vf = f.t();
            f.line(&format!("{vf} = zext i1 {c} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&l_big);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vf, &l_sc), ("1", &l_big))
        }
        "lean_string_get_byte_fast" | "lean_string_uget_byte_fast" => {
            let idx = if c_sym == "lean_string_get_byte_fast" {
                f.unbx(&vs[1])
            } else {
                vs[1].clone()
            };
            let base = f.at(&vs[0], layout::STRING_DATA);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let b = f.t();
            f.line(&format!("{b} = load i8, ptr {ep}"));
            let z = f.t();
            f.line(&format!("{z} = zext i8 {b} to i64"));
            z
        }
        "lean_string_utf8_get_fast" => {
            let base = f.at(&vs[0], layout::STRING_DATA);
            let idx = f.unbx(&vs[1]);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let b = f.t();
            f.line(&format!("{b} = load i8, ptr {ep}"));
            let hi = f.t();
            f.line(&format!("{hi} = and i8 {b}, -128"));
            let ascii = f.t();
            f.line(&format!("{ascii} = icmp eq i8 {hi}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {ascii}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let vf = f.t();
            f.line(&format!("{vf} = zext i8 {b} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            let sz = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            f.declare_c(
                "lean_string_utf8_get_fast_cold",
                "declare i32 @lean_string_utf8_get_fast_cold(ptr, i64, i64, i8 zeroext)",
            );
            let c32 = f.t();
            f.line(&format!(
                "{c32} = call i32 @lean_string_utf8_get_fast_cold(ptr {base}, i64 {idx}, i64 {sz}, i8 zeroext {b})"
            ));
            let vr = f.t();
            f.line(&format!("{vr} = zext i32 {c32} to i64"));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi((&vf, &fast), (&vr, &slow_end))
        }
        "lean_string_utf8_next_fast" => {
            let base = f.at(&vs[0], layout::STRING_DATA);
            let idx = f.unbx(&vs[1]);
            let ep = f.t();
            f.line(&format!("{ep} = getelementptr i8, ptr {base}, i64 {idx}"));
            let b = f.t();
            f.line(&format!("{b} = load i8, ptr {ep}"));
            let hi = f.t();
            f.line(&format!("{hi} = and i8 {b}, -128"));
            let ascii = f.t();
            f.line(&format!("{ascii} = icmp eq i8 {hi}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {ascii}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let nxt = f.t();
            f.line(&format!("{nxt} = add i64 {idx}, 1"));
            let vf = f.bx(&nxt);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c(
                "lean_string_utf8_next_fast_cold",
                "declare ptr @lean_string_utf8_next_fast_cold(i64, i8 zeroext)",
            );
            let vr = f.t();
            f.line(&format!(
                "{vr} = call ptr @lean_string_utf8_next_fast_cold(i64 {idx}, i8 zeroext {b})"
            ));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&vf, &fast_end), (&vr, &slow_end))
        }
        "lean_string_dec_eq" => {
            let eqp = f.t();
            f.line(&format!("{eqp} = icmp eq ptr {}, {}", vs[0], vs[1]));
            let (l_t, l_chk, l_cold, l_f, done) = (f.l(), f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {eqp}, label %{l_t}, label %{l_chk}"));
            f.begin(&l_t);
            f.line(&format!("br label %{done}"));
            f.begin(&l_chk);
            let sz1 = f.load("i64", &vs[0], layout::ARRAY_SIZE);
            let sz2 = f.load("i64", &vs[1], layout::ARRAY_SIZE);
            let eqs = f.t();
            f.line(&format!("{eqs} = icmp eq i64 {sz1}, {sz2}"));
            f.line(&format!("br i1 {eqs}, label %{l_cold}, label %{l_f}"));
            f.begin(&l_f);
            f.line(&format!("br label %{done}"));
            f.begin(&l_cold);
            let vc = call_big_bin(f, "lean_string_eq_cold", &vs[0], &vs[1], true);
            let cold_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let r = f.t();
            f.line(&format!("{r} = phi i64 [ 1, %{l_t} ], [ 0, %{l_f} ], [ {vc}, %{cold_end} ]"));
            r
        }
        "lean_string_dec_lt" => call_big_bin(f, "lean_string_lt", &vs[0], &vs[1], true),
        "lean_string_push" => {
            // Fast path for exclusive ASCII push with capacity (`lean.h:1488-1522`), else cold.
            let (s, c) = (&vs[0], &vs[1]);
            let rc = f.t();
            f.line(&format!("{rc} = load i32, ptr {s}, align 4"));
            let excl = f.t();
            f.line(&format!("{excl} = icmp eq i32 {rc}, 1"));
            let (l_excl, l_ascii, slow, done) = (f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {excl}, label %{l_excl}, label %{slow}, !prof !2"));
            f.begin(&l_excl);
            let sz = f.load("i64", s, layout::STRING_SIZE);
            let cap = f.load("i64", s, layout::STRING_CAPACITY);
            let sz4 = f.t();
            f.line(&format!("{sz4} = add i64 {sz}, 4"));
            let has_cap = f.t();
            f.line(&format!("{has_cap} = icmp ule i64 {sz4}, {cap}"));
            let is_ascii = f.t();
            f.line(&format!("{is_ascii} = icmp ult i64 {c}, 128"));
            let fast_ok = f.t();
            f.line(&format!("{fast_ok} = and i1 {has_cap}, {is_ascii}"));
            f.line(&format!("br i1 {fast_ok}, label %{l_ascii}, label %{slow}, !prof !2"));
            f.begin(&l_ascii);
            let pos = f.t();
            f.line(&format!("{pos} = sub i64 {sz}, 1"));
            let base = f.at(s, layout::STRING_DATA);
            let dp = f.t();
            f.line(&format!("{dp} = getelementptr i8, ptr {base}, i64 {pos}"));
            let cb = f.t();
            f.line(&format!("{cb} = trunc i64 {c} to i8"));
            f.line(&format!("store i8 {cb}, ptr {dp}"));
            let dp1 = f.t();
            f.line(&format!("{dp1} = getelementptr i8, ptr {dp}, i64 1"));
            f.line(&format!("store i8 0, ptr {dp1}"));
            let sz1 = f.t();
            f.line(&format!("{sz1} = add i64 {sz}, 1"));
            f.store("i64", s, layout::STRING_SIZE, &sz1);
            let len = f.load("i64", s, layout::STRING_LENGTH);
            let len1 = f.t();
            f.line(&format!("{len1} = add i64 {len}, 1"));
            f.store("i64", s, layout::STRING_LENGTH, &len1);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_string_push_cold", "declare ptr @lean_string_push_cold(ptr, i32)");
            let c32 = f.t();
            f.line(&format!("{c32} = trunc i64 {c} to i32"));
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_string_push_cold(ptr {s}, i32 {c32})"));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((s, &fast_end), (&vr, &slow_end))
        }
        "lean_string_mark_linear" => {
            let r = ensure_exclusive_string(f, &vs[0]);
            mark_linear_header(f, &r);
            r
        }
        "lean_string_propagate_mark" => {
            let other = f.load("i8", &vs[0], layout::OTHER);
            let bit = f.t();
            f.line(&format!("{bit} = and i64 {other}, {LEAN_LINEAR_MARK_MASK}"));
            let marked = f.t();
            f.line(&format!("{marked} = icmp ne i64 {bit}, 0"));
            let (l_mk, l_no, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {marked}, label %{l_mk}, label %{l_no}"));
            f.begin(&l_mk);
            let r = ensure_exclusive_string(f, &vs[1]);
            mark_linear_header(f, &r);
            let mk_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&l_no);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&r, &mk_end), (&vs[1], &l_no))
        }
        _ => return None,
    };
    Some(res)
}

fn task_prio_of_nat(f: &mut ExeFun<'_, '_>, prio: &str) -> String {
    // Match `lean.h:1617-1623`: owned `prio`, dec on non-scalar/overflow, returns `i32`.
    let sc = f.is_scalar(prio);
    let (l_sc, l_ok, l_big, done) = (f.l(), f.l(), f.l(), f.l());
    f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_big}, !prof !2"));
    f.begin(&l_sc);
    let u = f.unbx(prio);
    let lt = f.t();
    f.line(&format!("{lt} = icmp ult i64 {u}, {}", u32::MAX as u64));
    f.line(&format!("br i1 {lt}, label %{l_ok}, label %{l_big}, !prof !2"));
    f.begin(&l_ok);
    let p32 = f.t();
    f.line(&format!("{p32} = trunc i64 {u} to i32"));
    f.line(&format!("br label %{done}"));
    f.begin(&l_big);
    f.dec_obj(prio);
    let big_end = f.cur();
    f.line(&format!("br label %{done}"));
    f.begin(&done);
    let r = f.t();
    f.line(&format!(
        "{r} = phi i32 [ {p32}, %{l_ok} ], [ {}, %{big_end} ]",
        (u32::MAX - 1) as i32
    ));
    r
}

fn emit_thunk_task_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let res = match c_sym {
        "lean_mk_thunk" | "lean_thunk_pure" => {
            // `sizeof(lean_thunk_object) = 24` (`header(8) + m_value(8) + m_closure(8)`).
            let p = f.t();
            f.line(&format!(
                "{p} = call noalias noundef nonnull align 8 ptr @lean_alloc_small_object_core(i32 24)"
            ));
            let hdr = 1u64 | (24u64 << 32) | ((TAG_THUNK as u64) << 56);
            f.line(&format!("store i64 {hdr}, ptr {p}, align 8"));
            if c_sym == "lean_mk_thunk" {
                f.store_ptr(&p, layout::CELL_VALUE, "null");
                f.store_ptr(&p, layout::CELL_FUN, &vs[0]);
            } else {
                f.store_ptr(&p, layout::CELL_VALUE, &vs[0]);
                f.store_ptr(&p, layout::CELL_FUN, "null");
            }
            p
        }
        "lean_thunk_get_own" => {
            let vp = f.at(&vs[0], layout::CELL_VALUE);
            let val = f.t();
            f.line(&format!("{val} = load atomic ptr, ptr {vp} acquire, align 8"));
            let nz = f.t();
            f.line(&format!("{nz} = icmp ne ptr {val}, null"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {nz}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_thunk_get_core", "declare ptr @lean_thunk_get_core(ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_thunk_get_core(ptr {})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let r = f.phi_ptr((&val, &fast), (&vr, &slow_end));
            f.inc_n(&r, 1);
            r
        }
        "lean_task_spawn" => {
            let prio = task_prio_of_nat(f, &vs[1]);
            f.declare_c(
                "lean_task_spawn_core",
                "declare ptr @lean_task_spawn_core(ptr, i32, i8 zeroext)",
            );
            let r = f.t();
            f.line(&format!(
                "{r} = call ptr @lean_task_spawn_core(ptr {}, i32 {prio}, i8 zeroext 0)",
                vs[0]
            ));
            r
        }
        "lean_task_map" => {
            let prio = task_prio_of_nat(f, &vs[2]);
            let sync = f.t();
            f.line(&format!("{sync} = trunc i64 {} to i8", vs[3]));
            f.declare_c(
                "lean_task_map_core",
                "declare ptr @lean_task_map_core(ptr, ptr, i32, i8 zeroext, i8 zeroext)",
            );
            let r = f.t();
            f.line(&format!(
                "{r} = call ptr @lean_task_map_core(ptr {}, ptr {}, i32 {prio}, i8 zeroext {sync}, i8 zeroext 0)",
                vs[0], vs[1]
            ));
            r
        }
        "lean_task_bind" => {
            let prio = task_prio_of_nat(f, &vs[2]);
            let sync = f.t();
            f.line(&format!("{sync} = trunc i64 {} to i8", vs[3]));
            f.declare_c(
                "lean_task_bind_core",
                "declare ptr @lean_task_bind_core(ptr, ptr, i32, i8 zeroext, i8 zeroext)",
            );
            let r = f.t();
            f.line(&format!(
                "{r} = call ptr @lean_task_bind_core(ptr {}, ptr {}, i32 {prio}, i8 zeroext {sync}, i8 zeroext 0)",
                vs[0], vs[1]
            ));
            r
        }
        "lean_task_get_own" => {
            f.declare_c("lean_task_get", "declare ptr @lean_task_get(ptr)");
            let r = f.t();
            f.line(&format!("{r} = call ptr @lean_task_get(ptr {})", vs[0]));
            f.inc_n(&r, 1);
            f.dec_obj(&vs[0]);
            r
        }
        _ => return None,
    };
    Some(res)
}

fn emit_misc_inline(f: &mut ExeFun<'_, '_>, c_sym: &str, vs: &[String]) -> Option<String> {
    let patch = lean_rt::patches::active();
    let res = match c_sym {
        "lean_ptr_addr" => f.coerce(&vs[0], true, false),
        "lean_is_scalar" => {
            let sc = f.is_scalar(&vs[0]);
            let r = f.t();
            f.line(&format!("{r} = zext i1 {sc} to i64"));
            r
        }
        "lean_obj_tag_nat" => {
            let o = &vs[0];
            let sc = f.is_scalar(o);
            let (l_sc, l_ob, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_ob}"));
            f.begin(&l_sc);
            f.line(&format!("br label %{done}"));
            f.begin(&l_ob);
            let tag = f.load("i8", o, layout::TAG);
            let bt = f.bx(&tag);
            let ob_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((o, &l_sc), (&bt, &ob_end))
        }
        "lean_is_exclusive_obj" => {
            let o = &vs[0];
            let sc = f.is_scalar(o);
            let (l_sc, l_ob, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_ob}"));
            f.begin(&l_sc);
            f.line(&format!("br label %{done}"));
            f.begin(&l_ob);
            let rc = f.t();
            f.line(&format!("{rc} = load i32, ptr {o}, align 4"));
            let eq1 = f.t();
            f.line(&format!("{eq1} = icmp eq i32 {rc}, 1"));
            let vo = f.t();
            f.line(&format!("{vo} = zext i1 {eq1} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi(("1", &l_sc), (&vo, &l_ob))
        }
        "lean_runtime_hold" => box_const(0),
        "lean_void_mk" => {
            f.dec_obj(&vs[0]);
            box_const(0)
        }
        "lean_strict_and" => {
            let a = f.t();
            f.line(&format!("{a} = icmp ne i64 {}, 0", vs[0]));
            let b = f.t();
            f.line(&format!("{b} = icmp ne i64 {}, 0", vs[1]));
            let c = f.t();
            f.line(&format!("{c} = and i1 {a}, {b}"));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "lean_strict_or" => {
            let a = f.t();
            f.line(&format!("{a} = icmp ne i64 {}, 0", vs[0]));
            let b = f.t();
            f.line(&format!("{b} = icmp ne i64 {}, 0", vs[1]));
            let c = f.t();
            f.line(&format!("{c} = or i1 {a}, {b}"));
            let r = f.t();
            f.line(&format!("{r} = zext i1 {c} to i64"));
            r
        }
        "lean_hashmap_mk_idx" | "lean_hashset_mk_idx" => {
            let sz = f.unbx(&vs[0]);
            let m = f.t();
            f.line(&format!("{m} = sub i64 {sz}, 1"));
            let r = f.t();
            f.line(&format!("{r} = and i64 {}, {m}", vs[1]));
            r
        }
        "lean_expr_data" => {
            // `lean.h:3724`: `lean_ctor_get_uint64(expr, lean_ctor_num_objs(expr) * 8)`.
            let nobjs = f.load("i8", &vs[0], layout::OTHER);
            let off = f.t();
            f.line(&format!("{off} = shl i64 {nobjs}, 3"));
            let base = f.at(&vs[0], layout::HEADER);
            let p = f.t();
            f.line(&format!("{p} = getelementptr i8, ptr {base}, i64 {off}"));
            let r = f.t();
            f.line(&format!("{r} = load i64, ptr {p}"));
            r
        }
        "lean_get_max_ctor_num_objs" => box_const(LEAN_MAX_CTOR_NUM_OBJS),
        "lean_get_max_ctor_scalars_size" => box_const(LEAN_MAX_CTOR_SCALARS_SIZE),
        "lean_get_usize_size" => box_const(8),
        "lean_get_max_ctor_tag" => box_const(LEAN_MAX_CTOR_TAG),
        "lean_version_get_major" => {
            let major: u64 = patch
                .version
                .split('.')
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(4);
            box_const(major)
        }
        "lean_version_get_minor" => {
            let minor: u64 = patch
                .version
                .split('.')
                .nth(1)
                .and_then(|s| s.parse().ok())
                .unwrap_or(37);
            box_const(minor)
        }
        "lean_version_get_patch" => box_const(patch.patch as u64),
        "lean_version_get_is_release" => (patch.is_release as u64).to_string(),
        "lean_version_get_special_desc" => f.static_str_ptr(patch.special_desc),
        "lean_system_platform_target" => f.static_str_ptr(lean_rt::TARGET_TRIPLE),
        "lean_internal_is_stage0" => "0".to_owned(),
        "lean_manual_get_root" => {
            let root = format!("https://lean-lang.org/doc/reference/{}/", patch.version);
            f.static_str_ptr(&root)
        }
        "lean_box" => f.bx(&vs[0]),
        "lean_unbox" => f.unbx(&vs[0]),
        "lean_name_hash" => {
            // `lean.h:3376`: `lean_is_scalar(n) ? 1723 : lean_ctor_get_uint64(n, 16)`.
            let sc = f.is_scalar(&vs[0]);
            let (l_sc, l_ob, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {sc}, label %{l_sc}, label %{l_ob}"));
            f.begin(&l_sc);
            f.line(&format!("br label %{done}"));
            f.begin(&l_ob);
            let h = f.load("i64", &vs[0], layout::HEADER + 16);
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi(("1723", &l_sc), (&h, &l_ob))
        }
        "lean_name_eq" => {
            let same = f.t();
            f.line(&format!("{same} = icmp eq ptr {}, {}", vs[0], vs[1]));
            let (l_eq, l_ne, l_sc, l_cold, done) = (f.l(), f.l(), f.l(), f.l(), f.l());
            f.line(&format!("br i1 {same}, label %{l_eq}, label %{l_ne}"));
            f.begin(&l_eq);
            f.line(&format!("br label %{done}"));
            f.begin(&l_ne);
            let s1 = f.is_scalar(&vs[0]);
            let s2 = f.is_scalar(&vs[1]);
            let diff_sc = f.t();
            f.line(&format!("{diff_sc} = xor i1 {s1}, {s2}"));
            f.line(&format!("br i1 {diff_sc}, label %{l_sc}, label %{l_cold}"));
            f.begin(&l_sc);
            f.line(&format!("br label %{done}"));
            f.begin(&l_cold);
            f.declare_c("lean_name_eq_cold", "declare zeroext i8 @lean_name_eq_cold(ptr, ptr)");
            let c8 = f.t();
            f.line(&format!("{c8} = call zeroext i8 @lean_name_eq_cold(ptr {}, ptr {})", vs[0], vs[1]));
            let c64 = f.t();
            f.line(&format!("{c64} = zext i8 {c8} to i64"));
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            let r = f.t();
            f.line(&format!("{r} = phi i64 [ 1, %{l_eq} ], [ 0, %{l_sc} ], [ {c64}, %{l_cold} ]"));
            r
        }
        "lean_st_ref_get" => {
            let rc = f.load("i32", &vs[0], 0);
            let is_st = f.t();
            f.line(&format!("{is_st} = icmp sgt i32 {rc}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_st}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let val = f.load("ptr", &vs[0], layout::CELL_VALUE);
            f.inc_n(&val, 1);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_st_ref_get_mt", "declare ptr @lean_st_ref_get_mt(ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_st_ref_get_mt(ptr {})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&val, &fast_end), (&vr, &slow_end))
        }
        "lean_st_ref_get_field" => {
            let rc = f.load("i32", &vs[0], 0);
            let is_st = f.t();
            f.line(&format!("{is_st} = icmp sgt i32 {rc}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_st}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let val = f.load("ptr", &vs[0], layout::CELL_VALUE);
            let objs = f.at(&val, layout::HEADER);
            let slot = f.t();
            f.line(&format!("{slot} = getelementptr ptr, ptr {objs}, i64 {}", vs[1]));
            let field = f.t();
            f.line(&format!("{field} = load ptr, ptr {slot}, align 8"));
            f.inc_n(&field, 1);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            let idx32 = f.t();
            f.line(&format!("{idx32} = trunc i64 {} to i32", vs[1]));
            f.declare_c("lean_st_ref_get_field_mt", "declare ptr @lean_st_ref_get_field_mt(ptr, i32)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_st_ref_get_field_mt(ptr {}, i32 {idx32})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&field, &fast_end), (&vr, &slow_end))
        }
        "lean_st_ref_put" => {
            let rc = f.load("i32", &vs[0], 0);
            let is_st = f.t();
            f.line(&format!("{is_st} = icmp sgt i32 {rc}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_st}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            f.store_ptr(&vs[0], layout::CELL_VALUE, &vs[1]);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_st_ref_put_mt", "declare ptr @lean_st_ref_put_mt(ptr, ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_st_ref_put_mt(ptr {}, ptr {})", vs[0], vs[1]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr(("inttoptr (i64 1 to ptr)", &fast_end), (&vr, &slow_end))
        }
        "lean_st_ref_take" => {
            let rc = f.load("i32", &vs[0], 0);
            let is_st = f.t();
            f.line(&format!("{is_st} = icmp sgt i32 {rc}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_st}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let val = f.load("ptr", &vs[0], layout::CELL_VALUE);
            f.store_ptr(&vs[0], layout::CELL_VALUE, "null");
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_st_ref_take_mt", "declare ptr @lean_st_ref_take_mt(ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_st_ref_take_mt(ptr {})", vs[0]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&val, &fast_end), (&vr, &slow_end))
        }
        "lean_st_ref_swap" => {
            let rc = f.load("i32", &vs[0], 0);
            let is_st = f.t();
            f.line(&format!("{is_st} = icmp sgt i32 {rc}, 0"));
            let (fast, slow, done) = (f.l(), f.l(), f.l());
            f.line(&format!("br i1 {is_st}, label %{fast}, label %{slow}, !prof !2"));
            f.begin(&fast);
            let old = f.load("ptr", &vs[0], layout::CELL_VALUE);
            f.store_ptr(&vs[0], layout::CELL_VALUE, &vs[1]);
            let fast_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&slow);
            f.declare_c("lean_st_ref_swap_mt", "declare ptr @lean_st_ref_swap_mt(ptr, ptr)");
            let vr = f.t();
            f.line(&format!("{vr} = call ptr @lean_st_ref_swap_mt(ptr {}, ptr {})", vs[0], vs[1]));
            let slow_end = f.cur();
            f.line(&format!("br label %{done}"));
            f.begin(&done);
            f.phi_ptr((&old, &fast_end), (&vr, &slow_end))
        }
        _ => return None,
    };
    Some(res)
}
