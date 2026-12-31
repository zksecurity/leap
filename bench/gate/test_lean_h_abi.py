"""Unit tests for bench/gate/lean-h-abi.py."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("lean_h_abi", HERE / "lean-h-abi.py")
MOD = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(MOD)


SAMPLE_H = """
/* comment with LEAN_EXPORT void lean_ignored(void); */
LEAN_EXPORT void lean_alloc_object(size_t sz);
LEAN_EXPORT lean_obj_res lean_array_set_panic(lean_obj_arg a, lean_obj_arg v);
LEAN_EXPORT lean_obj_res lean_mk_io_user_error(lean_obj_arg msg);
LEAN_EXPORT void lean_run_main(void);

static inline lean_obj_res lean_array_set(lean_obj_arg a, lean_obj_arg v) {
    return lean_array_set_panic(a, v);
}
static inline lean_obj_res lean_box(size_t n) { return (lean_obj_res)((n << 1) | 1); }
static inline uint64_t lean_uint64_mul_hi(uint64_t a, uint64_t b) { return a; }
"""


class TestLeanHAbi(unittest.TestCase):
    def test_parse_lean_h_splits_exports_inlines_and_inline_called(self) -> None:
        exports, inlines, inline_called = MOD.parse_lean_h(SAMPLE_H)
        self.assertEqual(exports, {"lean_alloc_object", "lean_array_set_panic", "lean_mk_io_user_error", "lean_run_main"})
        self.assertEqual(inlines, {"lean_array_set", "lean_box", "lean_uint64_mul_hi"})
        self.assertEqual(inline_called, {"lean_array_set_panic"})

    def test_parse_capi_exports_handles_direct_and_macros_and_ignores_tests(self) -> None:
        capi = """
#[unsafe(no_mangle)]
pub extern "C" fn lean_alloc_object(sz: usize) -> O { todo!() }
capi_unsafe! {
    lean_array_set_panic(a: O, v: O) -> O => imp::array_set_panic(own(a), own(v)).into_raw();
    lean_mk_io_user_error(m: O) -> O => imp::mk_io_user_error(own(m)).into_raw();
}
#[cfg(test)]
mod tests {
    unsafe extern "C" { fn lean_only_in_test() -> O; }
}
"""
        self.assertEqual(MOD.parse_capi_exports(capi), {"lean_alloc_object", "lean_array_set_panic", "lean_mk_io_user_error"})
        self.assertEqual(MOD.check_capi_surface(SAMPLE_H, capi), [])

    def test_check_capi_surface_catches_arity_and_ownership_mismatches(self) -> None:
        h = """
LEAN_EXPORT lean_obj_res lean_foo(lean_obj_arg a, b_lean_obj_arg b);
LEAN_EXPORT lean_obj_res lean_bar(lean_obj_arg a);
"""
        bad_own = """
capi_unsafe! {
    lean_foo(a: O, b: O) -> O => imp::foo(bor(a), own(b)).into_raw();
    lean_bar(a: O, extra: usize) -> O => imp::bar(own(a), extra).into_raw();
}
"""
        errs = "\n".join(MOD.check_capi_surface(h, bad_own))
        self.assertIn("lean_foo arg 0", errs)
        self.assertIn("lean_foo arg 1", errs)
        self.assertIn("lean_bar: arity mismatch", errs)

    def test_check_capi_surface_catches_missing_inline_direct_and_stale(self) -> None:
        capi = """
#[unsafe(no_mangle)]
pub extern "C" fn lean_alloc_object(sz: usize) -> O { todo!() }
#[unsafe(no_mangle)]
pub extern "C" fn lean_removed_in_new_version() -> O { todo!() }
"""
        errs = MOD.check_capi_surface(SAMPLE_H, capi)
        joined = "\n".join(errs)
        self.assertIn("lean_array_set_panic", joined)
        self.assertIn("lean_mk_io_user_error", joined)
        self.assertIn("lean_removed_in_new_version", joined)

    def test_check_stock_surfaces_catches_missing_interp_and_exe_inline(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tc = Path(td)
            (tc / "src" / "lean" / "Init").mkdir(parents=True)
            (tc / "src" / "lean" / "Init" / "Test.lean").write_text(
                '@[extern "lean_box"] opaque myBox : USize -> Nat\n'
                '@[extern "lean_uint64_mul_hi"] opaque myMulHi : UInt64 -> UInt64 -> UInt64\n'
                '@[extern "lean_mk_io_user_error"] opaque myErr : String -> IO.Error\n'
            )
            externs_rs = 't("lean_box", ...)\nt("lean_uint64_mul_hi", ...)\n'
            exe_lean_h_rs = (
                'fn emit_uint_inline() { match op { "mul_hi" => {} } }\n'
                'fn emit_int_fixed_inline() {}\n'
                'fn emit_float_inline() {}\n'
                'fn emit_nat_inline() {}\n'
            )
            errs = MOD.check_stock_surfaces(SAMPLE_H, externs_rs, "", exe_lean_h_rs, tc)
            joined = "\n".join(errs)
            self.assertIn("lean_mk_io_user_error", joined)
            self.assertIn("lean_box", joined)
            self.assertNotIn("lean_uint64_mul_hi", joined)


if __name__ == "__main__":
    unittest.main()
