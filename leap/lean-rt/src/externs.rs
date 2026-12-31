//! Every extern the runtime implements, in one table: the C symbol Lean's `@[extern]` names, the Lean constant the
//! extern implements (whose meaning it must have), the implementation with its ownership convention, and how far the
//! implementation is known to meet the Lean constant. The interpreter's primitives are registered from this table
//! only ([`register`]); the host's externs use the same [`Extern`] rows.
use crate::interp::{Host, Own, Prim, Rt};
use crate::prims::{array, compacted, io, llvm, num, string, sys, uv};
use crate::tasks;

/// The Lean constant an extern implements.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Model {
    /// A definition: the extern computes its value.
    Definition,
    /// An opaque constant, whose meaning the extern gives (input and output, references, tasks, the platform).
    Opaque,
    /// A constructor with a runtime representation of its own.
    Constructor,
    /// An axiom, whose meaning the extern gives.
    Axiom,
}

/// How far an extern's implementation is known to meet its Lean model.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    /// Tested against stock's results, not verified.
    Unverified,
}

/// Effect class of an extern during startup initializer recording (`kept_initialized`).
/// Every extern defaults to [`InitEffect::Act`] (fail closed) unless explicitly marked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InitEffect {
    /// Pure value computation: no world token, no IO, no header write, no pointer inspection, no cell access.
    Pure,
    /// Tracked cell / thunk / init-flag operation watched during initializer recording.
    Cell,
    /// Observe-only system read or fresh process-local external allocation: safe to defer to warm startup.
    Observe,
    /// Side-effecting action, header mutation, or unverified host/foreign call: fails closed.
    Act,
}

pub struct Extern<H: Host> {
    pub symbol: &'static str,
    pub lean: &'static str,
    pub model: Model,
    pub imp: Prim<H>,
    pub own: Own,
    pub status: Status,
    pub init_effect: InitEffect,
}

impl<H: Host> Extern<H> {
    fn cell(mut self) -> Self { self.init_effect = InitEffect::Cell; self }
    fn observe(mut self) -> Self { self.init_effect = InitEffect::Observe; self }
}

/// An unverified extern with a typed signature (defaults to [`InitEffect::Act`]).
pub fn t<H: Host>(symbol: &'static str, lean: &'static str, model: Model, imp: crate::typed::Typed<H>) -> Extern<H> {
    Extern { symbol, lean, model, imp: imp.imp, own: Own::Typed(imp.sig), status: Status::Unverified, init_effect: InitEffect::Act }
}

/// An explicitly pure extern with a typed signature ([`InitEffect::Pure`]).
fn p<H: Host>(symbol: &'static str, lean: &'static str, model: Model, imp: crate::typed::Typed<H>) -> Extern<H> {
    Extern { init_effect: InitEffect::Pure, ..t(symbol, lean, model, imp) }
}

/// An unverified extern replacing the function of generated signature `S` (defaults to [`InitEffect::Act`]).
pub fn ts<S: crate::typed::Signature, H: Host>(symbol: &'static str, model: Model, imp: crate::typed::SigFn<H, S>) -> Extern<H> {
    t(symbol, S::NAME, model, imp.typed())
}

/// An explicitly pure extern replacing the function of generated signature `S` ([`InitEffect::Pure`]).
fn ps<S: crate::typed::Signature, H: Host>(symbol: &'static str, model: Model, imp: crate::typed::SigFn<H, S>) -> Extern<H> {
    Extern { init_effect: InitEffect::Pure, ..ts(symbol, model, imp) }
}

/// An unverified extern (defaults to [`InitEffect::Act`]).
pub fn e<H: Host>(symbol: &'static str, lean: &'static str, model: Model, imp: Prim<H>, own: Own) -> Extern<H> {
    Extern { symbol, lean, model, imp, own, status: Status::Unverified, init_effect: InitEffect::Act }
}

/// The runtime's externs, by Lean constant.
pub fn table<H: Host>() -> Vec<Extern<H>> {
    use Model::*;
    vec![
        p("lean_mk_empty_array_with_capacity", "Array.emptyWithCapacity", Definition, array::a_empty()),
        t("lean_array_get", "Array.get!Internal", Definition, array::a_get()).cell(),
        t("lean_array_get_borrowed", "Array.get!InternalBorrowed", Opaque, array::a_get_borrowed()).cell(),
        p("lean_array_fget", "Array.getInternal", Definition, array::a_fget()),
        p("lean_array_fget_borrowed", "Array.getInternalBorrowed", Opaque, array::a_fget_borrowed()),
        t("lean_array_mark_linear", "Array.markLinear", Definition, array::a_mark_linear()),
        ps("lean_array_mk", Constructor, array::a_mk()),
        p("lean_mk_empty_array_with_capacity", "Array.mkEmpty", Definition, array::a_empty()),
        p("lean_array_pop", "Array.pop", Definition, array::a_pop()),
        t("lean_array_propagate_mark", "Array.propagateMark", Definition, array::a_propagate_mark()).cell(),
        p("lean_array_push", "Array.push", Definition, array::a_push()),
        p("lean_mk_array", "Array.replicate", Definition, array::a_replicate()),
        p("lean_array_fset", "Array.set", Definition, array::a_fset()),
        t("lean_array_set", "Array.set!", Definition, array::a_set()).cell(),
        p("lean_array_get_size", "Array.size", Definition, array::a_size()),
        p("lean_array_fswap", "Array.swap", Definition, array::a_fswap()),
        p("lean_array_swap", "Array.swapIfInBounds", Definition, array::a_swap()),
        p("lean_array_to_list", "Array.toList", Definition, array::a_to_list()),
        p("lean_array_uget", "Array.uget", Definition, array::a_uget()),
        p("lean_array_uget_borrowed", "Array.ugetBorrowed", Opaque, array::a_uget_borrowed()),
        p("lean_array_uset", "Array.uset", Definition, array::a_uset()),
        p("lean_array_size", "Array.usize", Definition, array::a_usize()),
        t("lean_io_as_task", "BaseIO.asTask", Opaque, tasks::io_as_task()),
        t("lean_io_bind_task", "BaseIO.bindTask", Opaque, tasks::io_bind_task()),
        t("lean_io_map_task", "BaseIO.mapTask", Opaque, tasks::io_map_task()),
        p("lean_bool_to_isize", "Bool.toISize", Definition, num::bool_to_usize()),
        p("lean_bool_to_int16", "Bool.toInt16", Definition, num::bool_to_u16()),
        p("lean_bool_to_int32", "Bool.toInt32", Definition, num::bool_to_u32()),
        p("lean_bool_to_int64", "Bool.toInt64", Definition, num::bool_to_u64()),
        p("lean_bool_to_int8", "Bool.toInt8", Definition, num::bool_to_u8()),
        p("lean_bool_to_uint16", "Bool.toUInt16", Definition, num::bool_to_u16()),
        p("lean_bool_to_uint32", "Bool.toUInt32", Definition, num::bool_to_u32()),
        p("lean_bool_to_uint64", "Bool.toUInt64", Definition, num::bool_to_u64()),
        p("lean_bool_to_uint8", "Bool.toUInt8", Definition, num::bool_to_u8()),
        p("lean_bool_to_usize", "Bool.toUSize", Definition, num::bool_to_usize()),
        p("lean_sarray_dec_eq", "ByteArray.beq", Definition, string::ba_eq()),
        p("lean_byte_array_copy_slice", "ByteArray.copySlice", Definition, string::ba_copy_slice()),
        p("lean_byte_array_data", "ByteArray.data", Definition, string::ba_data()),
        p("lean_sarray_dec_eq", "ByteArray.decEq", Definition, string::ba_eq()),
        p("lean_mk_empty_byte_array", "ByteArray.emptyWithCapacity", Definition, string::ba_empty()),
        p("lean_byte_array_fget", "ByteArray.get", Definition, string::ba_fget()),
        p("lean_byte_array_get", "ByteArray.get!", Definition, string::ba_get()),
        p("lean_byte_array_compare", "ByteArray.compare", Definition, string::ba_compare()),
        p("lean_byte_array_dec_lt", "ByteArray.decidableLT", Definition, string::ba_dec_lt()),
        p("lean_byte_array_hash", "ByteArray.hash", Opaque, string::ba_hash()),
        t("lean_sarray_mark_linear", "ByteArray.markLinear", Definition, string::ba_mark_linear()),
        p("lean_byte_array_mk", "ByteArray.mk", Constructor, string::ba_mk()),
        t("lean_sarray_propagate_mark", "ByteArray.propagateMark", Definition, string::ba_propagate_mark()),
        p("lean_byte_array_push", "ByteArray.push", Definition, string::ba_push()),
        p("lean_byte_array_fset", "ByteArray.set", Definition, string::ba_fset()),
        p("lean_byte_array_set", "ByteArray.set!", Definition, string::ba_set()),
        p("lean_byte_array_size", "ByteArray.size", Definition, string::ba_size()),
        p("lean_byte_array_uget", "ByteArray.uget", Definition, string::ba_uget()),
        p("lean_byte_array_uset", "ByteArray.uset", Definition, string::ba_uset()),
        p("lean_sarray_size", "ByteArray.usize", Definition, string::ba_usize()),
        p("lean_string_validate_utf8", "ByteArray.validateUTF8", Definition, string::s_validate_utf8()),
        p("lean_byteslice_beq", "ByteSlice.beq", Definition, string::byteslice_eq()),
        p("lean_uint32_of_nat", "Char.ofNatAux", Definition, num::char_of_nat()),
        p("fabs", "Float.abs", Definition, num::fabs()),
        p("lean_float_add", "Float.add", Definition, num::fadd()),
        p("lean_float_beq", "Float.beq", Definition, num::fbeq()),
        p("ceil", "Float.ceil", Opaque, num::fceil()),
        p("lean_float_decLe", "Float.decLe", Definition, num::fle()),
        p("lean_float_decLt", "Float.decLt", Definition, num::flt()),
        p("lean_float_div", "Float.div", Definition, num::fdiv()),
        p("exp", "Float.exp", Opaque, num::fexp()),
        p("floor", "Float.floor", Opaque, num::ffloor()),
        p("log", "Float.log", Opaque, num::flog()),
        p("log10", "Float.log10", Opaque, num::flog10()),
        p("log2", "Float.log2", Opaque, num::flog2()),
        p("lean_float_mul", "Float.mul", Definition, num::fmul()),
        p("lean_float_negate", "Float.neg", Definition, num::fneg()),
        p("lean_float_of_bits", "Float.ofBits", Definition, num::f_of_bits()),
        p("pow", "Float.pow", Opaque, num::fpow()),
        p("round", "Float.round", Opaque, num::fround()),
        p("sqrt", "Float.sqrt", Definition, num::fsqrt()),
        p("lean_float_sub", "Float.sub", Definition, num::fsub()),
        p("lean_float_maximum", "Float.maximum", Definition, num::f_maximum()),
        p("lean_float_maximum_number", "Float.maximumNumber", Definition, num::f_maximum_number()),
        p("lean_float_minimum", "Float.minimum", Definition, num::f_minimum()),
        p("lean_float_minimum_number", "Float.minimumNumber", Definition, num::f_minimum_number()),
        p("lean_float_to_bits", "Float.toBits", Definition, num::f_to_bits()),
        p("lean_float_to_string", "Float.toString", Opaque, num::fto_string()),
        p("lean_float_to_uint64", "Float.toUInt64", Definition, num::fto_u64()),
        p("lean_float_to_uint8", "Float.toUInt8", Definition, num::fto_u8()),
        p("lean_float_to_usize", "Float.toUSize", Definition, num::fto_usize()),
        p("acos", "Float.acos", Opaque, num::facos()),
        p("acosh", "Float.acosh", Opaque, num::facosh()),
        p("asin", "Float.asin", Opaque, num::fasin()),
        p("asinh", "Float.asinh", Opaque, num::fasinh()),
        p("atan", "Float.atan", Opaque, num::fatan()),
        p("atan2", "Float.atan2", Opaque, num::fatan2()),
        p("atanh", "Float.atanh", Opaque, num::fatanh()),
        p("cbrt", "Float.cbrt", Opaque, num::fcbrt()),
        p("cos", "Float.cos", Opaque, num::fcos()),
        p("cosh", "Float.cosh", Opaque, num::fcosh()),
        p("exp2", "Float.exp2", Opaque, num::fexp2()),
        p("fma", "Float.fma", Definition, num::ffma()),
        p("lean_float_frexp", "Float.frExp", Opaque, num::ffrexp()),
        p("lean_float_isfinite", "Float.isFinite", Definition, num::fisfinite()),
        p("lean_float_isinf", "Float.isInf", Definition, num::fisinf()),
        p("lean_float_isnan", "Float.isNaN", Definition, num::fisnan()),
        p("lean_float_decLe", "Float.le", Definition, num::fle()),
        p("lean_float_decLt", "Float.lt", Definition, num::flt()),
        p("lean_float_of_bits", "Float.ofModel", Constructor, num::f_of_bits()),
        p("lean_float_scaleb", "Float.scaleB", Opaque, num::fscaleb()),
        p("sin", "Float.sin", Opaque, num::fsin()),
        p("sinh", "Float.sinh", Opaque, num::fsinh()),
        p("tan", "Float.tan", Opaque, num::ftan()),
        p("tanh", "Float.tanh", Opaque, num::ftanh()),
        p("lean_float_to_float32", "Float.toFloat32", Opaque, num::fto_float32()),
        p("lean_float_to_isize", "Float.toISize", Definition, num::fto_isize()),
        p("lean_float_to_int16", "Float.toInt16", Definition, num::fto_i16()),
        p("lean_float_to_int32", "Float.toInt32", Definition, num::fto_i32()),
        p("lean_float_to_int64", "Float.toInt64", Definition, num::fto_i64()),
        p("lean_float_to_int8", "Float.toInt8", Definition, num::fto_i8()),
        p("lean_float_to_bits", "Float.toModel", Definition, num::f_to_bits()),
        p("lean_float_to_uint16", "Float.toUInt16", Definition, num::fto_u16()),
        p("lean_float_to_uint32", "Float.toUInt32", Definition, num::fto_u32()),
        p("fabsf", "Float32.abs", Definition, num::f32_abs()),
        p("acosf", "Float32.acos", Opaque, num::f32_acos()),
        p("acoshf", "Float32.acosh", Opaque, num::f32_acosh()),
        p("lean_float32_add", "Float32.add", Definition, num::f32_add()),
        p("asinf", "Float32.asin", Opaque, num::f32_asin()),
        p("asinhf", "Float32.asinh", Opaque, num::f32_asinh()),
        p("atanf", "Float32.atan", Opaque, num::f32_atan()),
        p("atan2f", "Float32.atan2", Opaque, num::f32_atan2()),
        p("atanhf", "Float32.atanh", Opaque, num::f32_atanh()),
        p("lean_float32_beq", "Float32.beq", Definition, num::f32_beq()),
        p("cbrtf", "Float32.cbrt", Opaque, num::f32_cbrt()),
        p("ceilf", "Float32.ceil", Opaque, num::f32_ceil()),
        p("cosf", "Float32.cos", Opaque, num::f32_cos()),
        p("coshf", "Float32.cosh", Opaque, num::f32_cosh()),
        p("lean_float32_decLe", "Float32.decLe", Definition, num::f32_le()),
        p("lean_float32_decLt", "Float32.decLt", Definition, num::f32_lt()),
        p("lean_float32_div", "Float32.div", Definition, num::f32_div()),
        p("expf", "Float32.exp", Opaque, num::f32_exp()),
        p("exp2f", "Float32.exp2", Opaque, num::f32_exp2()),
        p("floorf", "Float32.floor", Opaque, num::f32_floor()),
        p("fmaf", "Float32.fma", Definition, num::f32_fma()),
        p("lean_float32_frexp", "Float32.frExp", Opaque, num::f32_frexp()),
        p("lean_float32_isfinite", "Float32.isFinite", Definition, num::f32_isfinite()),
        p("lean_float32_isinf", "Float32.isInf", Definition, num::f32_isinf()),
        p("lean_float32_isnan", "Float32.isNaN", Definition, num::f32_isnan()),
        p("lean_float32_decLe", "Float32.le", Definition, num::f32_le()),
        p("logf", "Float32.log", Opaque, num::f32_log()),
        p("log10f", "Float32.log10", Opaque, num::f32_log10()),
        p("log2f", "Float32.log2", Opaque, num::f32_log2()),
        p("lean_float32_decLt", "Float32.lt", Definition, num::f32_lt()),
        p("lean_float32_mul", "Float32.mul", Definition, num::f32_mul()),
        p("lean_float32_negate", "Float32.neg", Definition, num::f32_neg()),
        p("lean_float32_of_bits", "Float32.ofBits", Definition, num::f32_of_bits()),
        p("lean_float32_of_bits", "Float32.ofModel", Constructor, num::f32_of_bits()),
        p("powf", "Float32.pow", Opaque, num::f32_pow()),
        p("roundf", "Float32.round", Opaque, num::f32_round()),
        p("lean_float32_scaleb", "Float32.scaleB", Opaque, num::f32_scaleb()),
        p("sinf", "Float32.sin", Opaque, num::f32_sin()),
        p("sinhf", "Float32.sinh", Opaque, num::f32_sinh()),
        p("sqrtf", "Float32.sqrt", Definition, num::f32_sqrt()),
        p("lean_float32_sub", "Float32.sub", Definition, num::f32_sub()),
        p("tanf", "Float32.tan", Opaque, num::f32_tan()),
        p("tanhf", "Float32.tanh", Opaque, num::f32_tanh()),
        p("lean_float32_maximum", "Float32.maximum", Definition, num::f32_maximum()),
        p("lean_float32_maximum_number", "Float32.maximumNumber", Definition, num::f32_maximum_number()),
        p("lean_float32_minimum", "Float32.minimum", Definition, num::f32_minimum()),
        p("lean_float32_minimum_number", "Float32.minimumNumber", Definition, num::f32_minimum_number()),
        p("lean_float32_to_bits", "Float32.toBits", Definition, num::f32_to_bits()),
        p("lean_float32_to_float", "Float32.toFloat", Opaque, num::f32_to_float()),
        p("lean_float32_to_isize", "Float32.toISize", Definition, num::f32_to_isize()),
        p("lean_float32_to_int16", "Float32.toInt16", Definition, num::f32_to_i16()),
        p("lean_float32_to_int32", "Float32.toInt32", Definition, num::f32_to_i32()),
        p("lean_float32_to_int64", "Float32.toInt64", Definition, num::f32_to_i64()),
        p("lean_float32_to_int8", "Float32.toInt8", Definition, num::f32_to_i8()),
        p("lean_float32_to_bits", "Float32.toModel", Definition, num::f32_to_bits()),
        p("lean_float32_to_string", "Float32.toString", Opaque, num::f32_to_string()),
        p("lean_float32_to_uint16", "Float32.toUInt16", Definition, num::f32_to_u16()),
        p("lean_float32_to_uint32", "Float32.toUInt32", Definition, num::f32_to_u32()),
        p("lean_float32_to_uint64", "Float32.toUInt64", Definition, num::f32_to_u64()),
        p("lean_float32_to_uint8", "Float32.toUInt8", Definition, num::f32_to_u8()),
        p("lean_float32_to_usize", "Float32.toUSize", Definition, num::f32_to_usize()),
        p("lean_float_array_data", "FloatArray.data", Definition, string::fa_data()),
        p("lean_mk_empty_float_array", "FloatArray.emptyWithCapacity", Definition, string::fa_empty()),
        p("lean_float_array_fget", "FloatArray.get", Definition, string::fa_fget()),
        p("lean_float_array_get", "FloatArray.get!", Definition, string::fa_get()),
        t("lean_sarray_mark_linear", "FloatArray.markLinear", Definition, string::fa_mark_linear()),
        p("lean_float_array_mk", "FloatArray.mk", Constructor, string::fa_mk()),
        t("lean_sarray_propagate_mark", "FloatArray.propagateMark", Definition, string::fa_propagate_mark()),
        p("lean_float_array_push", "FloatArray.push", Definition, string::fa_push()),
        p("lean_float_array_fset", "FloatArray.set", Definition, string::fa_fset()),
        p("lean_float_array_set", "FloatArray.set!", Definition, string::fa_set()),
        p("lean_float_array_size", "FloatArray.size", Definition, string::fa_size()),
        p("lean_float_array_uget", "FloatArray.uget", Definition, string::fa_uget()),
        p("lean_float_array_uset", "FloatArray.uset", Definition, string::fa_uset()),
        p("lean_sarray_size", "FloatArray.usize", Definition, string::ba_usize()),
        t("lean_io_prim_handle_flush", "IO.FS.Handle.flush", Opaque, io::flush()),
        t("lean_io_prim_handle_get_line", "IO.FS.Handle.getLine", Opaque, io::get_line()),
        t("lean_io_prim_handle_is_tty", "IO.FS.Handle.isTty", Opaque, io::is_tty()),
        t("lean_io_prim_handle_lock", "IO.FS.Handle.lock", Opaque, io::handle_lock()),
        t("lean_io_prim_handle_mk", "IO.FS.Handle.mk", Opaque, io::handle_mk()),
        t("lean_io_prim_handle_put_str", "IO.FS.Handle.putStr", Opaque, io::put_str()),
        t("lean_io_prim_handle_read", "IO.FS.Handle.read", Opaque, io::read()),
        t("lean_io_prim_handle_rewind", "IO.FS.Handle.rewind", Opaque, io::rewind()),
        t("lean_io_prim_handle_truncate", "IO.FS.Handle.truncate", Opaque, io::truncate()),
        t("lean_io_prim_handle_try_lock", "IO.FS.Handle.tryLock", Opaque, io::handle_try_lock()),
        t("lean_io_prim_handle_unlock", "IO.FS.Handle.unlock", Opaque, io::handle_unlock()),
        t("lean_io_prim_handle_write", "IO.FS.Handle.write", Opaque, io::write()),
        t("lean_io_create_dir", "IO.FS.createDir", Opaque, io::create_dir()),
        t("lean_io_create_tempdir", "IO.FS.createTempDir", Opaque, io::create_temp_dir()),
        t("lean_io_create_tempfile", "IO.FS.createTempFile", Opaque, io::create_temp_file()),
        t("lean_io_hard_link", "IO.FS.hardLink", Opaque, io::hard_link()),
        t("lean_io_realpath", "IO.FS.realPath", Opaque, io::real_path()),
        t("lean_io_remove_dir", "IO.FS.removeDir", Opaque, io::remove_dir()),
        t("lean_io_remove_file", "IO.FS.removeFile", Opaque, io::remove_file()),
        t("lean_io_rename", "IO.FS.rename", Opaque, io::rename()),
        t("lean_io_rename_if_new", "IO.FS.renameIfNew", Opaque, io::rename_if_new()),
        t("lean_chmod", "IO.Prim.setAccessRights", Opaque, io::chmod()),
        t("lean_io_process_child_kill", "IO.Process.Child.kill", Opaque, io::child_kill()),
        t("lean_io_process_child_pid", "IO.Process.Child.pid", Opaque, io::child_pid_prim()),
        t("lean_io_process_child_take_stdin", "IO.Process.Child.takeStdin", Opaque, io::take_stdin()),
        t("lean_io_process_child_try_wait", "IO.Process.Child.tryWait", Opaque, io::child_try_wait()),
        t("lean_io_process_child_wait", "IO.Process.Child.wait", Opaque, io::child_wait()),
        t("lean_io_exit", "IO.Process.exit", Opaque, io::exit()),
        t("lean_io_force_exit", "IO.Process.forceExit", Opaque, io::force_exit()),
        t("lean_io_process_get_current_dir", "IO.Process.getCurrentDir", Opaque, io::process_current_dir()).observe(),
        t("lean_io_process_get_pid", "IO.Process.getPID", Opaque, io::get_pid()).observe(),
        t("lean_io_process_set_current_dir", "IO.Process.setCurrentDir", Opaque, io::set_current_dir()),
        t("lean_io_process_spawn", "IO.Process.spawn", Opaque, io::spawn()),
        t("lean_option_get_or_block", "_private.Init.System.Promise.0.IO.Option.getOrBlock!", Opaque, tasks::option_get_or_block()),
        t("lean_io_promise_new", "IO.Promise.new", Opaque, tasks::promise_new()),
        t("lean_io_promise_resolve", "IO.Promise.resolve", Opaque, tasks::promise_resolve()),
        t("lean_io_promise_result_opt", "IO.Promise.result?", Opaque, tasks::promise_result_opt()),
        t("lean_io_app_path", "IO.appPath", Opaque, io::app_path()).observe(),
        t("lean_io_cancel", "IO.cancel", Opaque, tasks::io_cancel()),
        t("lean_io_check_canceled", "IO.checkCanceled", Opaque, tasks::io_check_canceled()),
        t("lean_io_current_dir", "IO.currentDir", Opaque, io::current_dir()).observe(),
        t("lean_io_getenv", "IO.getEnv", Opaque, io::get_env()).observe(),
        t("lean_io_get_num_heartbeats", "IO.getNumHeartbeats", Opaque, sys::heartbeats()),
        t("lean_io_get_random_bytes", "IO.getRandomBytes", Opaque, sys::random_bytes()).observe(),
        t("lean_io_get_tid", "IO.getTID", Opaque, sys::get_tid()).observe(),
        t("lean_io_get_task_state", "IO.getTaskState", Opaque, tasks::io_task_state()),
        t("lean_io_initializing", "IO.initializing", Opaque, sys::initializing()).cell(),
        t("lean_io_mono_ms_now", "IO.monoMsNow", Opaque, sys::mono_ms()).observe(),
        t("lean_io_mono_nanos_now", "IO.monoNanosNow", Opaque, sys::mono_nanos()).observe(),
        t("lean_io_set_heartbeats", "IO.setNumHeartbeats", Opaque, sys::set_heartbeats()),
        t("lean_get_set_stderr", "IO.setStderr", Opaque, io::set_stderr()),
        t("lean_get_set_stdin", "IO.setStdin", Opaque, io::set_stdin()),
        t("lean_get_set_stdout", "IO.setStdout", Opaque, io::set_stdout()),
        t("lean_get_stderr", "IO.getStderr", Opaque, io::get_stderr()),
        t("lean_get_stdin", "IO.getStdin", Opaque, io::get_stdin()),
        t("lean_get_stdout", "IO.getStdout", Opaque, io::get_stdout()),
        t("lean_io_wait", "IO.wait", Opaque, tasks::io_wait()),
        t("lean_io_wait_any", "IO.waitAny", Opaque, tasks::io_wait_any()),
        p("lean_isize_abs", "ISize.abs", Definition, num::isize_::abs()),
        p("lean_isize_add", "ISize.add", Definition, num::isize_::add()),
        p("lean_isize_complement", "ISize.complement", Definition, num::isize_::complement()),
        p("lean_isize_dec_eq", "ISize.decEq", Definition, num::isize_::dec_eq()),
        p("lean_isize_dec_le", "ISize.decLe", Definition, num::isize_::dec_le()),
        p("lean_isize_dec_lt", "ISize.decLt", Definition, num::isize_::dec_lt()),
        p("lean_isize_div", "ISize.div", Definition, num::isize_::div()),
        p("lean_isize_land", "ISize.land", Definition, num::isize_::land()),
        p("lean_isize_lor", "ISize.lor", Definition, num::isize_::lor()),
        p("lean_isize_mod", "ISize.mod", Definition, num::isize_::modu()),
        p("lean_isize_mul", "ISize.mul", Definition, num::isize_::mul()),
        p("lean_isize_neg", "ISize.neg", Definition, num::isize_::neg()),
        p("lean_isize_of_int", "ISize.ofInt", Definition, num::isize_::of_int()),
        p("lean_isize_of_nat", "ISize.ofNat", Definition, num::isize_::of_nat()),
        p("lean_isize_shift_left", "ISize.shiftLeft", Definition, num::isize_::shl()),
        p("lean_isize_shift_right", "ISize.shiftRight", Definition, num::isize_::shr()),
        p("lean_isize_sub", "ISize.sub", Definition, num::isize_::sub()),
        p("lean_isize_to_float", "ISize.toFloat", Definition, num::isize_::to_float()),
        p("lean_isize_to_float32", "ISize.toFloat32", Definition, num::isize_::to_float32()),
        p("lean_isize_to_int", "ISize.toInt", Definition, num::isize_::to_int()),
        p("lean_isize_to_int16", "ISize.toInt16", Definition, num::isize_::to_i16()),
        p("lean_isize_to_int32", "ISize.toInt32", Definition, num::isize_::to_i32()),
        p("lean_isize_to_int64", "ISize.toInt64", Definition, num::isize_::to_u64()),
        p("lean_isize_to_int8", "ISize.toInt8", Definition, num::isize_::to_i8()),
        p("lean_isize_xor", "ISize.xor", Definition, num::isize_::xor()),
        p("lean_int_add", "Int.add", Definition, num::int_add()),
        p("lean_int_dec_eq", "Int.decEq", Definition, num::int_eq()),
        p("lean_int_dec_le", "Int.decLe", Definition, num::int_le()),
        p("lean_int_dec_lt", "Int.decLt", Definition, num::int_lt()),
        p("lean_int_dec_nonneg", "Int.decNonneg", Definition, num::int_dec_nonneg()),
        p("lean_int_div_exact", "Int.divExact", Definition, num::int_div_exact()),
        p("lean_int_ediv", "Int.ediv", Definition, num::int_ediv()),
        p("lean_int_emod", "Int.emod", Definition, num::int_emod()),
        p("lean_int_mul", "Int.mul", Definition, num::int_mul()),
        p("lean_nat_abs", "Int.natAbs", Definition, num::nat_abs()),
        p("lean_int_neg", "Int.neg", Definition, num::int_neg()),
        p("lean_int_neg_succ_of_nat", "Int.negSucc", Constructor, num::int_neg_succ()),
        p("lean_nat_to_int", "Int.ofNat", Constructor, num::nat_to_int()),
        p("lean_int_sub", "Int.sub", Definition, num::int_sub()),
        p("lean_int_div", "Int.tdiv", Definition, num::int_tdiv()),
        p("lean_int_trailing_zeros", "Int.trailingZeros", Definition, num::int_trailing_zeros()),
        p("lean_int_mod", "Int.tmod", Definition, num::int_tmod()),
        p("lean_int16_abs", "Int16.abs", Definition, num::i16_::abs()),
        p("lean_int16_add", "Int16.add", Definition, num::i16_::add()),
        p("lean_int16_complement", "Int16.complement", Definition, num::i16_::complement()),
        p("lean_int16_dec_eq", "Int16.decEq", Definition, num::i16_::dec_eq()),
        p("lean_int16_dec_le", "Int16.decLe", Definition, num::i16_::dec_le()),
        p("lean_int16_dec_lt", "Int16.decLt", Definition, num::i16_::dec_lt()),
        p("lean_int16_div", "Int16.div", Definition, num::i16_::div()),
        p("lean_int16_land", "Int16.land", Definition, num::i16_::land()),
        p("lean_int16_lor", "Int16.lor", Definition, num::i16_::lor()),
        p("lean_int16_mod", "Int16.mod", Definition, num::i16_::modu()),
        p("lean_int16_mul", "Int16.mul", Definition, num::i16_::mul()),
        p("lean_int16_neg", "Int16.neg", Definition, num::i16_::neg()),
        p("lean_int16_of_int", "Int16.ofInt", Definition, num::i16_::of_int()),
        p("lean_int16_of_nat", "Int16.ofNat", Definition, num::i16_::of_nat()),
        p("lean_int16_shift_left", "Int16.shiftLeft", Definition, num::i16_::shl()),
        p("lean_int16_shift_right", "Int16.shiftRight", Definition, num::i16_::shr()),
        p("lean_int16_sub", "Int16.sub", Definition, num::i16_::sub()),
        p("lean_int16_to_float", "Int16.toFloat", Definition, num::i16_::to_float()),
        p("lean_int16_to_float32", "Int16.toFloat32", Definition, num::i16_::to_float32()),
        p("lean_int16_to_isize", "Int16.toISize", Definition, num::i16_::to_usize()),
        p("lean_int16_to_int", "Int16.toInt", Definition, num::i16_::to_int()),
        p("lean_int16_to_int32", "Int16.toInt32", Definition, num::i16_::to_i32()),
        p("lean_int16_to_int64", "Int16.toInt64", Definition, num::i16_::to_u64()),
        p("lean_int16_to_int8", "Int16.toInt8", Definition, num::i16_::to_i8()),
        p("lean_int16_xor", "Int16.xor", Definition, num::i16_::xor()),
        p("lean_int32_abs", "Int32.abs", Definition, num::i32_::abs()),
        p("lean_int32_add", "Int32.add", Definition, num::i32_::add()),
        p("lean_int32_complement", "Int32.complement", Definition, num::i32_::complement()),
        p("lean_int32_dec_eq", "Int32.decEq", Definition, num::i32_::dec_eq()),
        p("lean_int32_dec_le", "Int32.decLe", Definition, num::i32_::dec_le()),
        p("lean_int32_dec_lt", "Int32.decLt", Definition, num::i32_::dec_lt()),
        p("lean_int32_div", "Int32.div", Definition, num::i32_::div()),
        p("lean_int32_land", "Int32.land", Definition, num::i32_::land()),
        p("lean_int32_lor", "Int32.lor", Definition, num::i32_::lor()),
        p("lean_int32_mod", "Int32.mod", Definition, num::i32_::modu()),
        p("lean_int32_mul", "Int32.mul", Definition, num::i32_::mul()),
        p("lean_int32_neg", "Int32.neg", Definition, num::i32_::neg()),
        p("lean_int32_of_int", "Int32.ofInt", Definition, num::i32_::of_int()),
        p("lean_int32_of_nat", "Int32.ofNat", Definition, num::i32_::of_nat()),
        p("lean_int32_shift_left", "Int32.shiftLeft", Definition, num::i32_::shl()),
        p("lean_int32_shift_right", "Int32.shiftRight", Definition, num::i32_::shr()),
        p("lean_int32_sub", "Int32.sub", Definition, num::i32_::sub()),
        p("lean_int32_to_float", "Int32.toFloat", Definition, num::i32_::to_float()),
        p("lean_int32_to_float32", "Int32.toFloat32", Definition, num::i32_::to_float32()),
        p("lean_int32_to_isize", "Int32.toISize", Definition, num::i32_::to_usize()),
        p("lean_int32_to_int", "Int32.toInt", Definition, num::i32_::to_int()),
        p("lean_int32_to_int16", "Int32.toInt16", Definition, num::i32_::to_i16()),
        p("lean_int32_to_int64", "Int32.toInt64", Definition, num::i32_::to_u64()),
        p("lean_int32_to_int8", "Int32.toInt8", Definition, num::i32_::to_i8()),
        p("lean_int32_xor", "Int32.xor", Definition, num::i32_::xor()),
        p("lean_int64_abs", "Int64.abs", Definition, num::i64_::abs()),
        p("lean_int64_add", "Int64.add", Definition, num::i64_::add()),
        p("lean_int64_complement", "Int64.complement", Definition, num::i64_::complement()),
        p("lean_int64_dec_eq", "Int64.decEq", Definition, num::i64_::dec_eq()),
        p("lean_int64_dec_le", "Int64.decLe", Definition, num::i64_::dec_le()),
        p("lean_int64_dec_lt", "Int64.decLt", Definition, num::i64_::dec_lt()),
        p("lean_int64_div", "Int64.div", Definition, num::i64_::div()),
        p("lean_int64_land", "Int64.land", Definition, num::i64_::land()),
        p("lean_int64_lor", "Int64.lor", Definition, num::i64_::lor()),
        p("lean_int64_mod", "Int64.mod", Definition, num::i64_::modu()),
        p("lean_int64_mul", "Int64.mul", Definition, num::i64_::mul()),
        p("lean_int64_neg", "Int64.neg", Definition, num::i64_::neg()),
        p("lean_int64_of_int", "Int64.ofInt", Definition, num::i64_::of_int()),
        p("lean_int64_of_nat", "Int64.ofNat", Definition, num::i64_::of_nat()),
        p("lean_int64_shift_left", "Int64.shiftLeft", Definition, num::i64_::shl()),
        p("lean_int64_shift_right", "Int64.shiftRight", Definition, num::i64_::shr()),
        p("lean_int64_sub", "Int64.sub", Definition, num::i64_::sub()),
        p("lean_int64_to_float", "Int64.toFloat", Definition, num::i64_::to_float()),
        p("lean_int64_to_float32", "Int64.toFloat32", Definition, num::i64_::to_float32()),
        p("lean_int64_to_isize", "Int64.toISize", Definition, num::i64_::to_usize()),
        p("lean_int64_to_int_sint", "Int64.toInt", Definition, num::i64_::to_int()),
        p("lean_int64_to_int16", "Int64.toInt16", Definition, num::i64_::to_i16()),
        p("lean_int64_to_int32", "Int64.toInt32", Definition, num::i64_::to_i32()),
        p("lean_int64_to_int8", "Int64.toInt8", Definition, num::i64_::to_i8()),
        p("lean_int64_xor", "Int64.xor", Definition, num::i64_::xor()),
        p("lean_int8_abs", "Int8.abs", Definition, num::i8_::abs()),
        p("lean_int8_add", "Int8.add", Definition, num::i8_::add()),
        p("lean_int8_complement", "Int8.complement", Definition, num::i8_::complement()),
        p("lean_int8_dec_eq", "Int8.decEq", Definition, num::i8_::dec_eq()),
        p("lean_int8_dec_le", "Int8.decLe", Definition, num::i8_::dec_le()),
        p("lean_int8_dec_lt", "Int8.decLt", Definition, num::i8_::dec_lt()),
        p("lean_int8_div", "Int8.div", Definition, num::i8_::div()),
        p("lean_int8_land", "Int8.land", Definition, num::i8_::land()),
        p("lean_int8_lor", "Int8.lor", Definition, num::i8_::lor()),
        p("lean_int8_mod", "Int8.mod", Definition, num::i8_::modu()),
        p("lean_int8_mul", "Int8.mul", Definition, num::i8_::mul()),
        p("lean_int8_neg", "Int8.neg", Definition, num::i8_::neg()),
        p("lean_int8_of_int", "Int8.ofInt", Definition, num::i8_::of_int()),
        p("lean_int8_of_nat", "Int8.ofNat", Definition, num::i8_::of_nat()),
        p("lean_int8_shift_left", "Int8.shiftLeft", Definition, num::i8_::shl()),
        p("lean_int8_shift_right", "Int8.shiftRight", Definition, num::i8_::shr()),
        p("lean_int8_sub", "Int8.sub", Definition, num::i8_::sub()),
        p("lean_int8_to_float", "Int8.toFloat", Definition, num::i8_::to_float()),
        p("lean_int8_to_float32", "Int8.toFloat32", Definition, num::i8_::to_float32()),
        p("lean_int8_to_isize", "Int8.toISize", Definition, num::i8_::to_usize()),
        p("lean_int8_to_int", "Int8.toInt", Definition, num::i8_::to_int()),
        p("lean_int8_to_int16", "Int8.toInt16", Definition, num::i8_::to_i16()),
        p("lean_int8_to_int32", "Int8.toInt32", Definition, num::i8_::to_i32()),
        p("lean_int8_to_int64", "Int8.toInt64", Definition, num::i8_::to_u64()),
        p("lean_int8_xor", "Int8.xor", Definition, num::i8_::xor()),
        p("lean_uint8_to_uint64", "Lean.BinderInfo.toUInt64", Definition, num::u8_::to_u64()),
        t("lean_compacted_region_free", "Lean.CompactedRegion.free", Opaque, compacted::free()),
        t("lean_compacted_region_read", "Lean.CompactedRegion.read", Opaque, compacted::read()),
        t("lean_compacted_region_save", "Lean.CompactedRegion.save", Opaque, compacted::save()),
        t("lean_dynlib_symbol_run_as_init", "Lean.Dynlib.Symbol.runAsInit", Opaque, sys::dynlib_run_as_init()),
        t("lean_dynlib_get", "Lean.Dynlib.get?", Opaque, sys::dynlib_get()),
        t("lean_dynlib_load", "Lean.Dynlib.load", Opaque, sys::dynlib_load()),
        p("lean_internal_has_llvm_backend", "Lean.Internal.hasLLVMBackend", Opaque, sys::konst_false()),
        p("lean_internal_is_stage0", "Lean.Internal.isStage0", Opaque, sys::konst_false()),
        t("lean_llvm_get_value_name2", "Lean.LLVM.Value.getName", Opaque, llvm::unavailable_usize_usize_void__object()),
        t("lean_llvm_add_attribute_at_index", "Lean.LLVM.addAttributeAtIndex", Opaque, llvm::unavailable_usize_usize_u64_usize_void__tagged()),
        t("lean_llvm_add_case", "Lean.LLVM.addCase", Opaque, llvm::unavailable_usize_usize_usize_usize_void__tagged()),
        t("lean_llvm_add_function", "Lean.LLVM.addFunction", Opaque, llvm::unavailable_usize_usize_bobject_usize_void__usize()),
        t("lean_llvm_add_global", "Lean.LLVM.addGlobal", Opaque, llvm::unavailable_usize_usize_bobject_usize_void__usize()),
        t("lean_llvm_append_basic_block_in_context", "Lean.LLVM.appendBasicBlockInContext", Opaque, llvm::unavailable_usize_usize_bobject_void__usize()),
        t("lean_llvm_array_type", "Lean.LLVM.arrayType", Opaque, llvm::unavailable_usize_usize_u64_void__usize()),
        t("lean_llvm_build_add", "Lean.LLVM.buildAdd", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_alloca", "Lean.LLVM.buildAlloca", Opaque, llvm::unavailable_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_br", "Lean.LLVM.buildBr", Opaque, llvm::unavailable_usize_usize_usize_void__usize()),
        t("lean_llvm_build_call2", "Lean.LLVM.buildCall2", Opaque, llvm::unavailable_usize_usize_usize_usize_bobject_object_void__usize()),
        t("lean_llvm_build_cond_br", "Lean.LLVM.buildCondBr", Opaque, llvm::unavailable_usize_usize_usize_usize_usize_void__usize()),
        t("lean_llvm_build_gep2", "Lean.LLVM.buildGEP2", Opaque, llvm::unavailable_usize_usize_usize_usize_bobject_object_void__usize()),
        t("lean_llvm_build_global_string", "Lean.LLVM.buildGlobalString", Opaque, llvm::unavailable_usize_usize_bobject_object_void__usize()),
        t("lean_llvm_build_icmp", "Lean.LLVM.buildICmp", Opaque, llvm::unavailable_usize_usize_u64_usize_usize_object_void__usize()),
        t("lean_llvm_build_inbounds_gep2", "Lean.LLVM.buildInBoundsGEP2", Opaque, llvm::unavailable_usize_usize_usize_usize_bobject_object_void__usize()),
        t("lean_llvm_build_load2", "Lean.LLVM.buildLoad2", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_mul", "Lean.LLVM.buildMul", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_not", "Lean.LLVM.buildNot", Opaque, llvm::unavailable_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_ptr_to_int", "Lean.LLVM.buildPtrToInt", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_ret", "Lean.LLVM.buildRet", Opaque, llvm::unavailable_usize_usize_usize_void__usize()),
        t("lean_llvm_build_sext", "Lean.LLVM.buildSext", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_sext_or_trunc", "Lean.LLVM.buildSextOrTrunc", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_store", "Lean.LLVM.buildStore", Opaque, llvm::unavailable_usize_usize_usize_usize_void__tagged()),
        t("lean_llvm_build_sub", "Lean.LLVM.buildSub", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_build_switch", "Lean.LLVM.buildSwitch", Opaque, llvm::unavailable_usize_usize_usize_usize_u64_void__usize()),
        t("lean_llvm_build_unreachable", "Lean.LLVM.buildUnreachable", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_build_zext", "Lean.LLVM.buildZext", Opaque, llvm::unavailable_usize_usize_usize_usize_object_void__usize()),
        t("lean_llvm_clear_insertion_position", "Lean.LLVM.clearInsertionPosition", Opaque, llvm::unavailable_erased_tobject_usize_void__tagged()),
        t("lean_llvm_const_array", "Lean.LLVM.constArray", Opaque, llvm::unavailable_usize_usize_bobject_void__usize()),
        t("lean_llvm_const_int", "Lean.LLVM.constInt", Opaque, llvm::unavailable_usize_usize_u64_u8_void__usize()),
        t("lean_llvm_const_pointer_null", "Lean.LLVM.constPointerNull", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_const_string", "Lean.LLVM.constString", Opaque, llvm::unavailable_usize_bobject_void__usize()),
        t("lean_llvm_count_basic_blocks", "Lean.LLVM.countBasicBlocks", Opaque, llvm::unavailable_usize_usize_void__u64()),
        t("llvm_count_params", "Lean.LLVM.countParams", Opaque, llvm::unavailable_usize_usize_void__u64()),
        t("lean_llvm_create_builder_in_context", "Lean.LLVM.createBuilderInContext", Opaque, llvm::unavailable_usize_void__usize()),
        t("lean_llvm_create_context", "Lean.LLVM.createContext", Opaque, llvm::unavailable_void__usize()),
        t("lean_llvm_create_memory_buffer_with_contents_of_file", "Lean.LLVM.createMemoryBufferWithContentsOfFile", Opaque, llvm::unavailable_usize_bobject_void__usize()),
        t("lean_llvm_create_module", "Lean.LLVM.createModule", Opaque, llvm::unavailable_usize_bobject_void__usize()),
        t("lean_llvm_create_string_attribute", "Lean.LLVM.createStringAttribute", Opaque, llvm::unavailable_usize_object_object_void__usize()),
        t("lean_llvm_create_target_machine", "Lean.LLVM.createTargetMachine", Opaque, llvm::unavailable_usize_usize_bobject_bobject_bobject_void__usize()),
        t("lean_llvm_dispose_module", "Lean.LLVM.disposeModule", Opaque, llvm::unavailable_usize_usize_void__tagged()),
        t("lean_llvm_dispose_target_machine", "Lean.LLVM.disposeTargetMachine", Opaque, llvm::unavailable_usize_usize_void__tagged()),
        t("lean_llvm_double_type_in_context", "Lean.LLVM.doubleTypeInContext", Opaque, llvm::unavailable_usize_void__usize()),
        t("lean_llvm_float_type_in_context", "Lean.LLVM.floatTypeInContext", Opaque, llvm::unavailable_usize_void__usize()),
        t("lean_llvm_function_type", "Lean.LLVM.functionType", Opaque, llvm::unavailable_usize_usize_bobject_u8_void__usize()),
        t("lean_llvm_get_basic_block_parent", "Lean.LLVM.getBasicBlockParent", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_get_default_target_triple", "Lean.LLVM.getDefaultTargetTriple", Opaque, llvm::unavailable_void__object()),
        t("lean_llvm_get_entry_basic_block", "Lean.LLVM.getEntryBasicBlock", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_get_first_function", "Lean.LLVM.getFirstFunction", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_get_first_global", "Lean.LLVM.getFirstGlobal", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_get_first_instruction", "Lean.LLVM.getFirstInstruction", Opaque, llvm::unavailable_usize_usize_void__tobject()),
        t("lean_llvm_get_insert_block", "Lean.LLVM.getInsertBlock", Opaque, llvm::unavailable_erased_tobject_usize_void__usize()),
        t("lean_llvm_get_named_function", "Lean.LLVM.getNamedFunction", Opaque, llvm::unavailable_usize_usize_bobject_void__tobject()),
        t("lean_llvm_get_named_global", "Lean.LLVM.getNamedGlobal", Opaque, llvm::unavailable_usize_usize_bobject_void__tobject()),
        t("lean_llvm_get_next_function", "Lean.LLVM.getNextFunction", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_get_next_global", "Lean.LLVM.getNextGlobal", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("llvm_get_param", "Lean.LLVM.getParam", Opaque, llvm::unavailable_usize_usize_u64_void__usize()),
        t("lean_llvm_get_target_from_triple", "Lean.LLVM.getTargetFromTriple", Opaque, llvm::unavailable_usize_bobject_void__usize()),
        t("lean_llvm_get_undef", "Lean.LLVM.getUndef", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_int_type_in_context", "Lean.LLVM.intTypeInContext", Opaque, llvm::unavailable_usize_u64_void__usize()),
        t("llvm_is_declaration", "Lean.LLVM.isDeclaration", Opaque, llvm::unavailable_usize_usize_void__u8()),
        t("lean_llvm_link_modules", "Lean.LLVM.linkModules", Opaque, llvm::unavailable_usize_usize_usize_void__tagged()),
        t("lean_llvm_initialize_target_info", "Lean.LLVM.llvmInitializeTargetInfo", Opaque, llvm::initialize_target_info()),
        t("lean_llvm_module_to_string", "Lean.LLVM.moduleToString", Opaque, llvm::unavailable_usize_usize_void__object()),
        t("lean_llvm_opaque_pointer_type_in_context", "Lean.LLVM.opaquePointerTypeInContext", Opaque, llvm::unavailable_usize_u64_void__usize()),
        t("lean_llvm_parse_bitcode", "Lean.LLVM.parseBitcode", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_pointer_type", "Lean.LLVM.pointerType", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_position_builder_at_end", "Lean.LLVM.positionBuilderAtEnd", Opaque, llvm::unavailable_erased_tobject_usize_usize_void__tagged()),
        t("lean_llvm_position_builder_before", "Lean.LLVM.positionBuilderBefore", Opaque, llvm::unavailable_usize_usize_usize_void__tagged()),
        t("lean_llvm_print_module_to_file", "Lean.LLVM.printModuletoFile", Opaque, llvm::unavailable_usize_usize_bobject_void__tagged()),
        t("lean_llvm_print_module_to_string", "Lean.LLVM.printModuletoString", Opaque, llvm::unavailable_usize_usize_void__object()),
        t("lean_llvm_set_dll_storage_class", "Lean.LLVM.setDLLStorageClass", Opaque, llvm::unavailable_usize_usize_u64_void__tagged()),
        t("lean_llvm_set_initializer", "Lean.LLVM.setInitializer", Opaque, llvm::unavailable_usize_usize_usize_void__tagged()),
        t("lean_llvm_set_linkage", "Lean.LLVM.setLinkage", Opaque, llvm::unavailable_usize_usize_u64_void__tagged()),
        t("lean_llvm_set_tail_call", "Lean.LLVM.setTailCall", Opaque, llvm::unavailable_usize_usize_u8_void__tagged()),
        t("lean_llvm_set_visibility", "Lean.LLVM.setVisibility", Opaque, llvm::unavailable_usize_usize_u64_void__tagged()),
        t("lean_llvm_target_machine_emit_to_file", "Lean.LLVM.targetMachineEmitToFile", Opaque, llvm::unavailable_usize_usize_usize_bobject_u64_void__tagged()),
        t("lean_llvm_type_of", "Lean.LLVM.typeOf", Opaque, llvm::unavailable_usize_usize_void__usize()),
        t("lean_llvm_verify_module", "Lean.LLVM.verifyModule", Opaque, llvm::unavailable_usize_usize_void__tobject()),
        t("lean_llvm_void_type_in_context", "Lean.LLVM.voidType", Opaque, llvm::unavailable_usize_void__usize()),
        t("lean_llvm_write_bitcode_to_file", "Lean.LLVM.writeBitcodeToFile", Opaque, llvm::unavailable_usize_usize_bobject_void__tagged()),
        ps("lean_name_eq", Definition, sys::name_eq()),
        p("lean_closure_max_args", "Lean.closureMaxArgsFn", Opaque, sys::closure_max_args()),
        t("lean_display_cumulative_profiling_times", "Lean.displayCumulativeProfilingTimes", Opaque, sys::display_cumulative_profiling_times()),
        p("lean_get_githash", "Lean.getGithash", Opaque, sys::githash()),
        p("lean_get_max_ctor_num_objs", "Lean.getMaxCtorNumObjs", Opaque, sys::max_ctor_num_objs()),
        p("lean_obj_tag_nat", "getObjTagNat", Opaque, sys::obj_tag_nat()),
        p("lean_get_max_ctor_scalars_size", "Lean.getMaxCtorScalarsSize", Opaque, sys::max_ctor_scalars_size()),
        p("lean_get_max_ctor_tag", "Lean.getMaxCtorTag", Opaque, sys::max_ctor_tag()),
        p("lean_get_usize_size", "Lean.getUSizeSize", Opaque, sys::word_bits()),
        t("lean_libuv_version", "Lean.libUVVersionFn", Opaque, sys::libuv_version()),
        p("lean_max_small_nat", "Lean.maxSmallNatFn", Opaque, sys::max_small_nat()),
        p("lean_nat_hash", "Lean.Literal.natHash", Opaque, num::nat_hash()),
        t("lean_openssl_linked_version", "Lean.openSSLLinkedVersionFn", Opaque, sys::openssl_linked_version()),
        t("lean_openssl_version", "Lean.openSSLVersionFn", Opaque, sys::openssl_version()),
        t("lean_profileit", "Lean.profileit", Definition, sys::profileit()),
        p("lean_version_get_is_release", "Lean.version.getIsRelease", Opaque, sys::version_is_release()),
        p("lean_version_get_special_desc", "Lean.version.getSpecialDesc", Opaque, sys::version_special_desc()),
        p("lean_nat_add", "Nat.add", Definition, num::nat_add()),
        p("lean_nat_dec_eq", "Nat.beq", Definition, num::nat_eq()),
        p("lean_nat_dec_le", "Nat.ble", Definition, num::nat_le()),
        p("lean_nat_dec_eq", "Nat.decEq", Definition, num::nat_eq()),
        p("lean_nat_dec_le", "Nat.decLe", Definition, num::nat_le()),
        p("lean_nat_dec_lt", "Nat.decLt", Definition, num::nat_lt()),
        p("lean_nat_div", "Nat.div", Definition, num::nat_div()),
        p("lean_nat_div_exact", "Nat.divExact", Definition, num::nat_div_exact()),
        p("lean_nat_extended_gcd", "Nat.extendedGcd", Definition, num::nat_extended_gcd()),
        p("lean_nat_gcd", "Nat.gcd", Definition, num::nat_gcd()),
        p("lean_nat_land", "Nat.land", Definition, num::nat_land()),
        p("lean_nat_log2", "Nat.log2", Definition, num::nat_log2()),
        p("lean_nat_trailing_zeros", "Nat.trailingZeros", Definition, num::nat_trailing_zeros()),
        p("lean_nat_lor", "Nat.lor", Definition, num::nat_lor()),
        p("lean_nat_mod", "Nat.mod", Definition, num::nat_mod()),
        p("lean_nat_mul", "Nat.mul", Definition, num::nat_mul()),
        p("lean_nat_pow", "Nat.pow", Definition, num::nat_pow()),
        p("lean_nat_powmod", "Nat.powMod", Definition, num::nat_powmod()),
        p("lean_nat_pred", "Nat.pred", Definition, num::nat_pred()),
        p("lean_nat_shiftl", "Nat.shiftLeft", Definition, num::nat_shiftl()),
        p("lean_nat_shiftr", "Nat.shiftRight", Definition, num::nat_shiftr()),
        p("lean_nat_sub", "Nat.sub", Definition, num::nat_sub()),
        p("lean_nat_lxor", "Nat.xor", Definition, num::nat_xor()),
        t("lean_runtime_deep_copy", "Runtime.deepCopy", Definition, io::runtime_deep_copy()),
        p("lean_runtime_forget", "Runtime.forget", Definition, sys::forget()),
        p("lean_runtime_hold", "Runtime.hold", Definition, sys::hold()),
        t("lean_runtime_mark_multi_threaded", "Runtime.markMultiThreaded", Definition, sys::mark_multi_threaded()),
        t("lean_runtime_mark_persistent", "Runtime.markPersistent", Definition, sys::runtime_mark_persistent()),
        t("lean_st_ref_get", "ST.Prim.Ref.get", Opaque, sys::ref_get()).cell(),
        p("lean_st_ref_ptr_eq", "ST.Prim.Ref.ptrEq", Opaque, sys::ref_ptr_eq()),
        t("lean_st_ref_put", "ST.Prim.Ref.put", Opaque, sys::ref_put()).cell(),
        t("lean_st_ref_swap", "ST.Prim.Ref.swap", Opaque, sys::ref_swap()).cell(),
        t("lean_st_ref_take", "ST.Prim.Ref.take", Opaque, sys::ref_take()).cell(),
        t("lean_st_mk_ref", "ST.Prim.mkRef", Opaque, sys::ref_mk()).cell(),
        t("lean_sharecommon_eq", "ShareCommon.Object.eq", Opaque, sys::share_common_eq()),
        t("lean_sharecommon_hash", "ShareCommon.Object.hash", Opaque, sys::share_common_hash()),
        t("lean_state_sharecommon", "ShareCommon.State.shareCommon", Definition, sys::share_common_state()),
        t("lean_sharecommon_quick", "ShareCommon.shareCommon'", Definition, sys::share_common_quick()),
        t("lean_io_basemutex_lock", "Std.BaseMutex.lock", Opaque, tasks::mutex_lock()),
        t("lean_io_basemutex_new", "Std.BaseMutex.new", Opaque, tasks::mutex_new()).cell(),
        t("lean_io_basemutex_try_lock", "Std.BaseMutex.tryLock", Opaque, tasks::mutex_try_lock()),
        t("lean_io_basemutex_unlock", "Std.BaseMutex.unlock", Opaque, tasks::mutex_unlock()),
        t("lean_io_baserecmutex_lock", "Std.BaseRecursiveMutex.lock", Opaque, tasks::recmutex_lock()),
        t("lean_io_baserecmutex_new", "Std.BaseRecursiveMutex.new", Opaque, tasks::mutex_new()).cell(),
        t("lean_io_baserecmutex_try_lock", "Std.BaseRecursiveMutex.tryLock", Opaque, tasks::recmutex_try_lock()),
        t("lean_io_baserecmutex_unlock", "Std.BaseRecursiveMutex.unlock", Opaque, tasks::recmutex_unlock()),
        t("lean_io_basesharedmutex_new", "Std.BaseSharedMutex.new", Opaque, tasks::mutex_new()).cell(),
        t("lean_io_basesharedmutex_read", "Std.BaseSharedMutex.read", Opaque, tasks::shared_read()),
        t("lean_io_basesharedmutex_try_read", "Std.BaseSharedMutex.tryRead", Opaque, tasks::shared_try_read()),
        t("lean_io_basesharedmutex_try_write", "Std.BaseSharedMutex.tryWrite", Opaque, tasks::shared_try_write()),
        t("lean_io_basesharedmutex_unlock_read", "Std.BaseSharedMutex.unlockRead", Opaque, tasks::shared_unlock_read()),
        t("lean_io_basesharedmutex_unlock_write", "Std.BaseSharedMutex.unlockWrite", Opaque, tasks::shared_unlock_write()),
        t("lean_io_basesharedmutex_write", "Std.BaseSharedMutex.write", Opaque, tasks::shared_write()),
        t("lean_io_condvar_new", "Std.Condvar.new", Opaque, tasks::condvar_new()).cell(),
        t("lean_io_condvar_notify_all", "Std.Condvar.notifyAll", Opaque, tasks::condvar_notify_all()),
        t("lean_io_condvar_notify_one", "Std.Condvar.notifyOne", Opaque, tasks::condvar_notify_one()),
        t("lean_io_condvar_wait", "Std.Condvar.wait", Opaque, tasks::condvar_wait()),
        t("lean_uv_dns_get_info", "Std.Internal.UV.DNS.getAddrInfo", Opaque, uv::dns::get_addr_info()),
        t("lean_uv_dns_get_name", "Std.Internal.UV.DNS.getNameInfo", Opaque, uv::dns::get_name_info()),
        t("lean_uv_event_loop_alive", "Std.Internal.UV.Loop.alive", Opaque, uv::loop_alive()),
        t("lean_uv_event_loop_configure", "Std.Internal.UV.Loop.configure", Opaque, uv::loop_configure()),
        t("lean_uv_signal_cancel", "Std.Internal.UV.Signal.cancel", Opaque, uv::signal::signal_cancel()),
        t("lean_uv_signal_mk", "Std.Internal.UV.Signal.mk", Opaque, uv::signal::signal_mk()),
        t("lean_uv_signal_next", "Std.Internal.UV.Signal.next", Opaque, uv::signal::signal_next()),
        t("lean_uv_signal_stop", "Std.Internal.UV.Signal.stop", Opaque, uv::signal::signal_stop()),
        t("lean_uv_get_available_memory", "Std.Internal.UV.System.availableMemory", Opaque, uv::system::available_memory()),
        t("lean_uv_chdir", "Std.Internal.UV.System.chdir", Opaque, uv::system::chdir()),
        t("lean_uv_get_constrained_memory", "Std.Internal.UV.System.constrainedMemory", Opaque, uv::system::constrained_memory()),
        t("lean_uv_cpu_info", "Std.Internal.UV.System.cpuInfo", Opaque, uv::system::cpu_info()),
        t("lean_uv_cwd", "Std.Internal.UV.System.cwd", Opaque, uv::system::cwd()),
        t("lean_uv_exepath", "Std.Internal.UV.System.exePath", Opaque, uv::system::exepath()),
        t("lean_uv_get_free_memory", "Std.Internal.UV.System.freeMemory", Opaque, uv::system::free_memory()),
        t("lean_uv_get_process_title", "Std.Internal.UV.System.getProcessTitle", Opaque, uv::system::get_process_title()),
        t("lean_uv_getrusage", "Std.Internal.UV.System.getrusage", Opaque, uv::system::getrusage()),
        t("lean_uv_hrtime", "Std.Internal.UV.System.hrtime", Opaque, uv::system::hrtime()),
        t("lean_uv_os_environ", "Std.Internal.UV.System.osEnviron", Opaque, uv::system::os_environ()),
        t("lean_uv_os_get_group", "Std.Internal.UV.System.osGetGroup", Opaque, uv::system::os_get_group()),
        t("lean_uv_os_gethostname", "Std.Internal.UV.System.osGetHostname", Opaque, uv::system::os_gethostname()),
        t("lean_uv_os_get_passwd", "Std.Internal.UV.System.osGetPasswd", Opaque, uv::system::os_get_passwd()),
        t("lean_uv_os_getpid", "Std.Internal.UV.System.osGetPid", Opaque, uv::system::os_getpid()),
        t("lean_uv_os_getppid", "Std.Internal.UV.System.osGetPpid", Opaque, uv::system::os_getppid()),
        t("lean_uv_os_getpriority", "Std.Internal.UV.System.osGetPriority", Opaque, uv::system::os_getpriority()),
        t("lean_uv_os_getenv", "Std.Internal.UV.System.osGetenv", Opaque, uv::system::os_getenv()),
        t("lean_uv_os_homedir", "Std.Internal.UV.System.osHomedir", Opaque, uv::system::os_homedir()),
        t("lean_uv_os_setpriority", "Std.Internal.UV.System.osSetPriority", Opaque, uv::system::os_setpriority()),
        t("lean_uv_os_setenv", "Std.Internal.UV.System.osSetenv", Opaque, uv::system::os_setenv()),
        t("lean_uv_os_tmpdir", "Std.Internal.UV.System.osTmpdir", Opaque, uv::system::os_tmpdir()),
        t("lean_uv_os_uname", "Std.Internal.UV.System.osUname", Opaque, uv::system::os_uname()),
        t("lean_uv_os_unsetenv", "Std.Internal.UV.System.osUnsetenv", Opaque, uv::system::os_unsetenv()),
        t("lean_uv_random", "Std.Internal.UV.System.random", Opaque, uv::system::random()),
        t("lean_uv_set_process_title", "Std.Internal.UV.System.setProcessTitle", Opaque, uv::system::set_process_title()),
        t("lean_uv_get_total_memory", "Std.Internal.UV.System.totalMemory", Opaque, uv::system::total_memory()),
        t("lean_uv_uptime", "Std.Internal.UV.System.uptime", Opaque, uv::system::uptime()),
        t("lean_uv_tcp_accept", "Std.Internal.UV.TCP.Socket.accept", Opaque, uv::tcp::tcp_accept()),
        t("lean_uv_tcp_wait_acceptable", "Std.Internal.UV.TCP.Socket.waitAcceptable", Opaque, uv::tcp::tcp_wait_acceptable()),
        t("lean_uv_tcp_bind", "Std.Internal.UV.TCP.Socket.bind", Opaque, uv::tcp::tcp_bind()),
        t("lean_uv_tcp_cancel_accept", "Std.Internal.UV.TCP.Socket.cancelAccept", Opaque, uv::tcp::tcp_cancel_accept()),
        t("lean_uv_tcp_cancel_recv", "Std.Internal.UV.TCP.Socket.cancelRecv", Opaque, uv::tcp::tcp_cancel_recv()),
        t("lean_uv_tcp_connect", "Std.Internal.UV.TCP.Socket.connect", Opaque, uv::tcp::tcp_connect()),
        t("lean_uv_tcp_getpeername", "Std.Internal.UV.TCP.Socket.getPeerName", Opaque, uv::tcp::tcp_getpeername()),
        t("lean_uv_tcp_getsockname", "Std.Internal.UV.TCP.Socket.getSockName", Opaque, uv::tcp::tcp_getsockname()),
        t("lean_uv_tcp_keepalive", "Std.Internal.UV.TCP.Socket.keepAlive", Opaque, uv::tcp::tcp_keepalive()),
        t("lean_uv_tcp_listen", "Std.Internal.UV.TCP.Socket.listen", Opaque, uv::tcp::tcp_listen()),
        t("lean_uv_tcp_new", "Std.Internal.UV.TCP.Socket.new", Opaque, uv::tcp::tcp_new()),
        t("lean_uv_tcp_nodelay", "Std.Internal.UV.TCP.Socket.noDelay", Opaque, uv::tcp::tcp_nodelay()),
        t("lean_uv_tcp_recv", "Std.Internal.UV.TCP.Socket.recv?", Opaque, uv::tcp::tcp_recv()),
        t("lean_uv_tcp_send", "Std.Internal.UV.TCP.Socket.send", Opaque, uv::tcp::tcp_send()),
        t("lean_uv_tcp_close", "Std.Internal.UV.TCP.Socket.close", Opaque, uv::tcp::tcp_close()),
        t("lean_uv_tcp_shutdown", "Std.Internal.UV.TCP.Socket.shutdown", Opaque, uv::tcp::tcp_shutdown()),
        t("lean_uv_tcp_try_accept", "Std.Internal.UV.TCP.Socket.tryAccept", Opaque, uv::tcp::tcp_try_accept()),
        t("lean_uv_tcp_wait_readable", "Std.Internal.UV.TCP.Socket.waitReadable", Opaque, uv::tcp::tcp_wait_readable()),
        t("lean_uv_timer_cancel", "Std.Internal.UV.Timer.cancel", Opaque, uv::timer::timer_cancel()),
        t("lean_uv_timer_mk", "Std.Internal.UV.Timer.mk", Opaque, uv::timer::timer_mk()),
        t("lean_uv_timer_next", "Std.Internal.UV.Timer.next", Opaque, uv::timer::timer_next()),
        t("lean_uv_timer_reset", "Std.Internal.UV.Timer.reset", Opaque, uv::timer::timer_reset()),
        t("lean_uv_timer_stop", "Std.Internal.UV.Timer.stop", Opaque, uv::timer::timer_stop()),
        t("lean_uv_udp_bind", "Std.Internal.UV.UDP.Socket.bind", Opaque, uv::udp::udp_bind()),
        t("lean_uv_udp_cancel_recv", "Std.Internal.UV.UDP.Socket.cancelRecv", Opaque, uv::udp::udp_cancel_recv()),
        t("lean_uv_udp_connect", "Std.Internal.UV.UDP.Socket.connect", Opaque, uv::udp::udp_connect()),
        t("lean_uv_udp_getpeername", "Std.Internal.UV.UDP.Socket.getPeerName", Opaque, uv::udp::udp_getpeername()),
        t("lean_uv_udp_getsockname", "Std.Internal.UV.UDP.Socket.getSockName", Opaque, uv::udp::udp_getsockname()),
        t("lean_uv_udp_new", "Std.Internal.UV.UDP.Socket.new", Opaque, uv::udp::udp_new()),
        t("lean_uv_udp_recv", "Std.Internal.UV.UDP.Socket.recv", Opaque, uv::udp::udp_recv()),
        t("lean_uv_udp_send", "Std.Internal.UV.UDP.Socket.send", Opaque, uv::udp::udp_send()),
        t("lean_uv_udp_set_broadcast", "Std.Internal.UV.UDP.Socket.setBroadcast", Opaque, uv::udp::udp_set_broadcast()),
        t("lean_uv_udp_set_membership", "Std.Internal.UV.UDP.Socket.setMembership", Opaque, uv::udp::udp_set_membership()),
        t("lean_uv_udp_set_multicast_interface", "Std.Internal.UV.UDP.Socket.setMulticastInterface", Opaque, uv::udp::udp_set_multicast_interface()),
        t("lean_uv_udp_set_multicast_loop", "Std.Internal.UV.UDP.Socket.setMulticastLoop", Opaque, uv::udp::udp_set_multicast_loop()),
        t("lean_uv_udp_set_multicast_ttl", "Std.Internal.UV.UDP.Socket.setMulticastTTL", Opaque, uv::udp::udp_set_multicast_ttl()),
        t("lean_uv_udp_set_ttl", "Std.Internal.UV.UDP.Socket.setTTL", Opaque, uv::udp::udp_set_ttl()),
        t("lean_uv_udp_wait_readable", "Std.Internal.UV.UDP.Socket.waitReadable", Opaque, uv::udp::udp_wait_readable()),
        p("lean_uv_pton_v4", "Std.Net.IPv4Addr.ofString", Opaque, uv::addr::pton_v4()),
        p("lean_uv_ntop_v4", "Std.Net.IPv4Addr.toString", Opaque, uv::addr::ntop_v4()),
        p("lean_uv_pton_v6", "Std.Net.IPv6Addr.ofString", Opaque, uv::addr::pton_v6()),
        p("lean_uv_ntop_v6", "Std.Net.IPv6Addr.toString", Opaque, uv::addr::ntop_v6()),
        t("lean_uv_interface_addresses", "Std.Net.interfaceAddresses", Opaque, uv::addr::interface_addresses()),
        t("lean_get_windows_local_timezone_id_at", "Std.Time.Database.Windows.getLocalTimeZoneIdentifierAt", Opaque, io::windows_local_timezone()),
        t("lean_windows_get_next_transition", "Std.Time.Database.Windows.getNextTransition", Opaque, io::windows_next_transition()),
        t("lean_get_current_time", "Std.Time.Timestamp.now", Opaque, io::current_time()).observe(),
        p("lean_string_append", "String.Internal.append", Opaque, string::s_append()),
        p("lean_string_utf8_at_end", "String.Internal.atEnd", Opaque, string::s_at_end()),
        p("lean_string_utf8_extract", "String.Internal.extract", Opaque, string::s_extract()),
        p("lean_string_utf8_get", "String.Internal.get", Opaque, string::s_get()),
        p("lean_string_get_byte_fast", "String.Internal.getUTF8Byte", Opaque, string::s_get_byte()),
        p("lean_string_isempty", "String.Internal.isEmpty", Opaque, string::s_is_empty()),
        p("lean_string_length", "String.Internal.length", Opaque, string::s_length()),
        p("lean_string_utf8_next", "String.Internal.next", Opaque, string::s_next()),
        p("lean_string_pushn", "String.Internal.pushn", Opaque, string::s_pushn()),
        p("lean_string_uget_byte_fast", "String.Internal.ugetUTF8Byte", Opaque, string::s_uget_byte()),
        p("lean_string_utf8_at_end", "String.Pos.Raw.atEnd", Definition, string::s_at_end()),
        p("lean_string_utf8_extract", "String.Pos.Raw.extract", Definition, string::s_extract()),
        p("lean_string_utf8_get", "String.Pos.Raw.get", Definition, string::s_get()),
        t("lean_string_utf8_get_bang", "String.Pos.Raw.get!", Definition, string::s_get_bang()).cell(),
        p("lean_string_utf8_get_fast", "String.Pos.Raw.get'", Definition, string::s_get_h()),
        p("lean_string_utf8_get_opt", "String.Pos.Raw.get?", Definition, string::s_get_opt()),
        p("lean_string_is_valid_pos", "String.Pos.Raw.isValid", Definition, string::s_is_valid_pos()),
        p("lean_string_utf8_next", "String.Pos.Raw.next", Definition, string::s_next()),
        p("lean_string_utf8_next_fast", "String.Pos.Raw.next'", Definition, string::s_next_h()),
        p("lean_string_utf8_prev", "String.Pos.Raw.prev", Definition, string::s_prev()),
        p("lean_string_utf8_set", "String.Pos.Raw.set", Definition, string::s_set()),
        p("lean_string_utf8_next_fast", "String.Pos.next", Definition, string::s_next_h()),
        p("lean_string_utf8_set", "String.Pos.set", Definition, string::s_pos_set()),
        p("lean_string_memcmp", "String.Slice.Pattern.Internal.memcmpStr", Definition, string::s_memcmp()),
        p("lean_string_memcmp_compare", "String.Slice.Pattern.Internal.memcmpStrCompare", Definition, string::s_memcmp_compare()),
        p("lean_string_memcmp_lt", "String.Slice.Pattern.Internal.memcmpStrLt", Definition, string::s_memcmp_lt()),
        p("lean_slice_hash", "String.Slice.hash", Definition, string::slice_hash()),
        p("lean_string_append", "String.append", Definition, string::s_append()),
        p("lean_string_utf8_at_end", "String.atEnd", Definition, string::s_at_end()),
        p("lean_string_compare", "String.compare", Definition, string::s_compare()),
        p("lean_string_dec_eq", "String.decEq", Definition, string::s_eq()),
        p("lean_string_dec_lt", "String.decidableLT", Definition, string::s_lt()),
        p("lean_string_utf8_get_fast", "String.decodeChar", Definition, string::s_get_h()),
        p("lean_string_utf8_extract_fast", "String.extract", Definition, string::s_extract_fast()),
        p("lean_string_utf8_get", "String.get", Definition, string::s_get()),
        t("lean_string_utf8_get_bang", "String.get!", Definition, string::s_get_bang()).cell(),
        p("lean_string_utf8_get_fast", "String.get'", Definition, string::s_get_h()),
        p("lean_string_utf8_get_opt", "String.get?", Definition, string::s_get_opt()),
        p("lean_string_get_byte_fast", "String.getUTF8Byte", Definition, string::s_get_byte()),
        p("lean_string_get_byte_fast", "String.getUtf8Byte", Definition, string::s_get_byte_own()),
        p("lean_string_hash", "String.hash", Opaque, string::s_hash()),
        p("lean_string_length", "String.length", Definition, string::s_length()),
        t("lean_string_mark_linear", "String.markLinear", Definition, string::s_mark_linear()),
        ps("lean_string_mk", Definition, string::s_mk()),
        p("lean_string_utf8_next", "String.next", Definition, string::s_next()),
        p("lean_string_utf8_next_fast", "String.next'", Definition, string::s_next_h()),
        p("lean_string_from_utf8_unchecked", "String.ofByteArray", Constructor, string::s_from_utf8()),
        ps("lean_string_mk", Definition, string::s_of_list()),
        p("lean_string_utf8_prev", "String.prev", Definition, string::s_prev()),
        t("lean_string_propagate_mark", "String.propagateMark", Definition, string::s_propagate_mark()).cell(),
        p("lean_string_push", "String.push", Definition, string::s_push()),
        p("lean_string_utf8_set", "String.set", Definition, string::s_set()),
        p("lean_string_to_utf8", "String.toByteArray", Definition, string::s_to_utf8_own()),
        p("lean_string_utf8_byte_size", "String.utf8ByteSize", Definition, string::s_byte_size()),
        t("lean_io_metadata", "System.FilePath.metadata", Opaque, io::metadata()),
        t("lean_io_read_dir", "System.FilePath.readDir", Opaque, io::read_dir()),
        t("lean_io_symlink_metadata", "System.FilePath.symlinkMetadata", Opaque, io::symlink_metadata()),
        t("lean_internal_get_hardware_concurrency", "System.Platform.Internal.getHardwareConcurrency", Opaque, sys::hardware_concurrency()).observe(),
        p("lean_system_platform_emscripten", "System.Platform.getIsEmscripten", Opaque, sys::konst_false()),
        p("lean_system_platform_linux", "System.Platform.getIsLinux", Opaque, if cfg!(target_os = "linux") { sys::konst_true() } else { sys::konst_false() }),
        p("lean_system_platform_osx", "System.Platform.getIsOSX", Opaque, if cfg!(target_os = "macos") { sys::konst_true() } else { sys::konst_false() }),
        p("lean_system_platform_windows", "System.Platform.getIsWindows", Opaque, sys::konst_false()),
        p("lean_system_platform_nbits", "System.Platform.getNumBits", Opaque, sys::word_bits()),
        p("lean_system_platform_target", "System.Platform.getTarget", Opaque, sys::platform_target()),
        t("lean_task_bind", "Task.bind", Definition, tasks::task_bind()),
        t("lean_task_get_own", "Task.get", Definition, tasks::task_get_own()),
        t("lean_task_map", "Task.map", Definition, tasks::task_map()),
        p("lean_task_pure", "Task.pure", Constructor, tasks::task_pure()),
        t("lean_task_spawn", "Task.spawn", Definition, tasks::task_spawn()),
        t("lean_thunk_get_own", "Thunk.get", Definition, sys::thunk_get()).cell(),
        t("lean_mk_thunk", "Thunk.mk", Constructor, sys::thunk_mk()).cell(),
        t("lean_thunk_pure", "Thunk.pure", Definition, sys::thunk_pure()).cell(),
        p("lean_uint16_add", "UInt16.add", Definition, num::u16_::add()),
        p("lean_uint16_complement", "UInt16.complement", Definition, num::u16_::complement()),
        p("lean_uint16_dec_eq", "UInt16.decEq", Definition, num::u16_::dec_eq()),
        p("lean_uint16_dec_le", "UInt16.decLe", Definition, num::u16_::dec_le()),
        p("lean_uint16_dec_lt", "UInt16.decLt", Definition, num::u16_::dec_lt()),
        p("lean_uint16_div", "UInt16.div", Definition, num::u16_::div()),
        p("lean_uint16_land", "UInt16.land", Definition, num::u16_::land()),
        p("lean_uint16_log2", "UInt16.log2", Definition, num::u16_::log2()),
        p("lean_uint16_lor", "UInt16.lor", Definition, num::u16_::lor()),
        p("lean_uint16_mod", "UInt16.mod", Definition, num::u16_::modu()),
        p("lean_uint16_mul", "UInt16.mul", Definition, num::u16_::mul()),
        p("lean_uint16_neg", "UInt16.neg", Definition, num::u16_::neg()),
        p("lean_uint16_of_nat_mk", "UInt16.ofBitVec", Constructor, num::u16_::of_nat_own()),
        p("lean_uint16_of_nat", "UInt16.ofNat", Definition, num::u16_::of_nat()),
        p("lean_uint16_of_nat", "UInt16.ofNatLT", Definition, num::u16_::of_nat_lt()),
        p("lean_uint16_shift_left", "UInt16.shiftLeft", Definition, num::u16_::shl()),
        p("lean_uint16_shift_right", "UInt16.shiftRight", Definition, num::u16_::shr()),
        p("lean_uint16_sub", "UInt16.sub", Definition, num::u16_::sub()),
        p("lean_uint16_to_nat", "UInt16.toBitVec", Definition, num::u16_::to_nat()),
        p("lean_uint16_to_float", "UInt16.toFloat", Definition, num::u16_::to_float()),
        p("lean_uint16_to_float32", "UInt16.toFloat32", Definition, num::u16_::to_float32()),
        p("lean_uint16_to_nat", "UInt16.toNat", Definition, num::u16_::to_nat()),
        p("lean_uint16_to_uint32", "UInt16.toUInt32", Definition, num::u16_::to_u32()),
        p("lean_uint16_to_uint64", "UInt16.toUInt64", Definition, num::u16_::to_u64()),
        p("lean_uint16_to_uint8", "UInt16.toUInt8", Definition, num::u16_::to_u8()),
        p("lean_uint16_to_usize", "UInt16.toUSize", Definition, num::u16_::to_usize()),
        p("lean_uint16_xor", "UInt16.xor", Definition, num::u16_::xor()),
        p("lean_uint32_add", "UInt32.add", Definition, num::u32_::add()),
        p("lean_uint32_complement", "UInt32.complement", Definition, num::u32_::complement()),
        p("lean_uint32_dec_eq", "UInt32.decEq", Definition, num::u32_::dec_eq()),
        p("lean_uint32_dec_le", "UInt32.decLe", Definition, num::u32_::dec_le()),
        p("lean_uint32_dec_lt", "UInt32.decLt", Definition, num::u32_::dec_lt()),
        p("lean_uint32_div", "UInt32.div", Definition, num::u32_::div()),
        p("lean_uint32_land", "UInt32.land", Definition, num::u32_::land()),
        p("lean_uint32_log2", "UInt32.log2", Definition, num::u32_::log2()),
        p("lean_uint32_lor", "UInt32.lor", Definition, num::u32_::lor()),
        p("lean_uint32_mod", "UInt32.mod", Definition, num::u32_::modu()),
        p("lean_uint32_mul", "UInt32.mul", Definition, num::u32_::mul()),
        p("lean_uint32_neg", "UInt32.neg", Definition, num::u32_::neg()),
        p("lean_uint32_of_nat_mk", "UInt32.ofBitVec", Constructor, num::u32_::of_nat_own()),
        p("lean_uint32_of_nat", "UInt32.ofNat", Definition, num::u32_::of_nat()),
        p("lean_uint32_of_nat", "UInt32.ofNatLT", Definition, num::u32_::of_nat_lt()),
        p("lean_uint32_shift_left", "UInt32.shiftLeft", Definition, num::u32_::shl()),
        p("lean_uint32_shift_right", "UInt32.shiftRight", Definition, num::u32_::shr()),
        p("lean_uint32_sub", "UInt32.sub", Definition, num::u32_::sub()),
        p("lean_uint32_to_nat", "UInt32.toBitVec", Definition, num::u32_::to_nat()),
        p("lean_uint32_to_float", "UInt32.toFloat", Definition, num::u32_::to_float()),
        p("lean_uint32_to_float32", "UInt32.toFloat32", Definition, num::u32_::to_float32()),
        p("lean_uint32_to_nat", "UInt32.toNat", Definition, num::u32_::to_nat()),
        p("lean_uint32_to_uint16", "UInt32.toUInt16", Definition, num::u32_::to_u16()),
        p("lean_uint32_to_uint64", "UInt32.toUInt64", Definition, num::u32_::to_u64()),
        p("lean_uint32_to_uint8", "UInt32.toUInt8", Definition, num::u32_::to_u8()),
        p("lean_uint32_to_usize", "UInt32.toUSize", Definition, num::u32_::to_usize()),
        p("lean_uint32_xor", "UInt32.xor", Definition, num::u32_::xor()),
        p("lean_uint64_add", "UInt64.add", Definition, num::u64_::add()),
        p("lean_uint64_complement", "UInt64.complement", Definition, num::u64_::complement()),
        p("lean_uint64_dec_eq", "UInt64.decEq", Definition, num::u64_::dec_eq()),
        p("lean_uint64_dec_le", "UInt64.decLe", Definition, num::u64_::dec_le()),
        p("lean_uint64_dec_lt", "UInt64.decLt", Definition, num::u64_::dec_lt()),
        p("lean_uint64_div", "UInt64.div", Definition, num::u64_::div()),
        p("lean_uint64_land", "UInt64.land", Definition, num::u64_::land()),
        p("lean_uint64_log2", "UInt64.log2", Definition, num::u64_::log2()),
        p("lean_uint64_lor", "UInt64.lor", Definition, num::u64_::lor()),
        p("lean_uint64_mod", "UInt64.mod", Definition, num::u64_::modu()),
        p("lean_uint64_mul", "UInt64.mul", Definition, num::u64_::mul()),
        p("lean_uint64_mul_mod", "UInt64.mulMod", Definition, num::u64_mul_mod()),
        p("lean_uint64_neg", "UInt64.neg", Definition, num::u64_::neg()),
        p("lean_uint64_of_nat_mk", "UInt64.ofBitVec", Constructor, num::u64_::of_nat_own()),
        p("lean_uint64_of_nat", "UInt64.ofNat", Definition, num::u64_::of_nat()),
        p("lean_uint64_of_nat", "UInt64.ofNatLT", Definition, num::u64_::of_nat_lt()),
        p("lean_uint64_shift_left", "UInt64.shiftLeft", Definition, num::u64_::shl()),
        p("lean_uint64_shift_right", "UInt64.shiftRight", Definition, num::u64_::shr()),
        p("lean_uint64_sub", "UInt64.sub", Definition, num::u64_::sub()),
        p("lean_uint64_to_nat", "UInt64.toBitVec", Definition, num::u64_::to_nat()),
        p("lean_uint64_to_float", "UInt64.toFloat", Definition, num::u64_::to_float()),
        p("lean_uint64_to_float32", "UInt64.toFloat32", Definition, num::u64_::to_float32()),
        p("lean_uint64_to_nat", "UInt64.toNat", Definition, num::u64_::to_nat()),
        p("lean_uint64_to_uint16", "UInt64.toUInt16", Definition, num::u64_::to_u16()),
        p("lean_uint64_to_uint32", "UInt64.toUInt32", Definition, num::u64_::to_u32()),
        p("lean_uint64_to_uint8", "UInt64.toUInt8", Definition, num::u64_::to_u8()),
        p("lean_uint64_to_usize", "UInt64.toUSize", Definition, num::u64_::to_usize()),
        p("lean_uint64_xor", "UInt64.xor", Definition, num::u64_::xor()),
        p("lean_uint8_add", "UInt8.add", Definition, num::u8_::add()),
        p("lean_uint8_complement", "UInt8.complement", Definition, num::u8_::complement()),
        p("lean_uint8_dec_eq", "UInt8.decEq", Definition, num::u8_::dec_eq()),
        p("lean_uint8_dec_le", "UInt8.decLe", Definition, num::u8_::dec_le()),
        p("lean_uint8_dec_lt", "UInt8.decLt", Definition, num::u8_::dec_lt()),
        p("lean_uint8_div", "UInt8.div", Definition, num::u8_::div()),
        p("lean_uint8_land", "UInt8.land", Definition, num::u8_::land()),
        p("lean_uint8_log2", "UInt8.log2", Definition, num::u8_::log2()),
        p("lean_uint8_lor", "UInt8.lor", Definition, num::u8_::lor()),
        p("lean_uint8_mod", "UInt8.mod", Definition, num::u8_::modu()),
        p("lean_uint8_mul", "UInt8.mul", Definition, num::u8_::mul()),
        p("lean_uint8_neg", "UInt8.neg", Definition, num::u8_::neg()),
        p("lean_uint8_of_nat_mk", "UInt8.ofBitVec", Constructor, num::u8_::of_nat_own()),
        p("lean_uint8_of_nat", "UInt8.ofNat", Definition, num::u8_::of_nat()),
        p("lean_uint8_of_nat", "UInt8.ofNatLT", Definition, num::u8_::of_nat_lt()),
        p("lean_uint8_shift_left", "UInt8.shiftLeft", Definition, num::u8_::shl()),
        p("lean_uint8_shift_right", "UInt8.shiftRight", Definition, num::u8_::shr()),
        p("lean_uint8_sub", "UInt8.sub", Definition, num::u8_::sub()),
        p("lean_uint8_to_nat", "UInt8.toBitVec", Definition, num::u8_::to_nat()),
        p("lean_uint8_to_float", "UInt8.toFloat", Definition, num::u8_::to_float()),
        p("lean_uint8_to_float32", "UInt8.toFloat32", Definition, num::u8_::to_float32()),
        p("lean_uint8_to_nat", "UInt8.toNat", Definition, num::u8_::to_nat()),
        p("lean_uint8_to_uint16", "UInt8.toUInt16", Definition, num::u8_::to_u16()),
        p("lean_uint8_to_uint32", "UInt8.toUInt32", Definition, num::u8_::to_u32()),
        p("lean_uint8_to_uint64", "UInt8.toUInt64", Definition, num::u8_::to_u64()),
        p("lean_uint8_to_usize", "UInt8.toUSize", Definition, num::u8_::to_usize()),
        p("lean_uint8_xor", "UInt8.xor", Definition, num::u8_::xor()),
        p("lean_usize_add", "USize.add", Definition, num::usize_::add()),
        p("lean_usize_complement", "USize.complement", Definition, num::usize_::complement()),
        p("lean_usize_dec_eq", "USize.decEq", Definition, num::usize_::dec_eq()),
        p("lean_usize_dec_le", "USize.decLe", Definition, num::usize_::dec_le()),
        p("lean_usize_dec_lt", "USize.decLt", Definition, num::usize_::dec_lt()),
        p("lean_usize_div", "USize.div", Definition, num::usize_::div()),
        p("lean_usize_land", "USize.land", Definition, num::usize_::land()),
        p("lean_usize_log2", "USize.log2", Definition, num::usize_::log2()),
        p("lean_usize_lor", "USize.lor", Definition, num::usize_::lor()),
        p("lean_usize_mod", "USize.mod", Definition, num::usize_::modu()),
        p("lean_usize_mul", "USize.mul", Definition, num::usize_::mul()),
        p("lean_usize_neg", "USize.neg", Definition, num::usize_::neg()),
        p("lean_usize_of_nat_mk", "USize.ofBitVec", Constructor, num::usize_::of_nat_own()),
        p("lean_usize_of_nat", "USize.ofNat", Definition, num::usize_::of_nat()),
        p("lean_usize_of_nat", "USize.ofNat32", Definition, num::usize_::of_nat_lt()),
        p("lean_usize_of_nat", "USize.ofNatLT", Definition, num::usize_::of_nat_lt()),
        p("lean_string_of_usize", "USize.repr", Definition, string::s_of_usize()),
        p("lean_usize_shift_left", "USize.shiftLeft", Definition, num::usize_::shl()),
        p("lean_usize_shift_right", "USize.shiftRight", Definition, num::usize_::shr()),
        p("lean_usize_sub", "USize.sub", Definition, num::usize_::sub()),
        p("lean_usize_to_nat", "USize.toBitVec", Definition, num::usize_::to_nat()),
        p("lean_usize_to_float", "USize.toFloat", Definition, num::usize_::to_float()),
        p("lean_usize_to_float32", "USize.toFloat32", Definition, num::usize_::to_float32()),
        p("lean_usize_to_nat", "USize.toNat", Definition, num::usize_::to_nat()),
        p("lean_usize_to_uint16", "USize.toUInt16", Definition, num::usize_::to_u16()),
        p("lean_usize_to_uint32", "USize.toUInt32", Definition, num::usize_::to_u32()),
        p("lean_usize_to_uint64", "USize.toUInt64", Definition, num::usize_::to_u64()),
        p("lean_usize_to_uint8", "USize.toUInt8", Definition, num::usize_::to_u8()),
        p("lean_usize_xor", "USize.xor", Definition, num::usize_::xor()),
        p("lean_void_mk", "ST.Internal.Void.mk", Opaque, sys::void_mk()),
        p("lean_version_get_major", "_private.Init.Meta.Defs.0.Lean.version.getMajor", Opaque, sys::version_major()),
        p("lean_version_get_minor", "_private.Init.Meta.Defs.0.Lean.version.getMinor", Opaque, sys::version_minor()),
        p("lean_version_get_patch", "_private.Init.Meta.Defs.0.Lean.version.getPatch", Opaque, sys::version_patch()),
        p("lean_get_internal_linker_flags", "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinInternalLinkerFlags", Opaque, sys::internal_linker_flags()),
        p("lean_get_linker_flags", "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getBuiltinLinkerFlags", Opaque, sys::linker_flags()),
        p("lean_get_leanc_extra_flags", "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancExtraFlags", Opaque, sys::leanc_extra_flags()),
        p("lean_get_leanc_internal_flags", "_private.Lean.Compiler.FFI.0.Lean.Compiler.FFI.getLeancInternalFlags", Opaque, sys::leanc_internal_flags()),
        t("lean_run_mod_init_core", "_private.Lean.Compiler.InitAttr.0.Lean.runModInitCore", Opaque, sys::run_mod_init_core()),
        p("lean_manual_get_root", "_private.Lean.DocString.Links.0.Lean.getManualRoot", Opaque, sys::empty_string()),
        t("lean_internal_enable_debug", "_private.Lean.Shell.0.Lean.Internal.enableDebug", Opaque, sys::enable_debug()),
        p("lean_internal_get_believer_trust_level", "_private.Lean.Shell.0.Lean.Internal.getBelieverTrustLevel", Opaque, sys::believer_trust_level()),
        p("lean_internal_get_build_type", "_private.Lean.Shell.0.Lean.Internal.getBuildType", Opaque, sys::build_type()),
        p("lean_internal_get_default_max_heartbeat", "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxHeartbeat", Opaque, sys::zero_nat()),
        p("lean_internal_get_default_max_memory", "_private.Lean.Shell.0.Lean.Internal.getDefaultMaxMemory", Opaque, sys::zero_nat()),
        p("lean_internal_get_default_verbose", "_private.Lean.Shell.0.Lean.Internal.getDefaultVerbose", Opaque, sys::true_()),
        p("lean_internal_get_option_overrides", "_private.Lean.Shell.0.Lean.Internal.getOptionOverrides", Opaque, sys::option_overrides()),
        p("lean_internal_has_address_sanitizer", "_private.Lean.Shell.0.Lean.Internal.hasAddressSanitizer", Opaque, sys::konst_false()),
        p("lean_internal_is_debug", "_private.Lean.Shell.0.Lean.Internal.isDebug", Opaque, sys::konst_false()),
        p("lean_internal_is_multi_thread", "_private.Lean.Shell.0.Lean.Internal.isMultiThread", Opaque, sys::konst_true()),
        t("lean_internal_set_exit_on_panic", "_private.Lean.Shell.0.Lean.Internal.setExitOnPanic", Opaque, sys::set_exit_on_panic()),
        t("lean_internal_set_max_heartbeat", "_private.Lean.Shell.0.Lean.Internal.setMaxHeartbeat", Opaque, sys::set_runtime_limit()),
        t("lean_internal_set_max_memory", "_private.Lean.Shell.0.Lean.Internal.setMaxMemory", Opaque, sys::set_runtime_limit()),
        t("lean_internal_set_thread_stack_size", "_private.Lean.Shell.0.Lean.Internal.setThreadStackSize", Opaque, sys::set_runtime_limit()),
        t("lean_emit_llvm", "_private.Lean.Shell.0.Lean.emitLLVM", Opaque, llvm::emit_llvm()),
        t("lean_init_llvm", "_private.Lean.Shell.0.Lean.initLLVM", Opaque, llvm::init_llvm()),
        t("lean_io_allocprof", "allocprof", Opaque, io::allocprof()),
        t("lean_dbg_sleep", "dbgSleep", Definition, tasks::dbg_sleep()),
        t("lean_dbg_stack_trace", "dbgStackTrace", Definition, sys::dbg_stack_trace()),
        t("lean_dbg_trace", "dbgTrace", Definition, sys::dbg_trace()),
        t("lean_dbg_trace_if_shared", "dbgTraceIfShared", Definition, sys::dbg_trace_if_shared()),
        t("lean_is_exclusive_obj", "isExclusiveUnsafe", Opaque, sys::is_exclusive_obj()),
        p("lean_is_scalar", "isScalarObj", Axiom, sys::is_scalar_obj()),
        p("lean_uint64_mix_hash", "mixHash", Opaque, num::mix_hash()),
        p("lean_uint32_mix_hash", "mixHash32", Opaque, num::mix_hash32()),
        t("lean_panic_fn_borrowed", "panicCore", Definition, sys::panic_fn()),
        t("lean_ptr_addr", "ptrAddrUnsafe", Opaque, sys::ptr_addr()).observe(),
        t("lean_sorry", "sorryAx", Axiom, sys::sorry()),
        p("lean_strict_and", "strictAnd", Definition, num::strict_and()),
        p("lean_strict_or", "strictOr", Definition, num::strict_or()),
        t("lean_io_timeit", "timeit", Opaque, io::timeit()),
    ]
}

/// Register the runtime's externs as the interpreter's primitives.
pub fn register<H: Host>(rt: &mut Rt<H>) {
    for x in table::<H>() {
        rt.prim_with_effect(x.lean, x.imp, x.own, x.init_effect);
    }
}

#[cfg(test)]
mod init_effect_tests {
    use super::{InitEffect, table};
    use crate::interp::Host;

    struct DummyHost;
    impl Host for DummyHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut crate::interp::Rt<Self>, _: crate::obj::Ref<'_>) -> crate::interp::R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut crate::interp::Rt<Self>, _: crate::obj::Ref<'a>, _: usize) -> crate::interp::R<crate::obj::Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: crate::obj::Ref<'_>, _: usize, _: usize) -> crate::interp::R<u64> { unreachable!() }
    }

    #[test]
    fn externs_default_to_act_and_pure_prims_never_reach_effects_or_header_writes() {
        let rows = table::<DummyHost>();
        let by_name: std::collections::HashMap<&str, InitEffect> =
            rows.iter().map(|r| (r.lean, r.init_effect)).collect();
        // Spot-check that side-effecting / header-writing / non-world-token impure primitives are never Pure.
        for must_not_pure in [
            "dbgTrace", "dbgTraceIfShared", "dbgSleep", "dbgStackTrace", "panicCore",
            "ptrAddrUnsafe", "Runtime.markPersistent", "Runtime.markMultiThreaded",
            "Array.markLinear", "Array.propagateMark", "Array.get!Internal", "Array.set!",
            "String.markLinear", "String.propagateMark", "isExclusiveUnsafe",
            "IO.getEnv", "IO.getRandomBytes", "IO.FS.Handle.mk", "IO.Process.spawn",
            "ST.Prim.Ref.get", "ST.Prim.Ref.put", "Thunk.get",
        ] {
            assert_ne!(
                by_name.get(must_not_pure).copied(),
                Some(InitEffect::Pure),
                "{must_not_pure} must not be marked InitEffect::Pure"
            );
        }
        assert_eq!(by_name.get("IO.getEnv").copied(), Some(InitEffect::Observe));
        assert_eq!(by_name.get("IO.getRandomBytes").copied(), Some(InitEffect::Observe));
        assert_eq!(by_name.get("Std.BaseMutex.new").copied(), Some(InitEffect::Cell));
        assert_eq!(by_name.get("Task.pure").copied(), Some(InitEffect::Pure));
        assert_eq!(by_name.get("ST.Prim.Ref.get").copied(), Some(InitEffect::Cell));
        assert_eq!(by_name.get("Thunk.get").copied(), Some(InitEffect::Cell));

        // Source-level verification: EVERY `p(...)`/`ps(...)` primitive row MUST resolve to a concrete function
        // body in `prims/` (or `tasks/mod.rs`), and neither it nor any same-module helper it calls transitively
        // may reach side effects or object-header writes. Any unparsed row or missing body fails the test.
        let src_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let externs_src = std::fs::read_to_string(src_dir.join("externs.rs")).unwrap();
        let mut mod_src: std::collections::HashMap<String, String> = Default::default();
        for (key, rel) in [
            ("array", "prims/array.rs"),
            ("string", "prims/string.rs"),
            ("num", "prims/num.rs"),
            ("sys", "prims/sys.rs"),
            ("io", "prims/io.rs"),
            ("tasks", "tasks/mod.rs"),
            ("uv::addr", "prims/uv/addr.rs"),
        ] {
            mod_src.insert(key.to_string(), std::fs::read_to_string(src_dir.join(rel)).unwrap());
        }
        // `num::u8_`, `num::i64_`, etc. are generated by macros inside `prims/num.rs`.
        let num_src = mod_src.get("num").unwrap().clone();
        for sub in ["u8_", "u16_", "u32_", "u64_", "usize_", "i8_", "i16_", "i32_", "i64_", "isize_"] {
            mod_src.insert(format!("num::{sub}"), num_src.clone());
        }
        let forbidden = [
            "eprintln", "check_reader_side_effect", "mark_impure", "mark_persistent",
            "mark_mt", "mark_linear", "propagate_mark", "ptr_addr", "set_exit_on_panic",
            "differs_between_processes", "is_exclusive", "std::process", "std::fs", "std::env",
        ];
        let extract_fn_body = |text: &str, fn_name: &str| -> Option<String> {
            let patterns = [
                format!("fn {fn_name}("),
                format!("fn {fn_name}<"),
                format!("konst!({fn_name},"),
                format!("\n    {fn_name},"),
            ];
            let start = patterns.iter().find_map(|pat| text.find(pat))?;
            let slice = text[start..].trim_start_matches('\n');
            let mut body = String::new();
            let mut depth = 0i32;
            let mut saw_brace = false;
            for (i, line) in slice.lines().enumerate() {
                if i > 0 && saw_brace && depth <= 0 {
                    break;
                }
                for ch in line.chars() {
                    if ch == '{' { depth += 1; saw_brace = true; }
                    else if ch == '}' { depth -= 1; }
                }
                body.push_str(line);
                body.push('\n');
                if !saw_brace && (line.trim_end().ends_with(");") || patterns[3].trim() == format!("{fn_name},") && line.trim_start().starts_with(&format!("{fn_name},"))) {
                    break;
                }
            }
            Some(body)
        };
        let mut checked_rows = 0usize;
        for (line_no, line) in externs_src.lines().enumerate() {
            let trimmed = line.trim();
            if !(trimmed.starts_with("p(") || trimmed.starts_with("ps(")) {
                continue;
            }
            // Extract every `mod::fn()` target referenced in the implementation expression (handles `if cfg!(...) { a() } else { b() }`).
            let row = trimmed.trim_end_matches(',');
            let last_comma = row.rfind(',')
                .unwrap_or_else(|| panic!("externs.rs:{}: unparsed pure row: {trimmed}", line_no + 1));
            let expr = row[last_comma + 1..].trim();
            let mut targets: Vec<String> = Vec::new();
            let mut rest = expr;
            while let Some(pos) = rest.find("()") {
                let prefix = &rest[..pos];
                let ident_start = prefix
                    .rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == ':'))
                    .map_or(0, |i| i + 1);
                let cand = &prefix[ident_start..];
                if cand.contains("::") {
                    targets.push(cand.to_string());
                }
                rest = &rest[pos + 2..];
            }
            assert!(
                !targets.is_empty(),
                "externs.rs:{}: failed to extract any prim target from pure row: {trimmed}",
                line_no + 1,
            );
            for imp in targets {
                let parts: Vec<&str> = imp.split("::").collect();
                assert!(parts.len() >= 2, "externs.rs:{}: malformed prim target `{imp}`", line_no + 1);
                let fn_name = parts[parts.len() - 1];
                let mod_key = parts[..parts.len() - 1].join("::");
                let text = mod_src.get(&mod_key).unwrap_or_else(|| {
                    panic!("externs.rs:{}: module `{mod_key}` for pure prim `{imp}` missing from allowlist scanner", line_no + 1)
                });
                // Follow local same-module helper calls transitively.
                let mut seen_fns: std::collections::HashSet<String> = Default::default();
                let mut queue: Vec<String> = vec![fn_name.to_string()];
                let mut root_found = false;
                while let Some(cur_fn) = queue.pop() {
                    if !seen_fns.insert(cur_fn.clone()) {
                        continue;
                    }
                    let Some(body) = extract_fn_body(text, &cur_fn) else {
                        if cur_fn == fn_name {
                            // Generated numeric macro ops (`num::u8_::add`, `num::fabs`, etc.) live in `prims/num.rs`.
                            if (mod_key == "num" || mod_key.starts_with("num::")) && text.contains(fn_name) {
                                root_found = true;
                                continue;
                            }
                            panic!("externs.rs:{}: could not locate function `{cur_fn}` in `{mod_key}` for `{imp}`", line_no + 1);
                        }
                        continue;
                    };
                    if cur_fn == fn_name {
                        root_found = true;
                    }
                    for bad in forbidden {
                        assert!(
                            !body.contains(bad),
                            "InitEffect::Pure primitive `{imp}` (via `{cur_fn}`) contains forbidden token `{bad}`:\n{body}",
                        );
                    }
                    // Queue any local `ident(` calls defined in the same module.
                    let bytes = body.as_bytes();
                    let mut i = 0;
                    while i < bytes.len() {
                        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                            let start = i;
                            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                                i += 1;
                            }
                            let word = &body[start..i];
                            let after = body[i..].trim_start();
                            if after.starts_with('(')
                                && !seen_fns.contains(word)
                                && (text.contains(&format!("fn {word}(")) || text.contains(&format!("fn {word}<")))
                            {
                                queue.push(word.to_string());
                            }
                        } else {
                            i += 1;
                        }
                    }
                }
                assert!(root_found, "externs.rs:{}: failed to resolve `{imp}`", line_no + 1);
                // For `num` / `num::*` macro-generated ops, check the entire `prims/num.rs` file stays free of forbidden tokens.
                if mod_key == "num" || mod_key.starts_with("num::") {
                    for bad in forbidden {
                        assert!(
                            !text.contains(bad),
                            "prims/num.rs (backing `{imp}`) contains forbidden token `{bad}`",
                        );
                    }
                }
            }
            checked_rows += 1;
        }
        assert!(checked_rows > 100, "expected >100 checked InitEffect::Pure rows, got {checked_rows}");
    }
}
