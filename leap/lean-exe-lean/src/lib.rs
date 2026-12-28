//! Standalone `Lean.*` / `Lake.*` runtime C ABI helpers (`libleap_exe_lean.a`) for direct-LLVM
//! executables that link `libLean.a` or `libLake.a`.
//!
//! Intentionally depends ONLY on `lean-rt` (zero dependency on `leap-kernel`) so programs that use
//! `Lean` data structures (e.g. `Lean.Data.Json`, `Lean.Expr`, `Lean.Environment` read-only) never
//! pull `leap-kernel` into their binary.

mod const_cache;
mod expr;
mod mvars;

use lean_rt::obj::{O, Obj, Ref, bx};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::io::Write;
use std::sync::{LazyLock, Mutex};
use std::time::{Duration, Instant};

unsafe extern "C" {
    fn lean_apply_1(f: O, a: O) -> O;
    fn lean_get_profiler(opts: O) -> u8;
    fn lean_get_profiler_threshold(opts: O) -> f64;
    fn lean_options_get_empty(u: O) -> O;
}

static CUM_TIMES: LazyLock<Mutex<BTreeMap<String, f64>>> = LazyLock::new(|| Mutex::new(BTreeMap::new()));

thread_local! {
    static CURRENT_TASK_EXCLUDED: Cell<f64> = const { Cell::new(0.0) };
}

fn format_profiling_time(secs: f64) -> String {
    let ms = secs * 1000.0;
    if ms < 1000.0 {
        format!("{ms:.3}ms")
    } else {
        format!("{secs:.3}s")
    }
}

/// `@[extern "lean_profileit"]`
/// `def profileit {α : Type} (category : @& String) (opts : @& Options) (fn : Unit → α) (decl := Name.anonymous) : α`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_profileit(category: O, opts: O, f: O, decl: O) -> O {
    let opts_ref = unsafe { Ref::from_word(opts as u64) };
    let enabled = unsafe { lean_get_profiler(opts_ref.to_owned().into_raw()) } != 0;
    let decl_obj = unsafe { Obj::from_word(decl as u64) };
    if !enabled {
        drop(decl_obj);
        return unsafe { lean_apply_1(f, bx(0)) };
    }
    let cat_str = unsafe { Ref::from_word(category as u64) }.str().to_owned();
    let threshold = unsafe { lean_get_profiler_threshold(opts_ref.to_owned().into_raw()) };
    let prev_excluded = CURRENT_TASK_EXCLUDED.with(|c| c.replace(0.0));
    let t0 = Instant::now();
    let res = unsafe { lean_apply_1(f, bx(0)) };
    let inclusive = t0.elapsed().as_secs_f64();
    let child_excluded = CURRENT_TASK_EXCLUDED.with(|c| c.replace(prev_excluded + inclusive));
    let exclusive = (inclusive - child_excluded).max(0.0);
    if exclusive >= threshold {
        let mut msg = cat_str.clone();
        if !decl_obj.borrow().is_scalar() {
            msg.push_str(" of ");
            msg.push_str(&expr::format_name(decl_obj.borrow()));
        }
        msg.push_str(" took ");
        msg.push_str(&format_profiling_time(exclusive));
        msg.push('\n');
        let _ = std::io::stderr().write_all(msg.as_bytes());
    }
    if let Ok(mut map) = CUM_TIMES.lock() {
        *map.entry(cat_str).or_insert(0.0) += exclusive;
    }
    drop(decl_obj);
    let _ = Duration::ZERO;
    res
}

/// `@[extern "lean_display_cumulative_profiling_times"]`
/// `opaque displayCumulativeProfilingTimes : BaseIO Unit`
#[unsafe(no_mangle)]
pub extern "C" fn lean_display_cumulative_profiling_times() -> O {
    if let Ok(map) = CUM_TIMES.lock()
        && !map.is_empty()
    {
        let mut out = String::from("cumulative profiling times:\n");
        for (cat, secs) in map.iter() {
            out.push('\t');
            out.push_str(cat);
            out.push(' ');
            out.push_str(&format_profiling_time(*secs));
            out.push('\n');
        }
        let _ = std::io::stderr().write_all(out.as_bytes());
    }
    bx(0)
}

/// `@[extern "lean_mark_non_native_module"]`
/// `opaque markNonNativeModule (mod : @& Name) : BaseIO Unit`
#[unsafe(no_mangle)]
pub extern "C" fn lean_mark_non_native_module(_mod_name: O) -> O {
    bx(0)
}

/// `@[extern "lean_internal_get_believer_trust_level"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_believer_trust_level(_u: O) -> u32 {
    1024
}

/// `@[extern "lean_internal_get_default_verbose"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_default_verbose(_u: O) -> u8 {
    1
}

/// `@[extern "lean_internal_get_option_overrides"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_internal_get_option_overrides(_u: O) -> O {
    unsafe { lean_options_get_empty(bx(0)) }
}

/// `@[extern "lean_get_leanc_extra_flags"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_leanc_extra_flags(_u: O) -> O {
    Obj::string("").into_raw()
}

/// `@[extern "lean_get_leanc_internal_flags"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_leanc_internal_flags(_u: O) -> O {
    Obj::string("-O3 -DNDEBUG").into_raw()
}

/// `@[extern "lean_get_linker_flags"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_linker_flags(link_static: u8) -> O {
    let s = if link_static != 0 {
        "-lm -lpthread -ldl"
    } else {
        "-lm -lpthread -ldl"
    };
    Obj::string(s).into_raw()
}

/// `@[extern "lean_get_internal_linker_flags"]`
#[unsafe(no_mangle)]
pub extern "C" fn lean_get_internal_linker_flags(_u: O) -> O {
    Obj::string("").into_raw()
}

/// `@[extern "lean_eval_const"]`
/// `opaque evalConstCore (α) (env : @& Environment) (opts : @& Options) (constName : @& Name) : Except String α`
///
/// Standalone executables built without `supportInterpreter := true` do not bundle a dynamic
/// bytecode interpreter, while `Lean.Attributes` / `Lean.Meta` / `Lean.Elab` modules still register
/// elaborator closures that statically reference `evalConst`. Return `Except.error` cleanly when
/// invoked at runtime without a dynamic symbol or interpreter.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lean_eval_const(_env: O, _opts: O, const_name: O) -> O {
    let name = expr::format_name(unsafe { Ref::from_word(const_name as u64) });
    let msg = Obj::string(&format!(
        "cannot evaluate constant '{name}' in standalone executable without interpreter"
    ));
    // Except.error = tag 0
    Obj::ctor(0, [msg], 0).into_raw()
}
