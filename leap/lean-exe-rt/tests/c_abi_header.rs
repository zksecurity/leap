//! Integration test compiling C code directly against stock Lean's `lean.h` and linking it with
//! `libleap_exe_rt.a`: verifies cross-boundary allocation/free at small and large sizes (up to and
//! beyond `MI_SMALL_SIZE_MAX = 1024`), sticky RC + `lean_inc_ref_huge_n`, C external classes
//! (`foreach` under `mark_mt` / `mark_persistent` and `finalize`), once cells, closure application
//! including >16 args, and that none of the 25 `Init/System/IOError.lean` `lean_mk_io_*` symbols
//! are duplicated in `libleap_exe_rt.a`.
#![forbid(unsafe_code)]

use std::path::{Path, PathBuf};
use std::process::Command;

const INIT_IO_ERROR_EXPORTS: &[&str] = &[
    "lean_mk_io_user_error",
    "lean_mk_io_error_already_exists",
    "lean_mk_io_error_already_exists_file",
    "lean_mk_io_error_eof",
    "lean_mk_io_error_hardware_fault",
    "lean_mk_io_error_illegal_operation",
    "lean_mk_io_error_inappropriate_type",
    "lean_mk_io_error_inappropriate_type_file",
    "lean_mk_io_error_interrupted",
    "lean_mk_io_error_invalid_argument",
    "lean_mk_io_error_invalid_argument_file",
    "lean_mk_io_error_no_file_or_directory",
    "lean_mk_io_error_no_such_thing",
    "lean_mk_io_error_no_such_thing_file",
    "lean_mk_io_error_other_error",
    "lean_mk_io_error_permission_denied",
    "lean_mk_io_error_permission_denied_file",
    "lean_mk_io_error_protocol_error",
    "lean_mk_io_error_resource_busy",
    "lean_mk_io_error_resource_exhausted",
    "lean_mk_io_error_resource_exhausted_file",
    "lean_mk_io_error_resource_vanished",
    "lean_mk_io_error_time_expired",
    "lean_mk_io_error_unsatisfied_constraints",
    "lean_mk_io_error_unsupported_operation",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf()
}

fn find_lean_include() -> PathBuf {
    let tc_file = repo_root().join("leap/lean-meta/lean-toolchain");
    let raw = std::fs::read_to_string(&tc_file).expect("read lean-toolchain");
    let spec = raw.trim();
    let dir_name = spec.replace('/', "--").replace(':', "---");
    let elan_home = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(std::env::var("HOME").expect("HOME")).join(".elan"));
    let inc = elan_home.join("toolchains").join(dir_name).join("include");
    if inc.join("lean/lean.h").is_file() {
        return inc;
    }
    let out = Command::new("lean")
        .arg("--print-prefix")
        .output()
        .expect("run lean --print-prefix");
    assert!(out.status.success(), "lean --print-prefix failed");
    let prefix = PathBuf::from(String::from_utf8(out.stdout).unwrap().trim());
    let inc = prefix.join("include");
    assert!(inc.join("lean/lean.h").is_file(), "lean/lean.h not found under {}", inc.display());
    inc
}

fn find_staticlib() -> PathBuf {
    use std::sync::OnceLock;
    static LIB: OnceLock<PathBuf> = OnceLock::new();
    LIB.get_or_init(|| {
        let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
        let target_dir = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| manifest_dir.join("target"));
        let is_release = !cfg!(debug_assertions);
        let profile = if is_release { "release" } else { "debug" };
        let lib = target_dir.join(profile).join("libleap_exe_rt.a");
        let mut cmd = Command::new(env!("CARGO"));
        cmd.arg("build")
            .arg("--manifest-path")
            .arg(manifest_dir.join("Cargo.toml"))
            .arg("--lib");
        if is_release {
            cmd.arg("--release");
        }
        cmd.env("CARGO_TARGET_DIR", &target_dir);
        let st = cmd.status().expect("cargo build libleap_exe_rt.a");
        assert!(st.success(), "cargo build libleap_exe_rt.a failed");
        assert!(lib.is_file(), "libleap_exe_rt.a missing at {}", lib.display());
        lib
    })
    .clone()
}

#[test]
fn staticlib_has_no_init_io_error_duplicates() {
    let lib = find_staticlib();
    let out = Command::new("nm")
        .args(["--defined-only", "-g"])
        .arg(&lib)
        .output()
        .expect("run nm on libleap_exe_rt.a");
    assert!(out.status.success(), "nm failed");
    let text = String::from_utf8_lossy(&out.stdout);
    let defined: std::collections::HashSet<&str> = text
        .lines()
        .filter_map(|line| {
            let mut parts = line.split_whitespace();
            let _addr = parts.next()?;
            let _ty = parts.next()?;
            let sym = parts.next()?;
            Some(sym.strip_prefix('_').unwrap_or(sym))
        })
        .collect();
    let mut dupes = Vec::new();
    for &sym in INIT_IO_ERROR_EXPORTS {
        if defined.contains(sym) {
            dupes.push(sym);
        }
    }
    assert!(dupes.is_empty(), "libleap_exe_rt.a must not define Init IOError exports: {dupes:?}");
}

#[test]
fn c_program_against_stock_lean_h_links_and_passes() {
    let inc = find_lean_include();
    let lib = find_staticlib();
    let tmp = std::env::temp_dir().join(format!("leap-exe-rt-c-abi-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir tmp");

    let c_src = r#"
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <lean/lean.h>

/* Stand-ins for Init/System/IOError.lean exports referenced by lean_io_result_show_error. */
LEAN_EXPORT lean_object* lean_io_error_to_string(lean_object* err) {
    lean_dec(err);
    return lean_mk_string("mock-io-error");
}
LEAN_EXPORT lean_object* lean_mk_io_user_error(lean_object* s) {
    lean_object* r = lean_alloc_ctor(7, 1, 0);
    lean_ctor_set(r, 0, s);
    return r;
}

static int g_finalized = 0;
static int g_foreach_hits = 0;

static void ext_finalize(void* data) {
    lean_object* child = (lean_object*)data;
    if (child) lean_dec(child);
    g_finalized++;
}

static void ext_foreach(void* data, b_lean_obj_arg fn) {
    lean_object* child = (lean_object*)data;
    g_foreach_hits++;
    if (child) {
        lean_inc(fn);
        lean_inc(child);
        lean_object* r = lean_apply_1(fn, child);
        lean_dec(r);
    }
}

static lean_object* c_add2(lean_object* a, lean_object* b) {
    return lean_box(lean_unbox(a) + lean_unbox(b));
}

static lean_object* c_sum17(lean_object** args) {
    size_t s = 0;
    for (int i = 0; i < 17; i++) s += lean_unbox(args[i]);
    return lean_box(s);
}

static lean_object* g_once_val = NULL;
static lean_once_cell_t g_once_tok = LEAN_ONCE_CELL_INITIALIZER;
static int g_once_runs = 0;
static lean_object* init_once_val(void) {
    g_once_runs++;
    return lean_mk_string("from-c-once");
}

static lean_object* c_task_work(lean_object* unit) {
    (void)unit;
    return lean_box(21);
}

static lean_object* c_task_double(lean_object* x) {
    return lean_box(lean_unbox(x) * 2);
}

int main(void) {
    /* 1. Cross-boundary alloc/free across small (<=1024) and large (>1024) sizes, both directions. */
    size_t sizes[] = {32, 512, 1024, 2048, 8192};
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        size_t sz = sizes[i];
        lean_object* o = lean_alloc_object(sz);
        lean_set_st_header(o, 0, 0);
        assert(lean_is_exclusive(o));
        lean_dec(o);

        /* C-allocated scalar array freed by Rust (`lean_copy_sarray` consumes `sa`). */
        lean_object* sa = lean_alloc_sarray(1, sz, sz);
        memset(lean_sarray_cptr(sa), (int)(i + 1), sz);
        lean_object* sa2 = lean_copy_sarray(sa, sz + 16);
        assert(lean_sarray_size(sa2) == sz);
        assert(lean_sarray_cptr(sa2)[0] == (uint8_t)(i + 1));
        lean_dec(sa2);

        if (sz <= LEAN_MAX_CTOR_SCALARS_SIZE) {
            lean_object* c = lean_alloc_ctor(0, 0, (unsigned)sz);
            assert(lean_is_exclusive(c));
            lean_dec(c);
        }
    }

    /* 2. Sticky RC + lean_inc_ref_huge_n + lean_dec_ref_cold parity. */
    lean_object* s = lean_mk_string("sticky-test");
    lean_inc_ref_n(s, 0x10000000u);
    lean_inc_ref_n(s, 0x10000000u);
    lean_inc_ref_n(s, 0x10000000u);
    lean_inc_ref_n(s, 0x10000000u);
    /* Must now be sticky/persistent; decrementing must NOT free it. */
    for (int i = 0; i < 16; i++) lean_dec_ref(s);
    assert(strcmp(lean_string_cstr(s), "sticky-test") == 0);

    /* 3. External class foreach under lean_mark_mt + lean_mark_persistent, and finalize on drop. */
    lean_external_class* cls = lean_register_external_class(ext_finalize, ext_foreach);
    lean_object* child1 = lean_mk_string("ext-child-mt");
    lean_object* ext1 = lean_alloc_external(cls, child1);
    lean_mark_mt(ext1);
    assert(g_foreach_hits >= 1);
    assert(lean_is_mt(child1));
    lean_dec(ext1);
    assert(g_finalized == 1);

    lean_object* child2 = lean_mk_string("ext-child-persist");
    lean_object* ext2 = lean_alloc_external(cls, child2);
    lean_mark_persistent(ext2);
    assert(g_foreach_hits >= 2);
    assert(lean_is_persistent(child2));

    /* 4. lean_obj_once from stock lean.h. */
    lean_object* o1 = lean_obj_once(&g_once_val, &g_once_tok, init_once_val);
    lean_object* o2 = lean_obj_once(&g_once_val, &g_once_tok, init_once_val);
    assert(o1 == o2);
    assert(g_once_runs == 1);
    assert(lean_is_persistent(o1));
    assert(strcmp(lean_string_cstr(o1), "from-c-once") == 0);

    /* 5. Closure application via lean_apply_1, lean_apply_2, and >16-arg lean_apply_n. */
    lean_object* f2 = lean_alloc_closure((void*)c_add2, 2, 0);
    lean_object* f1 = lean_apply_1(f2, lean_box(19));
    lean_object* sum2 = lean_apply_1(f1, lean_box(23));
    assert(lean_unbox(sum2) == 42);

    lean_object* f17 = lean_alloc_closure((void*)c_sum17, 17, 0);
    lean_object* args[17];
    for (int i = 0; i < 17; i++) args[i] = lean_box((size_t)(i + 1));
    lean_object* sum17 = lean_apply_n(f17, 17, args);
    assert(lean_unbox(sum17) == 153);

    /* 6. BigNat / BigInt / Array / String C ABI. */
    lean_object* bn = lean_cstr_to_nat("1000000000000000000000000000000");
    lean_object* bn2 = lean_nat_add(bn, lean_box(7));
    assert(lean_nat_lt(bn, bn2));
    lean_dec(bn);
    lean_dec(bn2);

    lean_object* arr = lean_mk_empty_array();
    arr = lean_array_push(arr, lean_box(10));
    arr = lean_array_push(arr, lean_box(20));
    assert(lean_array_size(arr) == 2);
    assert(lean_object_data_byte_size(arr) == 24 + 2 * sizeof(void*));
    lean_dec(arr);

    /* 7. Task manager C ABI via lean.h (`lean_task_spawn`, `lean_task_map`, `lean_task_get`). */
    lean_init_task_manager_using(2);
    lean_object* work_fn = lean_alloc_closure((void*)c_task_work, 1, 0);
    lean_object* t1 = lean_task_spawn_core(work_fn, 0, false);
    lean_object* dbl_fn = lean_alloc_closure((void*)c_task_double, 1, 0);
    lean_object* t2 = lean_task_map_core(dbl_fn, t1, 0, false, false);
    assert(lean_unbox(lean_task_get(t2)) == 42);
    lean_dec(t2);
    lean_finalize_task_manager();

    puts("C_ABI_HEADER_OK");
    return 0;
}
"#;
    let c_path = tmp.join("harness.c");
    let bin_path = tmp.join("harness");
    std::fs::write(&c_path, c_src).expect("write harness.c");

    // Link with `--gc-sections` / `-dead_strip` (matching the standalone linker in `exe_build.rs`):
    // `libleap_exe_rt.a`'s `c_abi.rs` calls `Init/System/IOError.lean` exports (`lean_mk_io_user_error`,
    // `lean_io_error_to_string`) supplied by `libInit.a` in emitted Lean executables, so standalone C
    // harnesses without `libInit.a` discard unreferenced sections cleanly.
    let mut cc = Command::new("cc");
    cc.arg("-O2")
        .arg("-ffunction-sections")
        .arg("-fdata-sections")
        .arg(format!("-I{}", inc.display()))
        .arg(&c_path)
        .arg(&lib)
        .args(["-lm", "-lpthread", "-ldl"]);
    if cfg!(target_os = "macos") {
        cc.arg("-Wl,-dead_strip");
    } else {
        cc.arg("-Wl,--gc-sections");
    }
    cc.arg("-o").arg(&bin_path);
    let out = cc.output().expect("run cc");
    assert!(
        out.status.success(),
        "cc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Confirm a program that does not use `Lean` or the kernel links no `leap_kernel::`,
    // `leap_exe_kernel::`, or `leap_exe_lean::` code or kernel C-ABI entry points.
    let nm_out = Command::new("nm")
        .arg("-C")
        .arg(&bin_path)
        .output()
        .expect("run nm on harness");
    assert!(nm_out.status.success(), "nm on harness failed");
    let nm_text = String::from_utf8_lossy(&nm_out.stdout);
    let leaked: Vec<&str> = nm_text
        .lines()
        .filter(|l| {
            let sym = l.split_whitespace().nth(2).unwrap_or("");
            sym.starts_with("leap_kernel::")
                || sym.starts_with("leap_exe_kernel::")
                || sym.starts_with("leap_exe_lean::")
                || matches!(
                    sym,
                    "lean_add_decl"
                        | "lean_add_decl_without_checking"
                        | "lean_elab_add_decl"
                        | "lean_elab_add_decl_without_checking"
                        | "lean_kernel_check"
                        | "lean_kernel_whnf"
                        | "lean_kernel_is_def_eq"
                        | "lean_mk_cases_on"
                )
        })
        .collect();
    assert!(
        leaked.is_empty(),
        "plain C program unexpectedly linked kernel/Lean symbols: {:?}",
        &leaked[..leaked.len().min(10)]
    );

    let run = Command::new(&bin_path).output().expect("run harness");
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(
        run.status.success(),
        "harness failed ({:?}):\nstdout: {}\nstderr: {}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "C_ABI_HEADER_OK");
}

#[test]
fn task_manager_shutdown_exits_with_unresolved_promise_and_check_canceled_loop() {
    let inc = find_lean_include();
    let lib = find_staticlib();
    let tmp = std::env::temp_dir().join(format!("leap_exe_rt_shutdown_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir tmp");

    let c_src = r#"
#include <assert.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdio.h>
#include <lean/lean.h>

extern lean_object* lean_io_promise_new(void);
extern lean_object* lean_io_promise_result_opt(b_lean_obj_arg p);

static atomic_int g_loop_started = 0;

static lean_object* c_cancel_loop(lean_object* unit) {
    (void)unit;
    atomic_store(&g_loop_started, 1);
    while (!lean_io_check_canceled_core()) {
        sched_yield();
    }
    return lean_box(0);
}

static lean_object* c_map_noop(lean_object* x) {
    return x;
}

int main(void) {
    lean_init_task_manager_using(2);

    /* Case 1: unresolved promise with a keep_alive map continuation. */
    lean_object* p = lean_io_promise_new();
    lean_object* res_task = lean_io_promise_result_opt(p);
    lean_object* map_fn = lean_alloc_closure((void*)c_map_noop, 1, 0);
    lean_object* mapped = lean_task_map_core(map_fn, res_task, 0, false, true);
    (void)mapped;

    /* Case 2: background keep_alive task looping until `IO.checkCanceled` sees shutdown. */
    lean_object* loop_fn = lean_alloc_closure((void*)c_cancel_loop, 1, 0);
    lean_object* bg = lean_task_spawn_core(loop_fn, 0, true);
    while (atomic_load(&g_loop_started) == 0) {
        sched_yield();
    }

    /* Finalize must wake/cancel the loop task and ignore the unresolved promise continuation. */
    lean_finalize_task_manager();
    lean_dec(bg);
    lean_dec(mapped);
    lean_dec(p);
    puts("SHUTDOWN_OK");
    return 0;
}
"#;
    let c_path = tmp.join("shutdown.c");
    let bin_path = tmp.join("shutdown");
    std::fs::write(&c_path, c_src).expect("write shutdown.c");

    // Link with `--gc-sections` / `-dead_strip` (matching the standalone linker in `exe_build.rs`):
    // `libleap_exe_rt.a`'s `c_abi.rs` calls `Init/System/IOError.lean` exports (`lean_mk_io_user_error`,
    // `lean_io_error_to_string`) supplied by `libInit.a` in emitted Lean executables, so standalone C
    // harnesses without `libInit.a` discard unreferenced sections cleanly.
    let mut cc = Command::new("cc");
    cc.arg("-O2")
        .arg("-ffunction-sections")
        .arg("-fdata-sections")
        .arg(format!("-I{}", inc.display()))
        .arg(&c_path)
        .arg(&lib)
        .args(["-lm", "-lpthread", "-ldl"]);
    if cfg!(target_os = "macos") {
        cc.arg("-Wl,-dead_strip");
    } else {
        cc.arg("-Wl,--gc-sections");
    }
    cc.arg("-o").arg(&bin_path);
    let out = cc.output().expect("run cc");
    assert!(
        out.status.success(),
        "cc failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut child = Command::new(&bin_path)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn shutdown child");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let status = loop {
        if let Some(st) = child.try_wait().expect("try_wait") {
            break st;
        }
        if std::time::Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            let _ = std::fs::remove_dir_all(&tmp);
            panic!("shutdown child hung past 5s timeout");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    let out = child.wait_with_output().expect("collect shutdown output");
    let _ = std::fs::remove_dir_all(&tmp);
    assert!(
        status.success(),
        "shutdown child failed ({status:?}):\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "SHUTDOWN_OK");
}
