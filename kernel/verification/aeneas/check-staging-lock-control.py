#!/usr/bin/env python3
"""Negative controls for check-staging-lock.py: confirm real Charon-elaborated MIR and synthetic LLBC mutations are refused.

Usage: CHARON=... check-staging-lock-control.py
"""
import copy
import importlib.util
import json
import os
import pathlib
import subprocess
import sys
import tempfile

here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("staging_lock", here / "check-staging-lock.py")
staging_lock = importlib.util.module_from_spec(spec)
spec.loader.exec_module(staging_lock)

CARGO = """[package]
name = "leap_kernel"
version = "0.1.0"
edition = "2024"
"""

BASE_WRITE_STAGED = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let file = match writer.into_inner() {
        Ok(file) => file,
        Err(error) => return Err(staged.discard(error.into_error())),
    };
    if let Err(error) = file.sync_all() {
        return Err(staged.discard(error));
    }
    Ok(staged)
}"""

BASE_WRITE_BOOTSTRAP = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let result = match write_staged(destination) {
        Ok(staged) => staged.rename(destination),
        Err(error) => Err(error),
    };
    crate::storage::page_cache::unlock(guard);
    result
}"""


def crate(write_staged=BASE_WRITE_STAGED, write_bootstrap=BASE_WRITE_BOOTSTRAP, extra="",
          static_decl="static STAGING_LOCK: Mutex<()> = Mutex::new(());"):
    return f"""pub mod storage {{
    pub mod page_cache {{
        pub fn unlock<T>(guard: std::sync::MutexGuard<'_, T>) {{ drop(guard); }}
    }}
}}
pub mod snapshot {{
    use std::fs::{{self, File, OpenOptions}};
    use std::io::{{self, BufWriter}};
    use std::path::{{Path, PathBuf}};
    use std::sync::{{Mutex, PoisonError}};

    pub struct Staged {{
        path: PathBuf,
        settled: bool,
    }}

    impl Staged {{
        pub fn create(destination: &Path) -> io::Result<(Staged, File)> {{
            let path = destination.to_path_buf();
            let file = OpenOptions::new().write(true).create_new(true).open(&path)?;
            Ok((Staged {{ path, settled: false }}, file))
        }}
        pub fn rename(mut self, destination: &Path) -> io::Result<()> {{
            if let Err(error) = fs::rename(&self.path, destination) {{
                return Err(self.discard(error));
            }}
            self.settled = true;
            Ok(())
        }}
        pub fn discard(mut self, error: io::Error) -> io::Error {{
            let _ = fs::remove_file(&self.path);
            self.settled = true;
            error
        }}
    }}

    impl Drop for Staged {{
        fn drop(&mut self) {{
            if !self.settled {{
                let _ = fs::remove_file(&self.path);
            }}
        }}
    }}

    {static_decl}

    {write_staged}

    {write_bootstrap}

    {extra}
}}
"""


def compile_(work, source):
    (work / "src" / "lib.rs").write_text(source)
    llbc = work / "elaborated.llbc"
    if llbc.exists():
        llbc.unlink()
    run = subprocess.run([os.environ["CHARON"], "cargo", "--mir", "elaborated", "--dest-file", str(llbc)],
                         cwd=work, capture_output=True, text=True,
                         env={**os.environ, "CARGO_TARGET_DIR": str(work / "target")})
    if run.returncode != 0:
        raise SystemExit(f"charon failed on control crate:\n{run.stdout}{run.stderr}\n{source}")
    return llbc


def check(llbc):
    try:
        staging_lock.main(str(llbc))
    except SystemExit as refusal:
        return str(refusal)
    return None


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = pathlib.Path(tmp)
        (work / "src").mkdir()
        (work / "Cargo.toml").write_text(CARGO)
        base = compile_(work, crate())
        base_doc = json.load(open(base))
        translated = base_doc["translated"]
        files = {f["id"]: f for f in translated["files"]}
        pins = []
        for kind, decls in (("global", translated["global_decls"]), ("fun", translated["fun_decls"])):
            for decl in decls:
                name = staging_lock.guards.path(decl["item_meta"]) if decl else None
                if decl and any(p[:2] == (kind, name) for p in staging_lock.PINNED):
                    _, text = staging_lock.sources.span_text(files, decl, name)
                    pins.append((kind, name, " ".join(staging_lock.sources.lexemes(text, name))))
        staging_lock.PINNED = pins
        if len(pins) != 2 or check(base) is not None:
            raise SystemExit(f"the control's base crate failed: {check(base)}")

        # Controls for every finding:
        swapped_tuple_panic = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let _holder = (staged, writer);
    let _ = destination.exists();
    panic!("force unwind drop of tuple with Staged before BufWriter")
}"""
        generic_struct_drop_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let _holder = GenericPair { a: staged, b: writer };
    let _ = destination.exists();
    panic!("force unwind drop of GenericPair<Staged, BufWriter<File>>")
}"""
        generic_enum_drop_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    let _holder = GenericEnum::Both(staged, writer);
    let _ = destination.exists();
    panic!("force unwind drop of GenericEnum::Both(Staged, BufWriter<File>)")
}"""
        move_mixed_call_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    consume_two(staged, writer);
    Err(io::Error::other("unreachable"))
}"""
        move_compound_call_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let (staged, file) = Staged::create(destination)?;
    let writer = BufWriter::with_capacity(1 << 22, file);
    consume_one((staged, writer));
    Err(io::Error::other("unreachable"))
}"""
        projected_drop_ws = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let mut pair = Staged::create(destination)?;
    let _moved_file = pair.1;
    let writer = BufWriter::with_capacity(1 << 22, _moved_file);
    let _ = destination.exists();
    drop(pair.0);
    drop(writer);
    Err(io::Error::other("unreachable"))
}"""
        swapped_ws_unwind = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    use std::io::Write;
    let (staged, file) = Staged::create(destination)?;
    let mut _file_first = BufWriter::with_capacity(1 << 22, file);
    let _staged_second = staged;
    let _ = _file_first.flush();
    Ok(_staged_second)
}"""
        split_prefix_unwind = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    use std::io::Write;
    let (staged, file) = Staged::create(destination)?;
    let mut writer = BufWriter::with_capacity(1 << 22, file);
    { let _drop_staged_early = staged; }
    let _ = writer.flush();
    Err(io::Error::other("unreachable"))
}"""
        loop_cross_iter = """pub fn write_staged(destination: &Path) -> io::Result<Staged> {
    let mut i = 0u32;
    let mut held_file: Option<BufWriter<File>> = None;
    loop {
        if i == 0 {
            let (staged, file) = Staged::create(destination)?;
            held_file = Some(BufWriter::with_capacity(1 << 22, file));
            drop(staged);
        } else {
            let _ = held_file.take();
            break;
        }
        i += 1;
    }
    Err(io::Error::other("done"))
}"""
        unlock_before_rename = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let staged = write_staged(destination)?;
    crate::storage::page_cache::unlock(guard);
    staged.rename(destination)
}"""
        swapped_wb_order = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let staged = write_staged(destination)?;
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let result = staged.rename(destination);
    crate::storage::page_cache::unlock(guard);
    result
}"""
        swapped_wb_unwind = """pub fn write_bootstrap(destination: &Path) -> io::Result<()> {
    let guard = STAGING_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let staged = write_staged(destination)?;
    let _staged_first = staged;
    let _guard_second = guard;
    let _ = destination.exists();
    crate::storage::page_cache::unlock(_guard_second);
    _staged_first.rename(destination)
}"""


        mixed_inst_extra = '\n    pub struct GenericInner<T>(pub T);\n    pub struct GenericOuter<A, B> {\n        pub first: GenericInner<A>,\n        pub second: GenericInner<B>,\n    }\n    pub struct Other(pub u32);\n'
        mixed_inst_ws = '    pub(crate) fn write_staged(destination: &Path) -> io::Result<Staged> {\n        let (staged, file) = Staged::create(destination)?;\n        let writer = BufWriter::with_capacity(1 << 22, file);\n        let o0 = GenericOuter { first: GenericInner(Other(0)), second: GenericInner(Other(0)) };\n        let o1 = GenericOuter { first: GenericInner(Other(1)), second: GenericInner(Other(1)) };\n        let o2 = GenericOuter { first: GenericInner(Other(2)), second: GenericInner(Other(2)) };\n        let o3 = GenericOuter { first: GenericInner(Other(3)), second: GenericInner(Other(3)) };\n        let o4 = GenericOuter { first: GenericInner(Other(4)), second: GenericInner(Other(4)) };\n        let o5 = GenericOuter { first: GenericInner(Other(5)), second: GenericInner(Other(5)) };\n        let o6 = GenericOuter { first: GenericInner(Other(6)), second: GenericInner(Other(6)) };\n        let o7 = GenericOuter { first: GenericInner(Other(7)), second: GenericInner(Other(7)) };\n        let o8 = GenericOuter { first: GenericInner(Other(8)), second: GenericInner(Other(8)) };\n        let o9 = GenericOuter { first: GenericInner(Other(9)), second: GenericInner(Other(9)) };\n        drop(o0); drop(o1); drop(o2); drop(o3); drop(o4);\n        drop(o5); drop(o6); drop(o7); drop(o8); drop(o9);\n        let bad = GenericOuter { first: GenericInner(staged), second: GenericInner(writer) };\n        panic!("boom: {:?}", core::mem::size_of_val(&bad));\n    }'

        changes = [
            ("a second Mutex::new(())", crate(extra="pub fn rogue() -> Mutex<()> { Mutex::new(()) }"),
             "mentions Mutex<()> or Mutex<TypeVar>"),
            ("Mutex::<()>::default()", crate(extra="pub fn rogue_def() -> Mutex<()> { Mutex::default() }"),
             "mentions Mutex<()> or Mutex<TypeVar>"),
            ("Mutex::from(())", crate(extra="pub fn rogue_from() -> Mutex<()> { Mutex::from(()) }"),
             "mentions Mutex<()> or Mutex<TypeVar>"),
            ("a generic Mutex::new<T>", crate(extra="pub fn make_mutex<T>(x: T) -> Mutex<T> { Mutex::new(x) }"),
             "mentions Mutex<()> or Mutex<TypeVar>"),
            ("a struct field holding Mutex<()>", crate(extra="pub struct RogueHolder { pub m: Mutex<()> }"),
             "has a field owning/referencing Mutex<()> or Mutex<TypeVar>"),
            ("locking STAGING_LOCK outside write_bootstrap",
             crate(extra="pub fn rogue_lock() { let _g = STAGING_LOCK.lock(); }"),
             "mentions Mutex<()> or Mutex<TypeVar>"),
            ("a rogue std::fs::read outside ALLOWED_STD_FS",
             crate(extra="pub fn rogue_read(p: &Path) -> io::Result<Vec<u8>> { fs::read(p) }"),
             "outside ALLOWED_STD_FS"),
            ("rogue caller of write_staged outside write_bootstrap",
             crate(extra="pub fn rogue_ws(p: &Path) -> io::Result<()> { let _ = write_staged(p)?; Ok(()) }"),
             "outside ALLOWED_STAGING_HELPERS"),
            ("rogue caller of Staged::create outside write_staged",
             crate(extra="pub fn rogue_create(p: &Path) -> io::Result<()> { let _ = Staged::create(p)?; Ok(()) }"),
             "outside ALLOWED_STAGING_HELPERS"),
            ("indirect function-pointer call in leap_kernel",
             crate(extra="pub fn rogue_indirect(f: fn()) { f(); }"),
             "non-Regular / indirect call"),
            ("compound tuple (staged, writer) dropped on panic!",
             crate(write_staged=swapped_tuple_panic),
             "compound drop drops Staged before BufWriter"),
            ("generic struct GenericPair<Staged, BufWriter<File>> dropped on panic!",
             crate(write_staged=generic_struct_drop_ws, extra="pub struct GenericPair<A, B> { pub a: A, pub b: B }"),
             "compound drop drops Staged before BufWriter"),
            ("same-process mixed generic instantiations (10x GenericOuter<Other,Other> then GenericOuter<Staged,BufWriter>)",
             crate(extra=mixed_inst_extra, write_staged=mixed_inst_ws),
             "compound drop drops Staged before BufWriter"),
            ("generic enum GenericEnum::Both(Staged, BufWriter<File>) dropped on panic!",
             crate(write_staged=generic_enum_drop_ws, extra="pub enum GenericEnum<A, B> { Empty, Both(A, B) }"),
             "compound drop drops Staged before BufWriter"),
            ("single call consuming both Staged and BufWriter",
             crate(write_staged=move_mixed_call_ws, extra="pub fn consume_two<A, B>(_a: A, _b: B) {}"),
             "single call consumes both Staged and BufWriter"),
            ("call taking mixed compound (Staged, BufWriter<File>)",
             crate(write_staged=move_compound_call_ws, extra="pub fn consume_one<T>(_x: T) {}"),
             "compound drop drops Staged before BufWriter"),
            ("projected-place drop of Staged before BufWriter",
             crate(write_staged=projected_drop_ws),
             "before consuming BufWriter"),
            ("swapped unwind drop order in write_staged (Staged before BufWriter)",
             crate(write_staged=swapped_ws_unwind),
             "drops Staged before BufWriter"),
            ("prefix-to-cleanup split drop order in write_staged",
             crate(write_staged=split_prefix_unwind),
             "drops Staged before BufWriter"),
            ("cross-iteration loop drop order (Staged iter 0, File iter 1)",
             crate(write_staged=loop_cross_iter),
             "before"),
            ("unlock(guard) before staged.rename(destination) (call move)",
             crate(write_bootstrap=unlock_before_rename),
             "releases/drops Guard before consuming Staged"),
            ("write_staged called before STAGING_LOCK.lock()",
             crate(write_bootstrap=swapped_wb_order),
             "unexpected normal control-flow call paths"),
            ("swapped unwind drop order in write_bootstrap (Guard before Staged)",
             crate(write_bootstrap=swapped_wb_unwind),
             "drops Guard before Staged"),
            ("mutated write_bootstrap source lexeme",
             crate(write_bootstrap=BASE_WRITE_BOOTSTRAP.replace("let result =", "let _unused = (); let result =")),
             "source lexemes are not the reviewed ones"),
        ]
        for what, source, reason in changes:
            refusal = check(compile_(work, source))
            if refusal is None or reason not in refusal:
                raise SystemExit(f"check-staging-lock did not refuse {what} with '{reason}': {refusal}")
            print(f"refused ({what}): {next(l for l in refusal.splitlines() if reason in l)}")

        # Synthetic LLBC JSON controls for Charon translation Error and malformed Switch without branches.
        synthetic_cases = [
            ("synthetic Error statement in write_staged",
             staging_lock.WRITE_STAGED,
             {"span": {}, "kind": {"Error": "synthetic"}},
             "unhandled dict statement kind 'Error'"),
            ("synthetic Switch without branches in write_staged",
             staging_lock.WRITE_STAGED,
             {"span": {}, "kind": {"Switch": {"data": "synthetic"}}},
             "malformed Switch without 'branches' list"),
            ("synthetic Switch without branches in write_bootstrap",
             staging_lock.WRITE_BOOTSTRAP,
             {"span": {}, "kind": {"Switch": {"data": "synthetic"}}},
             "malformed Switch without 'branches' list"),
        ]
        for what, target_fun, bad_stmt, reason in synthetic_cases:
            doc = copy.deepcopy(base_doc)
            injected = False
            for d in doc["translated"]["fun_decls"]:
                if d and staging_lock.guards.path(d["item_meta"]) == target_fun:
                    d["body"]["Structured"]["body"]["statements"].insert(0, bad_stmt)
                    injected = True
                    break
            if not injected:
                raise SystemExit(f"could not locate {target_fun} for {what}")
            syn = work / "synthetic.llbc"
            syn.write_text(json.dumps(doc))
            refusal = check(syn)
            if refusal is None or reason not in refusal:
                raise SystemExit(f"check-staging-lock did not refuse {what} with '{reason}': {refusal}")
            print(f"refused ({what}): {next(l for l in refusal.splitlines() if reason in l)}")

    total = len(changes) + len(synthetic_cases)
    print(f"check-staging-lock-control: base crate OK and {total} controls refused ({len(changes)} Charon + {len(synthetic_cases)} synthetic)")


if __name__ == "__main__":
    if len(sys.argv) != 1:
        sys.exit("usage: check-staging-lock-control.py")
    main()
