#![forbid(unsafe_code)]
//! Pure safe-Rust direct reader for Lean 4 `.olean` / `.olean.server` / `.olean.private` compacted regions.
//!
//! Validates the `.olean` header, exact toolchain identity, `data_size`, trailer (`num_closures == 0 && num_libs == 0`),
//! and non-overlapping base spans on open, then validates every visited object on demand (alignment, bounds, strict DAG
//! ordering `child_off < parent_off` within a part or into an earlier part, `rc == 0`, constructor tag/arity/size, UTF-8
//! NUL-terminated strings, and self-owned GMP limbs).
//!
//! Unlike `lean_rt::verified::Image`, this reader performs zero `unsafe`, zero full-file pointer relocation, zero
//! `AtomicPtr` buffer duplication, and never traverses `ModuleData.entries` (environment extensions).

use lean_rt::verified::Toolchain;
use num_bigint::BigUint;
use std::borrow::Cow;
use std::io::{self, Read};
use std::path::Path;

const HEADER: usize = 88;
const DATA_OFFSET: usize = HEADER + 8;
const VERSION: u8 = 4;
const GMP: u8 = 1;
const MAX_CTOR_TAG: u8 = 243;
const ARRAY_TAG: u8 = 246;
const STRING_TAG: u8 = 249;
const MPZ_TAG: u8 = 250;
const THUNK_TAG: u8 = 251;

/// Reusable per-thread byte buffers to avoid repeated heap allocations when scanning thousands of `.olean` files.
#[derive(Default)]
pub(super) struct OleanBufPool {
    bufs: [Vec<u8>; 3],
}

struct SafePart<'a> {
    bytes: Cow<'a, [u8]>,
    base: usize,
    data_end: usize,
    root: usize,
}

impl<'a> SafePart<'a> {
    #[inline(always)]
    fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ObjRef {
    pub(super) part: usize,
    pub(super) off: usize,
    pub(super) addr: u64,
    pub(super) tag: u8,
    pub(super) objs: usize,
    pub(super) cs_sz: usize,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Val {
    Scalar(u64),
    Heap(ObjRef),
}

pub(super) struct SafeOlean<'a> {
    parts: Vec<SafePart<'a>>,
}

#[inline(always)]
fn read_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
fn read_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn read_i32(b: &[u8], off: usize) -> i32 {
    i32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn read_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ])
}

fn read_regular_file_into(path: &Path, buf: &mut Vec<u8>) -> Result<bool, String> {
    use std::os::unix::fs::OpenOptionsExt;
    buf.clear();
    let mut f = match std::fs::OpenOptions::new().read(true).custom_flags(libc::O_NONBLOCK).open(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let meta = f.metadata().map_err(|e| format!("{}: {e}", path.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: not a regular file", path.display()));
    }
    let sz = meta.len() as usize;
    if buf.capacity() < sz {
        buf.reserve(sz - buf.len());
    }
    f.read_to_end(buf).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(true)
}

fn read_regular_file(path: &Path) -> Result<Option<Vec<u8>>, String> {
    let mut buf = Vec::new();
    if read_regular_file_into(path, &mut buf)? { Ok(Some(buf)) } else { Ok(None) }
}

fn parse_part<'a>(
    bytes: Cow<'a, [u8]>,
    path: &Path,
    toolchain: &Toolchain<'_>,
    earlier: &[SafePart<'a>],
) -> Result<SafePart<'a>, String> {
    let at = |what: String| format!("{}: {what}", path.display());
    let len = bytes.len();
    if len < DATA_OFFSET + 16 || len % 8 != 0 {
        return Err(at(format!("{len} bytes, not an image")));
    }
    if &bytes[0..5] != b"olean" {
        return Err(at("not an image (no `olean` magic)".into()));
    }
    if bytes[5] != VERSION {
        return Err(at(format!("image format {}, not {VERSION}", bytes[5])));
    }
    if bytes[6] != GMP {
        return Err(at(format!("flags {}, not GMP's big numbers", bytes[6])));
    }
    let version = &bytes[7..40];
    let named = version.split(|&b| b == 0).next().unwrap_or_default();
    if named != toolchain.version.as_bytes() || version[named.len()..].iter().any(|&b| b != 0) {
        return Err(at(format!("written by Lean {:?}, not {}", String::from_utf8_lossy(named), toolchain.version)));
    }
    if &bytes[40..80] != toolchain.githash.as_bytes() {
        return Err(at(format!(
            "written by the Lean build {:?}, not {}",
            String::from_utf8_lossy(&bytes[40..80]),
            toolchain.githash
        )));
    }
    let base = read_u64(&bytes, 80) as usize;
    let data_size = read_u64(&bytes, HEADER) as usize;
    if data_size < 8 || data_size % 8 != 0 {
        return Err(at(format!("data_size {data_size:#x}")));
    }
    let Some(data_end) = DATA_OFFSET.checked_add(data_size).filter(|&end| end + 8 == len) else {
        return Err(at(format!("data_size {data_size:#x} does not match image length {len:#x}")));
    };
    let num_closures = read_u32(&bytes, data_end);
    let num_libs = read_u32(&bytes, data_end + 4);
    if num_closures != 0 || num_libs != 0 {
        return Err(at(format!("image trailer has {num_closures} closures and {num_libs} libs")));
    }
    if base % 8 != 0 || base.checked_add(data_end).is_none() {
        return Err(at(format!("base address {base:#x}")));
    }
    if let Some(p) = earlier.iter().find(|p| base < p.base + p.data_end && p.base < base + data_end) {
        return Err(at(format!("base address {base:#x} overlaps an earlier part's at {:#x}", p.base)));
    }
    if data_end > u32::MAX as usize {
        return Err(at(format!("{data_end} bytes, more than a part holds")));
    }
    let root = read_u64(&bytes, DATA_OFFSET) as usize;
    Ok(SafePart { bytes, base, data_end, root })
}

impl<'a> SafeOlean<'a> {
    /// Read `olean` into reusable per-thread scratch buffers, plus `.server`/`.private` when
    /// `load_extra_if_module` is true and part 0 has `is_module = true`. Copying into private buffers
    /// isolates a single open's snapshot from concurrent on-disk edits during decode without repeated
    /// heap allocations across large discovery / index-scan passes.
    pub(super) fn open_with_pool<'p>(
        olean: &Path,
        load_extra_if_module: bool,
        toolchain: &Toolchain<'_>,
        pool: &'p mut OleanBufPool,
    ) -> Result<SafeOlean<'p>, String> {
        if !read_regular_file_into(olean, &mut pool.bufs[0])? {
            return Err(format!("{}: file not found", olean.display()));
        }
        let mut s_path_opt = None;
        let mut p_path_opt = None;
        if load_extra_if_module {
            let is_module = {
                let p0 = parse_part(Cow::Borrowed(pool.bufs[0].as_slice()), olean, toolchain, &[])?;
                let probe = SafeOlean { parts: vec![p0] };
                probe.module_header(0)?.0
            };
            if is_module {
                let s_file = super::leanchecker::adjust_olean_level(olean, ".server");
                if read_regular_file_into(&s_file, &mut pool.bufs[1])? {
                    let p_file = super::leanchecker::adjust_olean_level(olean, ".private");
                    if read_regular_file_into(&p_file, &mut pool.bufs[2])? {
                        p_path_opt = Some(p_file);
                    }
                    s_path_opt = Some(s_file);
                }
            }
        }
        let [b0, b1, b2] = &pool.bufs;
        let mut parts: Vec<SafePart<'p>> = Vec::with_capacity(3);
        parts.push(parse_part(Cow::Borrowed(b0.as_slice()), olean, toolchain, &parts)?);
        if let Some(ref sf) = s_path_opt {
            parts.push(parse_part(Cow::Borrowed(b1.as_slice()), sf, toolchain, &parts)?);
        }
        if let Some(ref pf) = p_path_opt {
            parts.push(parse_part(Cow::Borrowed(b2.as_slice()), pf, toolchain, &parts)?);
        }
        Ok(SafeOlean { parts })
    }

    /// Read `olean` into owned immutable buffers, plus `.server`/`.private` when `load_extra_if_module`
    /// is true and part 0 has `is_module = true`. Copying into private buffers isolates this open's
    /// snapshot from concurrent on-disk edits while the cached image is held across cone passes.
    pub(super) fn open_owned(
        olean: &Path,
        load_extra_if_module: bool,
        toolchain: &Toolchain<'_>,
    ) -> Result<SafeOlean<'static>, String> {
        let b0 = read_regular_file(olean)?.ok_or_else(|| format!("{}: file not found", olean.display()))?;
        let p0 = parse_part(Cow::Owned(b0), olean, toolchain, &[])?;
        let mut olean_img = SafeOlean { parts: Vec::with_capacity(3) };
        olean_img.parts.push(p0);
        if load_extra_if_module {
            let (is_module, _) = olean_img.module_header(0)?;
            if is_module {
                let s_file = super::leanchecker::adjust_olean_level(olean, ".server");
                if let Some(b1) = read_regular_file(&s_file)? {
                    let p1 = parse_part(Cow::Owned(b1), &s_file, toolchain, &olean_img.parts)?;
                    olean_img.parts.push(p1);
                    let p_file = super::leanchecker::adjust_olean_level(olean, ".private");
                    if let Some(b2) = read_regular_file(&p_file)? {
                        let p2 = parse_part(Cow::Owned(b2), &p_file, toolchain, &olean_img.parts)?;
                        olean_img.parts.push(p2);
                    }
                }
            }
        }
        Ok(olean_img)
    }

    pub(super) fn byte_len(&self) -> usize {
        self.parts.iter().map(|p| p.bytes.len()).sum()
    }

    pub(super) fn num_parts(&self) -> usize {
        self.parts.len()
    }

    pub(super) fn root(&self, part_idx: usize) -> Result<ObjRef, String> {
        let p = &self.parts[part_idx];
        match self.resolve_ptr(p.root as u64, part_idx, p.data_end)? {
            Val::Heap(o) => Ok(o),
            Val::Scalar(_) => Err("olean root is a scalar, not a ModuleData".into()),
        }
    }

    #[inline]
    pub(super) fn resolve_ptr(&self, mut ptr: u64, mut parent_part: usize, mut parent_off: usize) -> Result<Val, String> {
        let mut thunk_depth = 0u32;
        loop {
            if ptr & 1 == 1 {
                return Ok(Val::Scalar(ptr >> 1));
            }
            if ptr & 7 != 0 {
                return Err(format!("unaligned olean pointer {ptr:#x}"));
            }
            let addr = ptr as usize;
            let mut found: Option<(usize, usize)> = None;
            // Fast path: check `parent_part` first (most pointers are intra-part).
            let cur = &self.parts[parent_part];
            if addr >= cur.base + DATA_OFFSET + 8 && addr < cur.base + parent_off {
                let off = addr - cur.base;
                if off + 8 <= cur.data_end {
                    found = Some((parent_part, off));
                }
            } else {
                for pi in (0..parent_part).rev() {
                    let ep = &self.parts[pi];
                    if addr >= ep.base + DATA_OFFSET + 8 && addr < ep.base + ep.data_end {
                        let off = addr - ep.base;
                        if off + 8 <= ep.data_end {
                            found = Some((pi, off));
                            break;
                        }
                    }
                }
            }
            let Some((part, off)) = found else {
                return Err(format!("olean pointer {ptr:#x} outside valid earlier object span"));
            };
            let p = &self.parts[part];
            let pb = p.bytes();
            let rc = read_i32(pb, off);
            if rc != 0 {
                return Err(format!("olean object at {off:#x} has rc={rc}, expected 0"));
            }
            let cs_sz = read_u16(pb, off + 4) as usize;
            let objs = pb[off + 6] as usize;
            let tag = pb[off + 7];
            if tag == THUNK_TAG {
                thunk_depth += 1;
                if thunk_depth > 64 {
                    return Err("olean thunk chain too deep".into());
                }
                if off + 24 > p.data_end {
                    return Err("truncated olean thunk".into());
                }
                if read_u64(pb, off + 16) != 0 {
                    return Err("unforced thunk in olean".into());
                }
                let val = read_u64(pb, off + 8);
                if val == 0 {
                    return Err("null thunk value in olean".into());
                }
                ptr = val;
                parent_part = part;
                parent_off = off;
                continue;
            }
            if tag <= MAX_CTOR_TAG {
                if cs_sz < 8 + 8 * objs || off + cs_sz > p.data_end {
                    return Err(format!("olean ctor at {off:#x} invalid size {cs_sz} for {objs} fields"));
                }
            }
            return Ok(Val::Heap(ObjRef { part, off, addr: ptr, tag, objs, cs_sz }));
        }
    }

    #[inline(always)]
    pub(super) fn expect_ctor(&self, val: Val, tag: u8, objs: usize, min_size: usize, what: &str) -> Result<ObjRef, String> {
        let Val::Heap(o) = val else {
            return Err(format!("expected {what} ctor, got scalar"));
        };
        self.check_ctor(o, tag, objs, min_size, what)?;
        Ok(o)
    }

    #[inline(always)]
    pub(super) fn check_ctor(&self, o: ObjRef, tag: u8, objs: usize, min_size: usize, what: &str) -> Result<(), String> {
        if o.tag != tag || o.objs != objs || o.cs_sz < min_size {
            return Err(format!(
                "expected {what} (tag={tag}, objs={objs}, size>={min_size}), got tag={} objs={} size={}",
                o.tag, o.objs, o.cs_sz
            ));
        }
        Ok(())
    }

    #[inline(always)]
    pub(super) fn field(&self, o: ObjRef, idx: usize) -> Result<Val, String> {
        debug_assert!(idx < o.objs);
        let p = &self.parts[o.part];
        let ptr = read_u64(p.bytes(), o.off + 8 + 8 * idx);
        self.resolve_ptr(ptr, o.part, o.off)
    }

    #[inline(always)]
    pub(super) fn field_heap(&self, o: ObjRef, idx: usize, what: &str) -> Result<ObjRef, String> {
        match self.field(o, idx)? {
            Val::Heap(h) => Ok(h),
            Val::Scalar(_) => Err(format!("expected heap object for {what}, got scalar")),
        }
    }

    #[inline(always)]
    pub(super) fn scalar_u8(&self, o: ObjRef, byte_off: usize) -> u8 {
        let p = &self.parts[o.part];
        p.bytes()[o.off + 8 + 8 * o.objs + byte_off]
    }

    #[inline(always)]
    pub(super) fn scalar_u32(&self, o: ObjRef, byte_off: usize) -> u32 {
        let p = &self.parts[o.part];
        read_u32(p.bytes(), o.off + 8 + 8 * o.objs + byte_off)
    }

    #[inline]
    pub(super) fn array_len(&self, o: ObjRef) -> Result<usize, String> {
        if o.tag != ARRAY_TAG {
            return Err(format!("expected Array (tag {ARRAY_TAG}), got tag {}", o.tag));
        }
        let p = &self.parts[o.part];
        let rest = p.data_end - o.off;
        if rest < 24 {
            return Err("truncated olean Array".into());
        }
        let n = read_u64(p.bytes(), o.off + 8) as usize;
        let cap = read_u64(p.bytes(), o.off + 16) as usize;
        if n > cap || cap.checked_mul(8).and_then(|b| b.checked_add(24)).is_none_or(|s| s > rest) {
            return Err(format!("invalid olean Array len={n} cap={cap}"));
        }
        Ok(n)
    }

    #[inline(always)]
    pub(super) fn array_get(&self, arr: ObjRef, idx: usize) -> Result<Val, String> {
        let p = &self.parts[arr.part];
        let ptr = read_u64(p.bytes(), arr.off + 24 + 8 * idx);
        self.resolve_ptr(ptr, arr.part, arr.off)
    }

    #[inline]
    pub(super) fn string_str(&self, val: Val) -> Result<&str, String> {
        let Val::Heap(o) = val else {
            return Err("expected String, got scalar".into());
        };
        if o.tag != STRING_TAG {
            return Err(format!("expected String (tag {STRING_TAG}), got tag {}", o.tag));
        }
        let p = &self.parts[o.part];
        let rest = p.data_end - o.off;
        if rest < 32 {
            return Err("truncated olean String".into());
        }
        let n = read_u64(p.bytes(), o.off + 8) as usize;
        let cap = read_u64(p.bytes(), o.off + 16) as usize;
        if n == 0 || n > cap || cap.checked_add(32).is_none_or(|s| s > rest) {
            return Err(format!("invalid olean String len={n} cap={cap}"));
        }
        let data = &p.bytes()[o.off + 32..o.off + 32 + n];
        if data[n - 1] != 0 {
            return Err("unterminated olean String".into());
        }
        std::str::from_utf8(&data[..n - 1]).map_err(|_| "invalid UTF-8 in olean String".to_string())
    }

    #[inline]
    pub(super) fn nat_u64(&self, val: Val) -> Result<u64, String> {
        match val {
            Val::Scalar(s) => Ok(s),
            Val::Heap(o) => {
                let big = self.mpz_biguint(o)?;
                u64::try_from(&big).map_err(|_| "Nat value exceeds u64".to_string())
            }
        }
    }

    #[inline]
    pub(super) fn nat_u32(&self, val: Val, what: &str) -> Result<u32, String> {
        match val {
            Val::Scalar(s) => u32::try_from(s).map_err(|_| format!("{what}: not a count below 2^32")),
            Val::Heap(o) => {
                let big = self.mpz_biguint(o)?;
                u32::try_from(&big).map_err(|_| format!("{what}: not a count below 2^32"))
            }
        }
    }

    pub(super) fn mpz_biguint(&self, o: ObjRef) -> Result<BigUint, String> {
        if o.tag != MPZ_TAG {
            return Err(format!("expected Nat MPZ (tag {MPZ_TAG}), got tag {}", o.tag));
        }
        let p = &self.parts[o.part];
        let rest = p.data_end - o.off;
        if rest < 24 {
            return Err("truncated olean MPZ".into());
        }
        let limbs_signed = read_i32(p.bytes(), o.off + 12);
        if limbs_signed < 0 {
            return Err("negative nat literal in .olean".into());
        }
        let limbs = limbs_signed as usize;
        if limbs == 0 {
            return Err("olean MPZ with zero limbs".into());
        }
        if limbs.checked_mul(8).and_then(|b| b.checked_add(24)).is_none_or(|s| s > rest) {
            return Err(format!("invalid olean MPZ limbs {limbs}"));
        }
        if read_u64(p.bytes(), o.off + 16) as usize != p.base + o.off + 24 {
            return Err("olean MPZ limbs not its own".into());
        }
        Ok(BigUint::from_bytes_le(&p.bytes()[o.off + 24..o.off + 24 + limbs * 8]))
    }

    /// Read `(is_module, imports_array_obj)` from `ModuleData` root of `part_idx`.
    pub(super) fn module_header(&self, part_idx: usize) -> Result<(bool, ObjRef), String> {
        let root = self.root(part_idx)?;
        self.check_ctor(root, 0, 7, 65, "Lean.ModuleData")?;
        let is_module = self.scalar_u8(root, 0) != 0;
        let imports = self.field_heap(root, 0, "ModuleData.imports")?;
        let _ = self.array_len(imports)?;
        Ok((is_module, imports))
    }

    /// Read `(is_module, constants_array_obj)` from `ModuleData` root of `part_idx`.
    pub(super) fn module_constants(&self, part_idx: usize) -> Result<(bool, ObjRef), String> {
        let root = self.root(part_idx)?;
        self.check_ctor(root, 0, 7, 65, "Lean.ModuleData")?;
        let is_module = self.scalar_u8(root, 0) != 0;
        let constants = self.field_heap(root, 2, "ModuleData.constants")?;
        let _ = self.array_len(constants)?;
        Ok((is_module, constants))
    }

    /// Format a `Lean.Name` into dotted text (for module import names).
    pub(super) fn name_to_string(&self, val: Val) -> Result<String, String> {
        let mut segs: Vec<Result<&str, u64>> = Vec::new();
        let mut cur = val;
        loop {
            match cur {
                Val::Scalar(0) => break,
                Val::Scalar(s) => return Err(format!("invalid Lean.Name scalar {s}")),
                Val::Heap(o) => match o.tag {
                    1 => {
                        self.check_ctor(o, 1, 2, 32, "Lean.Name.str")?;
                        let s = self.string_str(self.field(o, 1)?)?;
                        segs.push(Ok(s));
                        cur = self.field(o, 0)?;
                    }
                    2 => {
                        self.check_ctor(o, 2, 2, 32, "Lean.Name.num")?;
                        let k = self.nat_u64(self.field(o, 1)?)?;
                        segs.push(Err(k));
                        cur = self.field(o, 0)?;
                    }
                    t => return Err(format!("invalid Lean.Name tag {t}")),
                },
            }
        }
        let mut out = String::new();
        for (i, seg) in segs.into_iter().rev().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match seg {
                Ok(s) => out.push_str(s),
                Err(k) => out.push_str(&k.to_string()),
            }
        }
        Ok(out)
    }

    /// Decode `Array Lean.Import` into `Vec<PlanImport>`.
    pub(super) fn decode_imports(&self, imports_arr: ObjRef) -> Result<Vec<super::plan::Import>, String> {
        let n = self.array_len(imports_arr)?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let imp = self.expect_ctor(self.array_get(imports_arr, i)?, 0, 1, 19, "Lean.Import")?;
            let module = self.name_to_string(self.field(imp, 0)?)?;
            let import_all = self.scalar_u8(imp, 0) != 0;
            let is_exported = self.scalar_u8(imp, 1) != 0;
            let is_meta = self.scalar_u8(imp, 2) != 0;
            out.push(super::plan::Import { module, import_all, is_exported, is_meta });
        }
        Ok(out)
    }

    /// Iterate a `List` value, invoking `f` on each element.
    pub(super) fn for_each_list<F: FnMut(Val) -> Result<(), String>>(&self, mut cur: Val, mut f: F) -> Result<(), String> {
        loop {
            match cur {
                Val::Scalar(0) => return Ok(()),
                Val::Scalar(s) => return Err(format!("invalid List scalar {s}")),
                Val::Heap(o) => {
                    self.check_ctor(o, 1, 2, 24, "List.cons")?;
                    f(self.field(o, 0)?)?;
                    cur = self.field(o, 1)?;
                }
            }
        }
    }

    /// Return `(first_elem, has_second)` of a `List` value (for fast mutual-group detection).
    pub(super) fn list_head_and_multi(&self, cur: Val) -> Result<(Option<Val>, bool), String> {
        match cur {
            Val::Scalar(0) => Ok((None, false)),
            Val::Scalar(s) => Err(format!("invalid List scalar {s}")),
            Val::Heap(o) => {
                self.check_ctor(o, 1, 2, 24, "List.cons")?;
                let first = self.field(o, 0)?;
                let tail = self.field(o, 1)?;
                let multi = match tail {
                    Val::Scalar(0) => false,
                    Val::Heap(o2) => {
                        self.check_ctor(o2, 1, 2, 24, "List.cons")?;
                        true
                    }
                    Val::Scalar(s) => return Err(format!("invalid List tail scalar {s}")),
                };
                Ok((Some(first), multi))
            }
        }
    }
}
