//! Per-module compiler metadata (`ExeMeta`) and verbatim Lean 4.37.0 symbol mangling for
//! standalone direct-LLVM executables (`#![forbid(unsafe_code)]`).
//!
//! Captures all compiler environment decisions that `Lean.IR.Decl` alone drops (`modPkgExt`,
//! `isModule`, ordered `Import` phases, `metaExt`, `builtinInitAttr` vs `regularInitAttr`,
//! `exportAttr`, `externAttr` including empty extern entries and inline patterns, closed terms,
//! and `main`'s return type), and hashes every field into object cache keys.
#![forbid(unsafe_code)]

use crate::exe_borrow::{BorrowDeclInput, BorrowWorkerSummary, FnExcl, ParamAps, analyze_module_borrow};
use lean_rt::images::Images;
use lean_rt::ir::{Resolve, Ty, decode_code, decode_head};
use lean_rt::name::to_string as name_string;
use lean_rt::obj::Ref;
use lean_rt::region::module_data;
use lean_rt::view::Str;
use lean_rt::views::{IrDecl, Name, NameView};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fmt::{self, Write};

mod ty_serde {
    use lean_rt::ir::Ty;
    use serde::{Deserialize, Deserializer, Serializer};

    pub(super) fn to_u8(ty: Ty) -> u8 {
        match ty {
            Ty::Float => 0,
            Ty::U8 => 1,
            Ty::U16 => 2,
            Ty::U32 => 3,
            Ty::U64 => 4,
            Ty::USize => 5,
            Ty::Erased => 6,
            Ty::Object => 7,
            Ty::TObject => 8,
            Ty::Float32 => 9,
            Ty::Struct => 10,
            Ty::Union => 11,
            Ty::Tagged => 12,
            Ty::Void => 13,
        }
    }

    pub(super) fn from_u8(v: u8) -> Result<Ty, String> {
        match v {
            0 => Ok(Ty::Float),
            1 => Ok(Ty::U8),
            2 => Ok(Ty::U16),
            3 => Ok(Ty::U32),
            4 => Ok(Ty::U64),
            5 => Ok(Ty::USize),
            6 => Ok(Ty::Erased),
            7 => Ok(Ty::Object),
            8 => Ok(Ty::TObject),
            9 => Ok(Ty::Float32),
            10 => Ok(Ty::Struct),
            11 => Ok(Ty::Union),
            12 => Ok(Ty::Tagged),
            13 => Ok(Ty::Void),
            _ => Err(format!("invalid IR Ty tag {v}")),
        }
    }

    pub fn serialize<S: Serializer>(ty: &Ty, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_u8(to_u8(*ty))
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Ty, D::Error> {
        let v = u8::deserialize(d)?;
        from_u8(v).map_err(serde::de::Error::custom)
    }

    pub mod vec {
        use super::*;
        use serde::ser::SerializeSeq;

        pub fn serialize<S: Serializer>(tys: &[Ty], s: S) -> Result<S::Ok, S::Error> {
            let mut seq = s.serialize_seq(Some(tys.len()))?;
            for &ty in tys {
                seq.serialize_element(&to_u8(ty))?;
            }
            seq.end()
        }

        pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<Ty>, D::Error> {
            let raw = Vec::<u8>::deserialize(d)?;
            raw.into_iter()
                .map(|v| from_u8(v).map_err(serde::de::Error::custom))
                .collect()
        }
    }
}

// ============================================================================
// 1. Verbatim Lean 4.37.0 `Lean/Compiler/NameMangling.lean` & `ModPkgExt.lean`
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InitPhase {
    All,
    Runtime,
    Comptime,
}

/// An exact component of a Lean `Name` (`Name.str` vs `Name.num`), preserving embedded dots and
/// distinguishing numeric components from digit-only string components.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum NameSeg {
    Str(String),
    Num(u64),
}

/// Exact, thread-safe representation of a Lean `Name` (root-to-leaf segments).
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ExeName(pub Vec<NameSeg>);

impl ExeName {
    /// Extract exact components directly from a Lean `Name` object without dotted-string flattening.
    pub fn from_lean(mut n: Ref<'_, Name>) -> Self {
        let mut rev = Vec::new();
        loop {
            match n.view() {
                NameView::Anonymous => break,
                NameView::Str(x) => {
                    rev.push(NameSeg::Str(x.str().as_str().to_owned()));
                    n = x.pre();
                }
                NameView::Num(x) => {
                    let num = x.i().small().map(|k| k as u64).unwrap_or_else(|| {
                        x.i().big().iter_u64_digits().next().unwrap_or(0)
                    });
                    rev.push(NameSeg::Num(num));
                    n = x.pre();
                }
            }
        }
        rev.reverse();
        Self(rev)
    }

    pub fn from_strs(segs: &[&str]) -> Self {
        Self(segs.iter().map(|s| NameSeg::Str((*s).to_owned())).collect())
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn is_main(&self) -> bool {
        matches!(self.0.as_slice(), [NameSeg::Str(s)] if s == "main")
    }

    /// Port of `LCNF.isBoxedName` (`LCNF/Types.lean:359`).
    pub fn is_boxed(&self) -> bool {
        matches!(self.0.last(), Some(NameSeg::Str(s)) if s == "_boxed")
    }

    /// Whether `self` is in namespace `top` (`top` itself or `top.*`).
    pub fn is_in_namespace(&self, top: &str) -> bool {
        matches!(self.0.first(), Some(NameSeg::Str(s)) if s == top)
    }

    /// Whether `self` equals the simple all-string path `segs`.
    pub fn matches_strs(&self, segs: &[&str]) -> bool {
        self.0.len() == segs.len()
            && self
                .0
                .iter()
                .zip(segs)
                .all(|(a, &b)| matches!(a, NameSeg::Str(s) if s == b))
    }

    /// Whether `self` is a compiler-extracted closed term (`..._closed_<k>`, optionally followed by
    /// macro hygiene `._@.<module>.<hash>._hygCtx._hyg.<k>`).
    pub fn is_closed_term(&self) -> bool {
        for (i, seg) in self.0.iter().enumerate() {
            if let NameSeg::Str(s) = seg
                && let Some(rest) = s.strip_prefix("_closed_")
                && !rest.is_empty()
                && rest.bytes().all(|b| b.is_ascii_digit())
            {
                return match self.0.get(i + 1) {
                    None => true,
                    Some(NameSeg::Str(next)) => next == "_@",
                    _ => false,
                };
            }
        }
        false
    }

    /// Port of `Name.mangle` (`NameMangling.lean:109-128`).
    pub fn mangle(&self, pre: &str) -> String {
        mangle_name_segs(&self.0, pre)
    }

    /// Hash exact segment kinds and contents into a blake3 hasher.
    pub fn hash_into(&self, h: &mut blake3::Hasher) {
        h.update(&(self.0.len() as u64).to_le_bytes());
        for seg in &self.0 {
            match seg {
                NameSeg::Str(s) => {
                    h.update(&[0])
                        .update(&(s.len() as u64).to_le_bytes())
                        .update(s.as_bytes());
                }
                NameSeg::Num(n) => {
                    h.update(&[1]).update(&n.to_le_bytes());
                }
            }
        }
    }
}

impl fmt::Display for ExeName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.0.is_empty() {
            return f.write_str("[anonymous]");
        }
        for (i, seg) in self.0.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            match seg {
                NameSeg::Str(s) => f.write_str(s)?,
                NameSeg::Num(n) => write!(f, "{n}")?,
            }
        }
        Ok(())
    }
}

fn is_lower_hex_char(c: char) -> bool {
    c.is_ascii_digit() || ('a'..='f').contains(&c)
}

fn check_lower_hex(k: usize, s: &str) -> bool {
    let mut chars = s.chars();
    for _ in 0..k {
        let Some(c) = chars.next() else {
            return false;
        };
        if !is_lower_hex_char(c) {
            return false;
        }
    }
    true
}

fn check_disambiguation(mut s: &str) -> bool {
    loop {
        let mut chars = s.chars();
        let Some(b) = chars.next() else {
            return true;
        };
        let rest = chars.as_str();
        match b {
            '_' => s = rest,
            'x' => return check_lower_hex(2, rest),
            'u' => return check_lower_hex(4, rest),
            'U' => return check_lower_hex(8, rest),
            '0'..='9' => return true,
            _ => return false,
        }
    }
}

/// Port of `String.Internal.mangle` (`NameMangling.lean:28-46`).
pub fn mangle_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 4);
    for c in s.chars() {
        if c.is_ascii_alphabetic() || c.is_ascii_digit() {
            out.push(c);
        } else if c == '_' {
            out.push_str("__");
        } else {
            let n = c as u32;
            if n < 0x100 {
                let _ = write!(out, "_x{n:02x}");
            } else if n < 0x10000 {
                let _ = write!(out, "_u{n:04x}");
            } else {
                let _ = write!(out, "_U{n:08x}");
            }
        }
    }
    out
}

/// Port of `Name.mangleAux` (`NameMangling.lean:109-125`).
pub fn mangle_name_segs(segs: &[NameSeg], pre: &str) -> String {
    let mut out = String::from(pre);
    for (idx, seg) in segs.iter().enumerate() {
        match seg {
            NameSeg::Str(s) => {
                let m = mangle_str(s);
                if idx == 0 {
                    if check_disambiguation(&m) {
                        out.push_str("00");
                    }
                    out.push_str(&m);
                } else {
                    let prev_ends_underscore = matches!(
                        &segs[idx - 1],
                        NameSeg::Str(ps) if ps.ends_with('_')
                    );
                    if prev_ends_underscore || check_disambiguation(&m) {
                        out.push_str("_00");
                    } else {
                        out.push('_');
                    }
                    out.push_str(&m);
                }
            }
            NameSeg::Num(n) => {
                if idx == 0 {
                    let _ = write!(out, "{n}_");
                } else {
                    let _ = write!(out, "_{n}_");
                }
            }
        }
    }
    out
}

/// Port of `Name.mangle` directly on a Lean `Name` object.
pub fn mangle_lean_name(n: Ref<'_, Name>, pre: &str) -> String {
    mangle_name_segs(&ExeName::from_lean(n).0, pre)
}

/// Port of `mkPackageSymbolPrefix` (`NameMangling.lean:168-169`).
pub fn mk_package_symbol_prefix(pkg: Option<&str>) -> String {
    match pkg {
        None => "l_".to_owned(),
        Some(p) => format!("lp_{}_", mangle_str(p)),
    }
}

/// Port of `mkModuleInitializationFunctionName` (`NameMangling.lean:155-166`).
pub fn mk_module_init_fn(module_name: &ExeName, pkg: Option<&str>, phase: InitPhase) -> String {
    let phase_pre = match phase {
        InitPhase::All => "",
        InitPhase::Runtime => "runtime_",
        InitPhase::Comptime => "meta_",
    };
    let stem_pre = match pkg {
        None => String::new(),
        Some(p) => format!("{}_", mangle_str(p)),
    };
    format!("{phase_pre}initialize_{}", module_name.mangle(&stem_pre))
}

/// Port of `EmitC.toCName` (`EmitC.lean:243-250`) + `getSymbolStem` (`ModPkgExt.lean:64-69`).
pub fn to_c_name(decl_name: &ExeName, export_sym: Option<&str>, pkg: Option<&str>) -> String {
    if let Some(sym) = export_sym {
        return sym.to_owned();
    }
    if decl_name.is_main() {
        return "_lean_main".to_owned();
    }
    decl_name.mangle(&mk_package_symbol_prefix(pkg))
}

// ============================================================================
// 2. Complete Per-Module Compiler Metadata (`ExeMeta`) & Global `ExeWorld`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExeImport {
    pub module: ExeName,
    pub pkg: Option<String>,
    pub is_meta: bool,
    pub is_exported: bool,
    pub is_all: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExternEntryKind {
    Standard(String),
    Inline(String),
    Adhoc,
    Opaque,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct InitEntry {
    pub decl: ExeName,
    pub init_fn: Option<ExeName>,
    pub is_builtin: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CExternSig {
    pub kind: ExternEntryKind,
    #[serde(with = "ty_serde::vec")]
    pub params: Vec<Ty>,
    #[serde(with = "ty_serde")]
    pub ret: Ty,
}

/// Backing storage for [`FlatBaseWorld`]: either an owned buffer (just built in memory) or a
/// read-only immutable file mapping (`leap_sys::mmap::MapPrefix`) avoiding file copies on load.
#[derive(Clone)]
enum FlatBaseBytes {
    Owned(std::sync::Arc<Vec<u8>>),
    Mapped(leap_sys::mmap::MapPrefix<u8>),
}

impl std::ops::Deref for FlatBaseBytes {
    type Target = [u8];
    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Owned(v) => v,
            Self::Mapped(m) => m.as_slice(),
        }
    }
}

impl std::fmt::Debug for FlatBaseBytes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FlatBaseBytes").field("len", &self.len()).finish()
    }
}

/// Compact, zero-deserialization read-only index of the stock toolchain base set
/// (`Init`, `Std`, `Lean`, `Lake`). Stored as a flat binary blob (~13 MB instead of >500 MB of
/// serialized hash maps) and queried directly by 16-byte BLAKE3 binary search in O(log N).
#[derive(Clone, Debug)]
pub struct FlatBaseWorld {
    bytes: FlatBaseBytes,
    num_mods: usize,
    num_decls: usize,
    payload_off: usize,
    strings_off: usize,
}

const FLAT_BASE_MAGIC: &[u8; 8] = b"LEAPBW05";
const FLAT_BASE_HEADER: usize = 120;
const FLAT_MOD_ENTRY: usize = 24;
const FLAT_DECL_ENTRY: usize = 20;

pub const CORE_STD: u8 = 1 << 0;
pub const CORE_LEAN: u8 = 1 << 1;
pub const CORE_LAKE: u8 = 1 << 2;

fn base_mod_core_layer(name: &ExeName) -> u8 {
    if name.is_in_namespace("Lake") {
        3
    } else if name.is_in_namespace("Lean") {
        2
    } else if name.is_in_namespace("Std") {
        1
    } else {
        0
    }
}

fn encode_exe_name_bytes(name: &ExeName) -> Result<Vec<u8>, String> {
    let n = u16::try_from(name.0.len()).map_err(|_| "ExeName too many segments".to_owned())?;
    let mut out = Vec::with_capacity(2 + name.0.len() * 8);
    out.extend_from_slice(&n.to_le_bytes());
    for seg in &name.0 {
        match seg {
            NameSeg::Str(s) => {
                let len = u16::try_from(s.len()).map_err(|_| "ExeName segment too long".to_owned())?;
                out.push(0);
                out.extend_from_slice(&len.to_le_bytes());
                out.extend_from_slice(s.as_bytes());
            }
            NameSeg::Num(k) => {
                out.push(1);
                out.extend_from_slice(&k.to_le_bytes());
            }
        }
    }
    Ok(out)
}

fn decode_exe_name_bytes(bytes: &[u8]) -> Option<ExeName> {
    if bytes.len() < 2 {
        return None;
    }
    let n = u16::from_le_bytes([bytes[0], bytes[1]]) as usize;
    let mut pos = 2;
    let mut segs = Vec::with_capacity(n);
    for _ in 0..n {
        let tag = *bytes.get(pos)?;
        pos += 1;
        match tag {
            0 => {
                let len = u16::from_le_bytes([*bytes.get(pos)?, *bytes.get(pos + 1)?]) as usize;
                pos += 2;
                let s = std::str::from_utf8(bytes.get(pos..pos + len)?).ok()?;
                pos += len;
                segs.push(NameSeg::Str(s.to_owned()));
            }
            1 => {
                let k = u64::from_le_bytes(bytes.get(pos..pos + 8)?.try_into().ok()?);
                pos += 8;
                segs.push(NameSeg::Num(k));
            }
            _ => return None,
        }
    }
    (pos == bytes.len()).then_some(ExeName(segs))
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

fn exe_name_key(name: &ExeName) -> [u8; 16] {
    let mut h = blake3::Hasher::new();
    name.hash_into(&mut h);
    let mut key = [0u8; 16];
    key.copy_from_slice(&h.finalize().as_bytes()[..16]);
    key
}

fn read_u16_le(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn read_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

impl FlatBaseWorld {
    /// Build a `FlatBaseWorld` from topologically-ordered `(ModuleWorldDelta, uses_lean)` base-set
    /// entries. Validates key uniqueness (no 128-bit BLAKE3 collisions) during construction.
    pub fn build(
        build_id: &str,
        base_key: &[u8; 32],
        entries: &[(ModuleWorldDelta, bool)],
    ) -> Result<Self, String> {
        let mut world = ExeWorld::default();
        let mut uses_lean: FxHashMap<ExeName, bool> = FxHashMap::default();
        uses_lean.reserve(entries.len());
        for (delta, ul) in entries {
            world.apply_delta(delta, true);
            uses_lean.insert(delta.module_name.clone(), *ul);
        }
        Self::from_exe_world(build_id, base_key, world, &uses_lean)
    }

    /// Build a `FlatBaseWorld` by consuming a populated `ExeWorld` directly, releasing its hash
    /// maps as entries are drained so peak memory stays bounded by one copy of the base tables.
    pub fn from_exe_world(
        build_id: &str,
        base_key: &[u8; 32],
        mut world: ExeWorld,
        uses_lean: &FxHashMap<ExeName, bool>,
    ) -> Result<Self, String> {
        struct DeclRec {
            has_ir: bool,
            core_layer: u8,
            pkg: Option<String>,
            export: Option<String>,
            params: Vec<Ty>,
            orig_borrow: u64,
            ret: Ty,
            extern_kind: Option<ExternEntryKind>,
            fn_excl: FnExcl,
            closed_pap: Option<ExeName>,
        }

        // Release maps not encoded into `FlatBaseWorld` before allocating index/payload buffers.
        world.module_ids = FxHashMap::default();
        let mod_core_layers: Vec<u8> = world.module_names.iter().map(base_mod_core_layer).collect();
        world.module_names = Vec::new();
        let aux_decl_module_id = std::mem::take(&mut world.aux_decl_module_id);
        world.borrow_workers = FxHashMap::default();
        world.module_borrow_workers = FxHashMap::default();

        let mut strings: Vec<u8> = Vec::new();
        let mut string_intern: FxHashMap<Vec<u8>, (u32, u16)> = FxHashMap::default();
        let mut intern_bytes = |b: &[u8]| -> Result<(u32, u16), String> {
            if let Some(&pos) = string_intern.get(b) {
                return Ok(pos);
            }
            let off = u32::try_from(strings.len())
                .map_err(|_| "base world string pool exceeded u32::MAX".to_owned())?;
            let len = u16::try_from(b.len())
                .map_err(|_| format!("base world blob too long ({} bytes)", b.len()))?;
            strings.extend_from_slice(b);
            string_intern.insert(b.to_vec(), (off, len));
            Ok((off, len))
        };

        let mut mod_rows: Vec<([u8; 16], u32, u16, u8)> = Vec::with_capacity(world.module_pkgs.len());
        for (mname, pkg) in world.module_pkgs.drain() {
            let key = exe_name_key(&mname);
            let (pkg_off, pkg_len) = match pkg.as_deref() {
                Some(p) => intern_bytes(p.as_bytes())?,
                None => (u32::MAX, 0),
            };
            let is_module = world.module_is_module.remove(&mname).unwrap_or(false);
            let ul = uses_lean.get(&mname).copied().unwrap_or(false);
            let flags = u8::from(is_module) | (u8::from(ul) << 1);
            mod_rows.push((key, pkg_off, pkg_len, flags));
        }
        world.module_pkgs = FxHashMap::default();
        world.module_is_module = FxHashMap::default();
        mod_rows.sort_unstable_by_key(|r| r.0);
        for w in mod_rows.windows(2) {
            if w[0].0 == w[1].0 {
                return Err("base world module key collision".into());
            }
        }

        let aux_decl_layer = |fname: &ExeName| -> u8 {
            aux_decl_module_id
                .get(fname)
                .and_then(|&mid| mod_core_layers.get(mid as usize).copied())
                .unwrap_or(0)
        };
        let mut decl_items: Vec<([u8; 16], DeclRec)> = Vec::with_capacity(
            world.decls.len() + world.decl_export.len() + world.c_externs.len(),
        );
        for (fname, entry) in world.decls.drain() {
            let key = exe_name_key(&fname);
            let core_layer = mod_core_layers.get(entry.mod_id as usize).copied().unwrap_or(0);
            let orig_borrow = if entry.params.len() <= 64 {
                entry.orig_borrow
            } else {
                0
            };
            let pkg = world
                .module_pkgs_by_id
                .get(entry.mod_id as usize)
                .and_then(|p| p.clone());
            let export = world.decl_export.remove(&fname);
            let extern_kind = world.c_externs.remove(&fname).map(|c| c.kind);
            let closed_pap = world.closed_paps.remove(&fname);
            decl_items.push((
                key,
                DeclRec {
                    has_ir: true,
                    core_layer,
                    pkg,
                    export,
                    params: entry.params,
                    orig_borrow,
                    ret: entry.ret,
                    extern_kind,
                    fn_excl: entry.fn_excl,
                    closed_pap,
                },
            ));
        }
        for (fname, export) in world.decl_export.drain() {
            let key = exe_name_key(&fname);
            let core_layer = aux_decl_layer(&fname);
            let extern_kind = world.c_externs.remove(&fname).map(|c| c.kind);
            decl_items.push((
                key,
                DeclRec {
                    has_ir: false,
                    core_layer,
                    pkg: None,
                    export: Some(export),
                    params: Vec::new(),
                    orig_borrow: 0,
                    ret: Ty::Object,
                    extern_kind,
                    fn_excl: FnExcl::MayTest,
                    closed_pap: None,
                },
            ));
        }
        for (fname, cext) in world.c_externs.drain() {
            let key = exe_name_key(&fname);
            let core_layer = aux_decl_layer(&fname);
            decl_items.push((
                key,
                DeclRec {
                    has_ir: false,
                    core_layer,
                    pkg: None,
                    export: None,
                    params: Vec::new(),
                    orig_borrow: 0,
                    ret: Ty::Object,
                    extern_kind: Some(cext.kind),
                    fn_excl: FnExcl::MayTest,
                    closed_pap: None,
                },
            ));
        }
        drop(aux_decl_module_id);
        drop(mod_core_layers);
        drop(world);

        decl_items.sort_unstable_by_key(|r| r.0);
        for w in decl_items.windows(2) {
            if w[0].0 == w[1].0 {
                return Err("base world declaration key collision".into());
            }
        }

        let mut payload: Vec<u8> = Vec::with_capacity(decl_items.len() * 8);
        let mut decl_index: Vec<([u8; 16], u32)> = Vec::with_capacity(decl_items.len());
        for (key, rec) in decl_items {
            let po = u32::try_from(payload.len())
                .map_err(|_| "base world payload exceeded u32::MAX".to_owned())?;
            decl_index.push((key, po));
            let ext_tag: u8 = match &rec.extern_kind {
                None => 0,
                Some(ExternEntryKind::Standard(_)) => 1,
                Some(ExternEntryKind::Inline(_)) => 2,
                Some(ExternEntryKind::Adhoc) => 3,
                Some(ExternEntryKind::Opaque) => 4,
            };
            let has_fn_excl = rec.fn_excl != FnExcl::MayTest;
            let has_closed_pap = rec.closed_pap.is_some();
            let flags: u8 = u8::from(rec.pkg.is_some())
                | (u8::from(rec.export.is_some()) << 1)
                | (ext_tag << 2)
                | (u8::from(rec.has_ir) << 5)
                | (u8::from(has_fn_excl) << 6)
                | (u8::from(has_closed_pap) << 7);
            let nparams = u16::try_from(rec.params.len())
                .map_err(|_| "base world decl has > u16::MAX params".to_owned())?;
            payload.push(flags);
            payload.push(ty_serde::to_u8(rec.ret) | ((rec.core_layer & 0x3) << 6));
            payload.extend_from_slice(&nparams.to_le_bytes());
            for (i, ty) in rec.params.iter().enumerate() {
                let borrow_bit = if i < 64 && (rec.orig_borrow & (1u64 << i)) != 0 {
                    0x80u8
                } else {
                    0u8
                };
                payload.push(ty_serde::to_u8(*ty) | borrow_bit);
            }
            if let Some(pkg) = rec.pkg.as_deref() {
                let (off, len) = intern_bytes(pkg.as_bytes())?;
                payload.extend_from_slice(&off.to_le_bytes());
                payload.extend_from_slice(&len.to_le_bytes());
            }
            if let Some(exp) = rec.export.as_deref() {
                let (off, len) = intern_bytes(exp.as_bytes())?;
                payload.extend_from_slice(&off.to_le_bytes());
                payload.extend_from_slice(&len.to_le_bytes());
            }
            if let Some(ExternEntryKind::Standard(sym) | ExternEntryKind::Inline(sym)) =
                &rec.extern_kind
            {
                let (off, len) = intern_bytes(sym.as_bytes())?;
                payload.extend_from_slice(&off.to_le_bytes());
                payload.extend_from_slice(&len.to_le_bytes());
            }
            if has_fn_excl {
                match rec.fn_excl {
                    FnExcl::OnlyVia(p) if p.is_empty() => payload.push(0),
                    FnExcl::OnlyVia(p) => {
                        payload.push(1);
                        payload.extend_from_slice(&p.to_u64().to_le_bytes());
                    }
                    FnExcl::MayTest => unreachable!(),
                }
            }
            if let Some(target) = &rec.closed_pap {
                let encoded = encode_exe_name_bytes(target)?;
                let (off, len) = intern_bytes(&encoded)?;
                payload.extend_from_slice(&off.to_le_bytes());
                payload.extend_from_slice(&len.to_le_bytes());
            }
        }

        let num_mods = mod_rows.len();
        let num_decls = decl_index.len();
        let payload_off = FLAT_BASE_HEADER + num_mods * FLAT_MOD_ENTRY + num_decls * FLAT_DECL_ENTRY;
        let strings_off = payload_off + payload.len();
        let total = strings_off + strings.len();
        let mut buf = Vec::with_capacity(total);
        buf.extend_from_slice(FLAT_BASE_MAGIC);
        buf.extend_from_slice(blake3::hash(build_id.as_bytes()).as_bytes());
        buf.extend_from_slice(base_key);
        buf.extend_from_slice(&(num_mods as u32).to_le_bytes());
        buf.extend_from_slice(&(num_decls as u32).to_le_bytes());
        buf.extend_from_slice(&(payload_off as u32).to_le_bytes());
        buf.extend_from_slice(&(strings_off as u32).to_le_bytes());
        let hash_pos = buf.len();
        buf.extend_from_slice(&[0u8; 32]);
        for (key, pkg_off, pkg_len, flags) in mod_rows {
            buf.extend_from_slice(&key);
            buf.extend_from_slice(&pkg_off.to_le_bytes());
            buf.extend_from_slice(&pkg_len.to_le_bytes());
            buf.push(flags);
            buf.push(0);
        }
        for (key, po) in decl_index {
            buf.extend_from_slice(&key);
            buf.extend_from_slice(&po.to_le_bytes());
        }
        buf.extend_from_slice(&payload);
        buf.extend_from_slice(&strings);
        let body_hash = blake3::hash(&buf[FLAT_BASE_HEADER..]);
        buf[hash_pos..hash_pos + 32].copy_from_slice(body_hash.as_bytes());
        Self::from_bytes(buf, build_id, base_key)
    }

    /// Validate header and slice bounds of a serialized `FlatBaseWorld` without deserializing entries.
    pub fn from_bytes(bytes: Vec<u8>, build_id: &str, base_key: &[u8; 32]) -> Result<Self, String> {
        Self::from_backing(FlatBaseBytes::Owned(std::sync::Arc::new(bytes)), build_id, base_key)
    }

    /// Map and validate a serialized `FlatBaseWorld` directly from `path`.
    pub fn from_file(path: &std::path::Path, build_id: &str, base_key: &[u8; 32]) -> Result<Self, String> {
        let file = std::fs::File::open(path)
            .map_err(leap_sys::mmap::unless_limit)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let map = leap_sys::mmap::map_immutable(&file)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Self::from_backing(
            FlatBaseBytes::Mapped(leap_sys::mmap::MapPrefix::from_mmap(map, None)),
            build_id,
            base_key,
        )
    }

    fn from_backing(bytes: FlatBaseBytes, build_id: &str, base_key: &[u8; 32]) -> Result<Self, String> {
        if bytes.len() < FLAT_BASE_HEADER {
            return Err("truncated base world header".into());
        }
        if &bytes[0..8] != FLAT_BASE_MAGIC {
            return Err("invalid base world magic".into());
        }
        if &bytes[8..40] != blake3::hash(build_id.as_bytes()).as_bytes() {
            return Err("base world build_id mismatch".into());
        }
        if &bytes[40..72] != base_key {
            return Err("base world base_key mismatch".into());
        }
        let num_mods = read_u32_le(&bytes, 72) as usize;
        let num_decls = read_u32_le(&bytes, 76) as usize;
        let payload_off = read_u32_le(&bytes, 80) as usize;
        let strings_off = read_u32_le(&bytes, 84) as usize;
        let expected_payload = FLAT_BASE_HEADER
            .checked_add(num_mods.checked_mul(FLAT_MOD_ENTRY).ok_or("mod table overflow")?)
            .and_then(|v| v.checked_add(num_decls.checked_mul(FLAT_DECL_ENTRY).ok_or("decl table overflow").ok()?))
            .ok_or("base world header overflow")?;
        if expected_payload != payload_off || payload_off > strings_off || strings_off > bytes.len() {
            return Err("corrupt base world offsets".into());
        }
        if &bytes[88..120] != blake3::hash(&bytes[FLAT_BASE_HEADER..]).as_bytes() {
            return Err("base world body checksum mismatch".into());
        }
        Ok(Self {
            bytes,
            num_mods,
            num_decls,
            payload_off,
            strings_off,
        })
    }

    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    fn get_blob(&self, off: u32, len: u16) -> Option<&[u8]> {
        let start = self.strings_off.checked_add(off as usize)?;
        let end = start.checked_add(len as usize)?;
        self.bytes.get(start..end)
    }

    fn get_str(&self, off: u32, len: u16) -> Option<&str> {
        std::str::from_utf8(self.get_blob(off, len)?).ok()
    }

    fn find_mod(&self, name: &ExeName) -> Option<usize> {
        let key = exe_name_key(name);
        let mut lo = 0usize;
        let mut hi = self.num_mods;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let off = FLAT_BASE_HEADER + mid * FLAT_MOD_ENTRY;
            match self.bytes[off..off + 16].cmp(&key) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => return Some(off),
            }
        }
        None
    }

    fn find_decl_payload(&self, name: &ExeName) -> Option<usize> {
        let key = exe_name_key(name);
        let table_off = FLAT_BASE_HEADER + self.num_mods * FLAT_MOD_ENTRY;
        let mut lo = 0usize;
        let mut hi = self.num_decls;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let off = table_off + mid * FLAT_DECL_ENTRY;
            match self.bytes[off..off + 16].cmp(&key) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    let rel = read_u32_le(&self.bytes, off + 16) as usize;
                    let abs = self.payload_off.checked_add(rel)?;
                    return (abs + 4 <= self.strings_off).then_some(abs);
                }
            }
        }
        None
    }

    pub fn has_module(&self, name: &ExeName) -> bool {
        self.find_mod(name).is_some()
    }

    pub fn module_pkg(&self, name: &ExeName) -> Option<&str> {
        let off = self.find_mod(name)?;
        let pkg_off = read_u32_le(&self.bytes, off + 16);
        if pkg_off == u32::MAX {
            return None;
        }
        let pkg_len = read_u16_le(&self.bytes, off + 20);
        self.get_str(pkg_off, pkg_len)
    }

    pub fn module_is_module(&self, name: &ExeName) -> Option<bool> {
        let off = self.find_mod(name)?;
        Some((self.bytes[off + 22] & 1) != 0)
    }

    pub fn module_uses_lean(&self, name: &ExeName) -> bool {
        self.find_mod(name)
            .is_some_and(|off| (self.bytes[off + 22] & 2) != 0)
    }

    pub fn contains_ir_decl(&self, name: &ExeName) -> bool {
        self.find_decl_payload(name)
            .is_some_and(|off| (self.bytes[off] & 32) != 0)
    }

    #[allow(clippy::type_complexity)]
    fn decode_decl(
        &self,
        name: &ExeName,
    ) -> Option<(
        Vec<Ty>,
        Option<u64>,
        Ty,
        Option<&str>,
        Option<&str>,
        Option<ExternEntryKind>,
        FnExcl,
        Option<ExeName>,
    )> {
        let off = self.find_decl_payload(name)?;
        let flags = self.bytes[off];
        let ret = ty_serde::from_u8(self.bytes[off + 1] & 0x3f).ok()?;
        let nparams = read_u16_le(&self.bytes, off + 2) as usize;
        let mut pos = off + 4;
        if pos + nparams > self.strings_off {
            return None;
        }
        let mut params = Vec::with_capacity(nparams);
        let mut orig_borrow_mask = 0u64;
        for i in 0..nparams {
            let b = self.bytes[pos + i];
            if (b & 0x80) != 0 && i < 64 {
                orig_borrow_mask |= 1u64 << i;
            }
            params.push(ty_serde::from_u8(b & 0x7f).ok()?);
        }
        let orig_borrow = (nparams <= 64).then_some(orig_borrow_mask);
        pos += nparams;
        let pkg = if (flags & 1) != 0 {
            if pos + 6 > self.strings_off {
                return None;
            }
            let so = read_u32_le(&self.bytes, pos);
            let sl = read_u16_le(&self.bytes, pos + 4);
            pos += 6;
            self.get_str(so, sl)
        } else {
            None
        };
        let export = if (flags & 2) != 0 {
            if pos + 6 > self.strings_off {
                return None;
            }
            let so = read_u32_le(&self.bytes, pos);
            let sl = read_u16_le(&self.bytes, pos + 4);
            pos += 6;
            self.get_str(so, sl)
        } else {
            None
        };
        let ext_tag = (flags >> 2) & 0x7;
        let extern_kind = match ext_tag {
            0 => None,
            1 | 2 => {
                if pos + 6 > self.strings_off {
                    return None;
                }
                let so = read_u32_le(&self.bytes, pos);
                let sl = read_u16_le(&self.bytes, pos + 4);
                pos += 6;
                let s = self.get_str(so, sl)?.to_owned();
                Some(if ext_tag == 1 {
                    ExternEntryKind::Standard(s)
                } else {
                    ExternEntryKind::Inline(s)
                })
            }
            3 => Some(ExternEntryKind::Adhoc),
            4 => Some(ExternEntryKind::Opaque),
            _ => return None,
        };
        let fn_excl = if (flags & 0x40) != 0 {
            if pos >= self.strings_off {
                return None;
            }
            let tag = self.bytes[pos];
            pos += 1;
            match tag {
                0 => FnExcl::FREE,
                1 => {
                    if pos + 8 > self.strings_off {
                        return None;
                    }
                    let m = read_u64_le(&self.bytes, pos);
                    pos += 8;
                    FnExcl::OnlyVia(ParamAps::from_u64(m)?)
                }
                _ => return None,
            }
        } else {
            FnExcl::MayTest
        };
        let closed_pap = if (flags & 0x80) != 0 {
            if pos + 6 > self.strings_off {
                return None;
            }
            let so = read_u32_le(&self.bytes, pos);
            let sl = read_u16_le(&self.bytes, pos + 4);
            let blob = self.get_blob(so, sl)?;
            Some(decode_exe_name_bytes(blob)?)
        } else {
            None
        };
        Some((params, orig_borrow, ret, pkg, export, extern_kind, fn_excl, closed_pap))
    }

    pub fn arity(&self, name: &ExeName) -> Option<usize> {
        let off = self.find_decl_payload(name)?;
        if (self.bytes[off] & 32) == 0 {
            return None;
        }
        Some(read_u16_le(&self.bytes, off + 2) as usize)
    }

    pub fn decl_sig(&self, name: &ExeName) -> Option<(Vec<Ty>, Ty)> {
        let off = self.find_decl_payload(name)?;
        if (self.bytes[off] & 32) == 0 {
            return None;
        }
        let (params, _, ret, _, _, _, _, _) = self.decode_decl(name)?;
        Some((params, ret))
    }

    pub fn orig_borrow(&self, name: &ExeName) -> Option<u64> {
        let off = self.find_decl_payload(name)?;
        if (self.bytes[off] & 32) == 0 {
            return None;
        }
        let (_, ob, _, _, _, _, _, _) = self.decode_decl(name)?;
        ob
    }

    pub fn fn_excl(&self, name: &ExeName) -> FnExcl {
        self.decode_decl(name)
            .map_or(FnExcl::MayTest, |(_, _, _, _, _, _, e, _)| e)
    }

    pub fn closed_pap(&self, name: &ExeName) -> Option<ExeName> {
        self.decode_decl(name).and_then(|(_, _, _, _, _, _, _, p)| p)
    }

    pub fn nullary_ty(&self, name: &ExeName) -> Option<Ty> {
        let off = self.find_decl_payload(name)?;
        if (self.bytes[off] & 32) == 0 {
            return None;
        }
        if read_u16_le(&self.bytes, off + 2) == 0 {
            ty_serde::from_u8(self.bytes[off + 1] & 0x3f).ok()
        } else {
            None
        }
    }

    pub fn decl_core_layer(&self, name: &ExeName) -> Option<u8> {
        let off = self.find_decl_payload(name)?;
        Some((self.bytes[off + 1] >> 6) & 0x3)
    }

    pub fn has_c_extern(&self, name: &ExeName) -> bool {
        self.find_decl_payload(name)
            .is_some_and(|off| ((self.bytes[off] >> 2) & 0x7) != 0)
    }

    pub fn c_extern(&self, name: &ExeName) -> Option<CExternSig> {
        let (params, _, ret, _, _, extern_kind, _, _) = self.decode_decl(name)?;
        let kind = extern_kind?;
        Some(CExternSig { kind, params, ret })
    }

    pub fn decl_export_and_pkg(&self, name: &ExeName) -> Option<(Option<&str>, Option<&str>)> {
        let (_, _, _, pkg, export, _, _, _) = self.decode_decl(name)?;
        Some((export, pkg))
    }
}

/// Exhaustively verify that `FlatBaseWorld::build` + `FlatBaseWorld::from_bytes` (including BLAKE3
/// body-checksum validation and corruption rejection) produces the exact same lookup answers as
/// `ExeWorld::apply_delta` for every module and declaration in `entries`.
/// Returns `(num_mods, num_decls, byte_len, verify_duration)`.
pub fn verify_flat_base_parity(
    entries: &[(ModuleWorldDelta, bool)],
) -> Result<(usize, usize, usize, std::time::Duration), String> {
    let mut ref_world = ExeWorld::default();
    let mut expected_uses_lean: FxHashMap<ExeName, bool> = FxHashMap::default();
    for (delta, ul) in entries {
        ref_world.apply_delta(delta, true);
        expected_uses_lean.insert(delta.module_name.clone(), *ul);
    }

    let base_key = [0x5Au8; 32];
    let flat = FlatBaseWorld::build("verify-parity", &base_key, entries)?;
    let raw = flat.as_bytes().to_vec();
    let byte_len = raw.len();

    let t0 = std::time::Instant::now();
    let reloaded = FlatBaseWorld::from_bytes(raw.clone(), "verify-parity", &base_key)?;
    let verify_dur = t0.elapsed();

    if !raw.is_empty() {
        let mut damaged = raw;
        let last = damaged.len() - 1;
        damaged[last] ^= 0xff;
        if FlatBaseWorld::from_bytes(damaged, "verify-parity", &base_key).is_ok() {
            return Err("FlatBaseWorld accepted a damaged body checksum".into());
        }
    }

    let num_mods = reloaded.num_mods;
    let num_decls = reloaded.num_decls;
    let flat_world = ExeWorld::with_base(reloaded);

    for (mname, expected_pkg) in &ref_world.module_pkgs {
        if !flat_world.has_module(mname) {
            return Err(format!("missing module {mname} in FlatBaseWorld"));
        }
        if flat_world.module_pkg(mname) != expected_pkg.as_deref() {
            return Err(format!("module_pkg mismatch for {mname}"));
        }
        let exp_is_mod = ref_world.module_is_module.get(mname).copied().unwrap_or(false);
        if flat_world.module_is_module(mname) != exp_is_mod {
            return Err(format!("module_is_module mismatch for {mname}"));
        }
        let exp_ul = expected_uses_lean.get(mname).copied().unwrap_or(false);
        if flat_world.base_uses_lean(mname) != exp_ul {
            return Err(format!("base_uses_lean mismatch for {mname}"));
        }
    }

    let mut all_decls: FxHashSet<&ExeName> = FxHashSet::default();
    all_decls.extend(ref_world.decls.keys());
    all_decls.extend(ref_world.c_externs.keys());
    all_decls.extend(ref_world.decl_export.keys());

    for d in all_decls {
        if flat_world.arity(d) != ref_world.arity(d) {
            return Err(format!("arity mismatch for {d}: {:?} vs {:?}", flat_world.arity(d), ref_world.arity(d)));
        }
        if flat_world.decl_sig(d) != ref_world.decl_sig(d) {
            return Err(format!("decl_sig mismatch for {d}"));
        }
        if flat_world.nullary_ty(d) != ref_world.nullary_ty(d) {
            return Err(format!("nullary_ty mismatch for {d}"));
        }
        if flat_world.has_c_extern(d) != ref_world.has_c_extern(d) {
            return Err(format!("has_c_extern mismatch for {d}"));
        }
        if flat_world.c_extern(d) != ref_world.c_extern(d) {
            return Err(format!("c_extern mismatch for {d}: {:?} vs {:?}", flat_world.c_extern(d), ref_world.c_extern(d)));
        }
        if flat_world.c_name(d) != ref_world.c_name(d) {
            return Err(format!("c_name mismatch for {d}: {} vs {}", flat_world.c_name(d), ref_world.c_name(d)));
        }
        if flat_world.is_stock_core_decl(d) != ref_world.is_stock_core_decl(d) {
            return Err(format!("is_stock_core_decl mismatch for {d}"));
        }
        if flat_world.orig_borrow_in_closure(d, None) != ref_world.orig_borrow_in_closure(d, None) {
            return Err(format!("orig_borrow mismatch for {d}"));
        }
        if flat_world.fn_excl_in_closure(d, None) != ref_world.fn_excl_in_closure(d, None) {
            return Err(format!("fn_excl mismatch for {d}"));
        }
        if flat_world.closed_pap_in_closure(d, None) != ref_world.closed_pap_in_closure(d, None) {
            return Err(format!("closed_pap mismatch for {d}"));
        }
    }
    Ok((num_mods, num_decls, byte_len, verify_dur))
}

/// Compact bitset of module IDs assigned by `ExeWorld::intern_module`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModSet {
    words: Vec<u64>,
}

impl ModSet {
    #[inline]
    pub fn insert(&mut self, id: u32) {
        let wi = (id as usize) >> 6;
        if wi >= self.words.len() {
            self.words.resize(wi + 1, 0);
        }
        self.words[wi] |= 1u64 << (id & 63);
    }

    #[inline]
    pub fn contains(&self, id: u32) -> bool {
        let wi = (id as usize) >> 6;
        wi < self.words.len() && (self.words[wi] & (1u64 << (id & 63))) != 0
    }

    #[inline]
    pub fn union_with(&mut self, other: &Self) {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            *dst |= src;
        }
    }

    pub fn iter_ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.words.iter().enumerate().flat_map(|(wi, &w)| {
            let base = (wi as u32) << 6;
            let mut rem = w;
            std::iter::from_fn(move || {
                if rem == 0 {
                    None
                } else {
                    let tz = rem.trailing_zeros();
                    rem &= rem - 1;
                    Some(base + tz)
                }
            })
        })
    }
}

/// Extract `(ModuleWorldDelta, uses_lean)` entries for every module in `images` in topological
/// import order, computing `FnExcl`, `closed_pap`, and finalized borrow workers using each
/// module's exact transitive import closure.
pub fn extract_world_deltas_from_images(images: &Images) -> Vec<(ModuleWorldDelta, bool)> {
    let nmods = images.modules().len();
    let mut known: FxHashSet<ExeName> = FxHashSet::default();
    let mut empty_pkgs: FxHashMap<ExeName, Option<String>> = FxHashMap::default();
    let mut world = ExeWorld::default();
    let mut mod_names = Vec::with_capacity(nmods);
    for idx in 0..nmods {
        let mname = ExeName::from_lean(images.module_name(idx));
        world.intern_module(&mname);
        known.insert(mname.clone());
        empty_pkgs.insert(mname.clone(), None);
        mod_names.push(mname);
    }
    let mut entries = Vec::with_capacity(nmods);
    let mut uses_lean = vec![false; nmods];
    let mut closures: Vec<ModSet> = vec![ModSet::default(); nmods];

    for (idx, _m) in images.modules().iter().enumerate() {
        let mname = &mod_names[idx];
        let is_core = mname.is_in_namespace("Init")
            || mname.is_in_namespace("Std")
            || mname.is_in_namespace("Lean")
            || mname.is_in_namespace("Lake");
        let ir = images.ir(idx);
        let mut is_mod = read_is_module(ir.root());
        let olean_parts = images.olean(idx).ok();
        let olean_slice = olean_parts.as_ref().map_or(&[][..], |p| p.as_slice());
        for part in olean_slice {
            if !is_mod {
                is_mod = read_is_module(part.root());
            }
        }
        let mut tables = Vec::with_capacity(1 + olean_slice.len());
        tables.push(ir.root().field(module_data::ENTRIES));
        for part in olean_slice {
            tables.push(part.root().field(module_data::ENTRIES));
        }
        let ir_decls: Vec<Ref<'_, IrDecl>> = images
            .ir_decls(idx)
            .map(|arr| arr.iter().collect())
            .unwrap_or_default();
        let mut imps = read_imports(ir.root(), &known, &empty_pkgs);
        for part in olean_slice {
            imps.extend(read_imports(part.root(), &known, &empty_pkgs));
        }
        let ul = imps.iter().any(|imp| {
            !imp.is_meta
                && (imp.module.is_in_namespace("Lean")
                    || world
                        .module_id(&imp.module)
                        .is_some_and(|id| uses_lean[id as usize]))
        });
        uses_lean[idx] = ul;

        let mut closure = ModSet::default();
        for imp in &imps {
            if let Some(id) = world.module_id(&imp.module) {
                closure.insert(id);
                closure.union_with(&closures[id as usize]);
            }
        }
        let delta = extract_world_delta_with_borrow(
            mname.clone(),
            is_mod,
            &tables,
            &ir_decls,
            &world,
            Some(&closure),
            is_core,
        );
        world.apply_delta(&delta, is_core);
        closures[idx] = closure;
        entries.push((delta, ul));
    }
    entries
}

/// Compact per-declaration entry stored in `ExeWorld::decls`.
#[derive(Clone, Debug)]
pub struct ExeDeclEntry {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub orig_borrow: u64,
    pub fn_excl: FnExcl,
    pub mod_id: u32,
}

/// Global compiler decisions shared across all modules of an executable build.
#[derive(Clone, Debug, Default)]
pub struct ExeWorld {
    /// Optional zero-deserialization read-only index of the stock toolchain base set.
    pub base: Option<FlatBaseWorld>,
    /// All known IR declarations in non-base modules (signature, original borrow mask,
    /// exclusivity summary, and owning module ID).
    pub decls: FxHashMap<ExeName, ExeDeclEntry>,
    /// Dense integer ID per known module, used for O(1) bitset import-closure checks.
    pub module_ids: FxHashMap<ExeName, u32>,
    pub module_names: Vec<ExeName>,
    /// Package (`modPkgExt`) of each interned module, indexed by `mod_id`.
    pub module_pkgs_by_id: Vec<Option<String>>,
    /// Owning module ID of non-IR `export`/`extern` declarations (for runtime-layer filtering).
    pub aux_decl_module_id: FxHashMap<ExeName, u32>,
    /// `@[export]` C symbol of every exported declaration across all modules.
    pub decl_export: FxHashMap<ExeName, String>,
    /// Lean names of declarations backed by C extern entries (including empty/inline externs).
    pub c_externs: FxHashMap<ExeName, CExternSig>,
    /// Package of every known module (`modPkgExt`).
    pub module_pkgs: FxHashMap<ExeName, Option<String>>,
    /// Whether each known module uses the module system (`ModuleData.isModule`).
    pub module_is_module: FxHashMap<ExeName, bool>,
    /// Modules supplied by stock prebuilt core archives (`libInit.a`/`libStd.a`/`libLean.a`/`libLake.a`),
    /// called via stock C ABI (`ccc` + `zeroext`) instead of internal `@t_*` entries.
    pub stock_core_mod_ids: ModSet,
    /// Target declaration for nullary closed-term `Pap(target, [])` definitions.
    pub closed_paps: FxHashMap<ExeName, ExeName>,
    /// Finalized, ownership-verified borrowed-argument workers emitted by user modules.
    pub borrow_workers: FxHashMap<ExeName, BorrowWorkerSummary>,
    /// Per-module finalized borrow workers recorded by `apply_delta`, allowing emission to skip
    /// re-running module-wide `FnExcl` + candidate discovery.
    pub module_borrow_workers: FxHashMap<ExeName, Vec<(ExeName, BorrowWorkerSummary)>>,
}

/// Serializable IR declaration signature summary for `ModuleWorldDelta`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct IrDeclSummary {
    pub name: ExeName,
    #[serde(with = "ty_serde::vec")]
    pub params: Vec<Ty>,
    /// Original IR `Param.borrow` bitmask (bits `0..params.len()` when `params.len() <= 64`).
    pub orig_borrow: u64,
    #[serde(with = "ty_serde")]
    pub ret: Ty,
    pub first_ext_sym: Option<String>,
}

/// Serializable per-module contribution to `ExeWorld`, used to cache module summaries across
/// incremental executable builds without re-opening unchanged `.oleap` artifacts.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct ModuleWorldDelta {
    pub module_name: ExeName,
    pub pkg: Option<String>,
    pub is_module: bool,
    pub decl_export: Vec<(ExeName, String)>,
    pub extern_attrs: Vec<(ExeName, ExternEntryKind)>,
    pub ir_decls: Vec<IrDeclSummary>,
    pub fn_excl: Vec<(ExeName, FnExcl)>,
    pub closed_pap: Vec<(ExeName, ExeName)>,
    pub borrow_workers: Vec<(ExeName, BorrowWorkerSummary)>,
}

impl ExeWorld {
    /// Intern a module name into a dense `u32` ID for `ModSet` import-closure bitsets.
    pub fn intern_module(&mut self, name: &ExeName) -> u32 {
        if let Some(&id) = self.module_ids.get(name) {
            return id;
        }
        let id = self.module_names.len() as u32;
        self.module_names.push(name.clone());
        self.module_pkgs_by_id.push(None);
        self.module_ids.insert(name.clone(), id);
        id
    }

    /// Pre-size the declaration table before applying a batch of module deltas.
    pub fn reserve_decls(&mut self, additional: usize) {
        self.decls.reserve(additional);
    }

    #[inline]
    pub fn module_id(&self, name: &ExeName) -> Option<u32> {
        self.module_ids.get(name).copied()
    }

    pub fn mark_stock_core(&mut self, name: &ExeName) {
        let id = self.intern_module(name);
        self.stock_core_mod_ids.insert(id);
    }

    pub fn build_mod_set<'a>(&self, names: impl IntoIterator<Item = &'a ExeName>) -> ModSet {
        let mut set = ModSet::default();
        for n in names {
            if let Some(id) = self.module_ids.get(n) {
                set.insert(*id);
            }
        }
        set
    }

    /// Merge a module's world delta into `self`, marking it as a stock core module when `is_stock_core` is true.
    pub fn apply_delta(&mut self, delta: &ModuleWorldDelta, is_stock_core: bool) {
        self.apply_delta_owned(delta.clone(), is_stock_core);
    }

    /// Merge an owned module world delta into `self`, moving declaration names and parameter lists
    /// directly into the table without cloning.
    pub fn apply_delta_owned(&mut self, delta: ModuleWorldDelta, is_stock_core: bool) {
        let mod_id = self.intern_module(&delta.module_name);
        self.module_pkgs_by_id[mod_id as usize] = delta.pkg.clone();
        self.module_pkgs.insert(delta.module_name.clone(), delta.pkg);
        self.module_is_module
            .insert(delta.module_name.clone(), delta.is_module);
        if is_stock_core {
            self.stock_core_mod_ids.insert(mod_id);
        }
        for (d, s) in delta.decl_export {
            self.aux_decl_module_id.entry(d.clone()).or_insert(mod_id);
            self.decl_export.insert(d, s);
        }
        let mut local_externs: FxHashMap<ExeName, ExternEntryKind> = FxHashMap::default();
        if !delta.extern_attrs.is_empty() {
            local_externs.reserve(delta.extern_attrs.len());
            for (d, k) in delta.extern_attrs {
                local_externs.insert(d, k);
            }
        }
        self.decls.reserve(delta.ir_decls.len());
        for IrDeclSummary {
            name: fname,
            params: ptys,
            orig_borrow,
            ret,
            first_ext_sym,
        } in delta.ir_decls
        {
            let local_ext = if local_externs.is_empty() {
                None
            } else {
                local_externs.remove(&fname)
            };
            if first_ext_sym.is_some() || local_ext.is_some() {
                let kind = match (local_ext, first_ext_sym) {
                    (Some(ExternEntryKind::Adhoc), Some(c_sym)) => {
                        ExternEntryKind::Standard(c_sym)
                    }
                    (Some(k), _) => k,
                    (None, Some(c_sym)) => ExternEntryKind::Standard(c_sym),
                    (None, None) => ExternEntryKind::Opaque,
                };
                self.c_externs.insert(
                    fname.clone(),
                    CExternSig {
                        kind,
                        params: ptys.clone(),
                        ret,
                    },
                );
            }
            let entry = ExeDeclEntry {
                params: ptys,
                ret,
                orig_borrow,
                fn_excl: FnExcl::MayTest,
                mod_id,
            };
            match self.decls.entry(fname) {
                std::collections::hash_map::Entry::Vacant(v) => {
                    v.insert(entry);
                }
                std::collections::hash_map::Entry::Occupied(mut o) => {
                    if !self.closed_paps.is_empty() {
                        self.closed_paps.remove(o.key());
                    }
                    if !self.borrow_workers.is_empty() {
                        self.borrow_workers.remove(o.key());
                    }
                    o.insert(entry);
                }
            }
        }
        for (fname, kind) in local_externs {
            self.aux_decl_module_id
                .entry(fname.clone())
                .or_insert(mod_id);
            if !self.c_externs.contains_key(&fname) {
                let (ptys, ret) = self
                    .decls
                    .get(&fname)
                    .map(|e| (e.params.clone(), e.ret))
                    .unwrap_or_else(|| (Vec::new(), Ty::Object));
                self.c_externs.insert(
                    fname,
                    CExternSig {
                        kind,
                        params: ptys,
                        ret,
                    },
                );
            }
        }
        for (fname, excl) in delta.fn_excl {
            if let Some(entry) = self.decls.get_mut(&fname) {
                entry.fn_excl = excl;
            }
        }
        for (fname, target) in delta.closed_pap {
            self.closed_paps.insert(fname, target);
        }
        if !delta.borrow_workers.is_empty() {
            for (fname, ws) in &delta.borrow_workers {
                self.borrow_workers.insert(fname.clone(), *ws);
            }
        }
        self.module_borrow_workers
            .insert(delta.module_name, delta.borrow_workers);
    }

    /// Create an `ExeWorld` backed by a read-only `FlatBaseWorld` for toolchain modules.
    pub fn with_base(base: FlatBaseWorld) -> Self {
        Self {
            base: Some(base),
            ..Self::default()
        }
    }

    #[inline]
    fn mod_allowed(&self, mod_id: u32, allowed_mods: Option<&ModSet>) -> bool {
        allowed_mods.is_none_or(|a| a.contains(mod_id) || self.stock_core_mod_ids.contains(mod_id))
    }

    #[inline]
    fn decl_in_allowed(&self, name: &ExeName, allowed_mods: Option<&ModSet>) -> bool {
        let Some(allowed) = allowed_mods else {
            return true;
        };
        if let Some(entry) = self.decls.get(name) {
            return allowed.contains(entry.mod_id) || self.stock_core_mod_ids.contains(entry.mod_id);
        }
        self.base.as_ref().is_some_and(|b| b.contains_ir_decl(name))
    }

    /// Whether an external declaration `name` is available to runtime code compiled against
    /// `allowed_mods` and core static archives `core_mask` (`CORE_STD` / `CORE_LEAN` / `CORE_LAKE`).
    pub fn decl_available_at_runtime(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
        core_mask: u8,
    ) -> bool {
        let layer_allowed = |layer: u8| match layer {
            0 => true,
            1 => (core_mask & (CORE_STD | CORE_LEAN | CORE_LAKE)) != 0,
            2 => (core_mask & (CORE_LEAN | CORE_LAKE)) != 0,
            _ => (core_mask & CORE_LAKE) != 0,
        };
        if let Some(mid) = self
            .decls
            .get(name)
            .map(|e| e.mod_id)
            .or_else(|| self.aux_decl_module_id.get(name).copied())
        {
            if self.stock_core_mod_ids.contains(mid) {
                let layer = self
                    .module_names
                    .get(mid as usize)
                    .map_or(0, base_mod_core_layer);
                return layer_allowed(layer);
            }
            return allowed_mods.is_none_or(|a| a.contains(mid));
        }
        self.base
            .as_ref()
            .and_then(|b| b.decl_core_layer(name))
            .is_some_and(layer_allowed)
    }

    pub fn arity_in_closure(&self, name: &ExeName, allowed_mods: Option<&ModSet>) -> Option<usize> {
        if let Some(e) = self.decls.get(name) {
            return self.mod_allowed(e.mod_id, allowed_mods).then_some(e.params.len());
        }
        self.base.as_ref().and_then(|b| b.arity(name))
    }

    pub fn decl_sig_in_closure(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
    ) -> Option<(Vec<Ty>, Ty)> {
        if let Some(e) = self.decls.get(name) {
            return self
                .mod_allowed(e.mod_id, allowed_mods)
                .then(|| (e.params.clone(), e.ret));
        }
        self.base.as_ref().and_then(|b| b.decl_sig(name))
    }

    pub fn orig_borrow_in_closure(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
    ) -> Option<u64> {
        if let Some(e) = self.decls.get(name) {
            return (self.mod_allowed(e.mod_id, allowed_mods) && e.params.len() <= 64)
                .then_some(e.orig_borrow);
        }
        self.base.as_ref().and_then(|b| b.orig_borrow(name))
    }

    pub fn fn_excl_in_closure(&self, name: &ExeName, allowed_mods: Option<&ModSet>) -> FnExcl {
        if let Some(e) = self.decls.get(name) {
            return if self.mod_allowed(e.mod_id, allowed_mods) {
                e.fn_excl
            } else {
                FnExcl::MayTest
            };
        }
        self.base
            .as_ref()
            .map_or(FnExcl::MayTest, |b| b.fn_excl(name))
    }

    pub fn closed_pap_in_closure(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
    ) -> Option<ExeName> {
        if let Some(e) = self.decls.get(name) {
            return if self.mod_allowed(e.mod_id, allowed_mods) {
                self.closed_paps.get(name).cloned()
            } else {
                None
            };
        }
        self.base.as_ref().and_then(|b| b.closed_pap(name))
    }

    /// Combined single-check lookup of `(arity, fn_excl, closed_pap)` for one callee restricted to
    /// `allowed_mods`, avoiding repeated `ExeName` hashing in `analyze_module_borrow`.
    pub fn callee_borrow_info(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
    ) -> (Option<usize>, FnExcl, Option<ExeName>) {
        if let Some(e) = self.decls.get(name) {
            if !self.mod_allowed(e.mod_id, allowed_mods) {
                return (None, FnExcl::MayTest, None);
            }
            let arity = e.params.len();
            let cp = if arity == 0 {
                self.closed_paps.get(name).cloned()
            } else {
                None
            };
            return (Some(arity), e.fn_excl, cp);
        }
        if let Some(base) = &self.base {
            let arity = base.arity(name);
            let excl = base.fn_excl(name);
            let cp = if arity == Some(0) {
                base.closed_pap(name)
            } else {
                None
            };
            return (arity, excl, cp);
        }
        (None, FnExcl::MayTest, None)
    }

    pub fn borrow_worker_in_closure(
        &self,
        name: &ExeName,
        allowed_mods: Option<&ModSet>,
    ) -> Option<BorrowWorkerSummary> {
        let ws = self.borrow_workers.get(name).copied()?;
        if !self.decl_in_allowed(name, allowed_mods) {
            return None;
        }
        Some(ws)
    }

    pub fn arity(&self, name: &ExeName) -> Option<usize> {
        self.decls
            .get(name)
            .map(|e| e.params.len())
            .or_else(|| self.base.as_ref().and_then(|b| b.arity(name)))
    }

    pub fn decl_sig(&self, name: &ExeName) -> Option<(Vec<Ty>, Ty)> {
        self.decls
            .get(name)
            .map(|e| (e.params.clone(), e.ret))
            .or_else(|| self.base.as_ref().and_then(|b| b.decl_sig(name)))
    }

    pub fn nullary_ty(&self, name: &ExeName) -> Option<Ty> {
        if let Some(e) = self.decls.get(name) {
            return e.params.is_empty().then_some(e.ret);
        }
        self.base.as_ref().and_then(|b| b.nullary_ty(name))
    }

    pub fn has_c_extern(&self, name: &ExeName) -> bool {
        self.c_externs.contains_key(name)
            || self.base.as_ref().is_some_and(|b| b.has_c_extern(name))
    }

    pub fn c_extern(&self, name: &ExeName) -> Option<CExternSig> {
        self.c_externs
            .get(name)
            .cloned()
            .or_else(|| self.base.as_ref().and_then(|b| b.c_extern(name)))
    }

    pub fn has_module(&self, name: &ExeName) -> bool {
        self.module_pkgs.contains_key(name)
            || self.base.as_ref().is_some_and(|b| b.has_module(name))
    }

    pub fn module_pkg(&self, name: &ExeName) -> Option<&str> {
        if let Some(p) = self.module_pkgs.get(name) {
            return p.as_deref();
        }
        self.base.as_ref().and_then(|b| b.module_pkg(name))
    }

    pub fn module_is_module(&self, name: &ExeName) -> bool {
        if let Some(&b) = self.module_is_module.get(name) {
            return b;
        }
        self.base
            .as_ref()
            .and_then(|b| b.module_is_module(name))
            .unwrap_or(false)
    }

    pub fn base_uses_lean(&self, name: &ExeName) -> bool {
        self.base
            .as_ref()
            .is_some_and(|b| b.module_uses_lean(name))
    }

    /// Compute the canonical C-ABI symbol name (`EmitC.toCName`) for `decl_name`.
    pub fn c_name(&self, decl_name: &ExeName) -> String {
        let base_ep = self
            .base
            .as_ref()
            .and_then(|b| b.decl_export_and_pkg(decl_name));
        let export = self
            .decl_export
            .get(decl_name)
            .map(String::as_str)
            .or_else(|| base_ep.and_then(|(e, _)| e));
        let pkg = if let Some(e) = self.decls.get(decl_name) {
            self.module_pkgs_by_id
                .get(e.mod_id as usize)
                .and_then(|p| p.as_deref())
        } else {
            base_ep.and_then(|(_, p)| p)
        };
        to_c_name(decl_name, export, pkg)
    }

    /// Whether `decl_name` is defined in a module linked from stock's prebuilt core archives.
    pub fn is_stock_core_decl(&self, decl_name: &ExeName) -> bool {
        if let Some(e) = self.decls.get(decl_name) {
            return self.stock_core_mod_ids.contains(e.mod_id);
        }
        self.base
            .as_ref()
            .is_some_and(|b| b.contains_ir_decl(decl_name))
    }

    /// Hash world-level ABI decisions referenced by a module into its object cache key.
    pub fn hash_global_abi(&self, h: &mut blake3::Hasher) {
        let mut stock_mods: Vec<&ExeName> = self
            .stock_core_mod_ids
            .iter_ids()
            .filter_map(|id| self.module_names.get(id as usize))
            .collect();
        stock_mods.sort();
        h.update(&(stock_mods.len() as u64).to_le_bytes());
        for m in stock_mods {
            m.hash_into(h);
        }
        let mut exports: Vec<(&ExeName, &str)> = self
            .decl_export
            .iter()
            .map(|(k, v)| (k, v.as_str()))
            .collect();
        exports.sort();
        h.update(&(exports.len() as u64).to_le_bytes());
        for (k, v) in exports {
            k.hash_into(h);
            h.update(&(v.len() as u64).to_le_bytes()).update(v.as_bytes());
        }
    }
}

/// Complete per-module metadata record required to emit standalone LLVM IR matching stock `EmitC`.
pub struct ExeModuleInfo<'a> {
    pub module_name: ExeName,
    pub pkg: Option<String>,
    pub is_module: bool,
    pub uses_lean_pkg: bool,
    /// Direct imports in header order, with phase flags and package IDs.
    pub imports: Vec<ExeImport>,
    /// All IR declarations of this module in declaration order.
    pub decls: Vec<Ref<'a, IrDecl>>,
    /// Declarations tagged with `Lean.metaExt` (`isMarkedMeta`).
    pub meta_decls: FxHashSet<ExeName>,
    /// `builtinInitAttr` and `regularInitAttr` entries in this module.
    pub inits: Vec<InitEntry>,
    /// `@[export]` entries `(lean_decl_name, c_export_symbol)` in this module.
    pub exports: Vec<(ExeName, String)>,
    /// Local declarations that are compiler-extracted closed terms (lazy once cells).
    pub closed_terms: FxHashSet<ExeName>,
    /// If this module defines `main`: `(arity, returns_uint32)` where `arity` is 1 or 2.
    pub main_info: Option<(u32, bool)>,
    /// Fingerprint of the source `.ir` + `.olean` parts backing this module.
    pub fingerprint: [u8; 32],
}

impl ExeModuleInfo<'_> {
    /// Hash every metadata decision of this module into the object cache key.
    pub fn hash_meta(&self, h: &mut blake3::Hasher) {
        self.module_name.hash_into(h);
        if let Some(pkg) = &self.pkg {
            h.update(&[1]).update(pkg.as_bytes()).update(b"\0");
        } else {
            h.update(&[0]);
        }
        h.update(&[self.is_module as u8, self.uses_lean_pkg as u8]);
        h.update(&self.fingerprint);
        h.update(&(self.imports.len() as u64).to_le_bytes());
        for imp in &self.imports {
            imp.module.hash_into(h);
            if let Some(p) = &imp.pkg {
                h.update(&[1]).update(p.as_bytes()).update(b"\0");
            } else {
                h.update(&[0]);
            }
            h.update(&[imp.is_meta as u8, imp.is_exported as u8, imp.is_all as u8]);
        }
        let mut metas: Vec<&ExeName> = self.meta_decls.iter().collect();
        metas.sort();
        h.update(&(metas.len() as u64).to_le_bytes());
        for m in metas {
            m.hash_into(h);
        }
        h.update(&(self.inits.len() as u64).to_le_bytes());
        for init in &self.inits {
            init.decl.hash_into(h);
            if let Some(f) = &init.init_fn {
                h.update(&[1]);
                f.hash_into(h);
            } else {
                h.update(&[0]);
            }
            h.update(&[init.is_builtin as u8]);
        }
        h.update(&(self.exports.len() as u64).to_le_bytes());
        for (d, s) in &self.exports {
            d.hash_into(h);
            h.update(s.as_bytes()).update(b"\0");
        }
        let mut closed: Vec<&ExeName> = self.closed_terms.iter().collect();
        closed.sort();
        h.update(&(closed.len() as u64).to_le_bytes());
        for c in closed {
            c.hash_into(h);
        }
        match self.main_info {
            None => h.update(&[0]),
            Some((arity, ret_u32)) => h.update(&[1, arity as u8, ret_u32 as u8]),
        };
    }
}

// ============================================================================
// 3. Environment Extension Extraction from `ModuleData` or raw `.oleap` entries
// ============================================================================

/// Find an extension's entry array inside a raw `Array (Name × Array EnvExtensionEntry)` table
/// (both `ModuleData.entries` and `.oleap` `Section::Ir` / `Section::Entries` parts).
pub fn lookup_entries_in_array<'a>(entries: Ref<'a>, ext_name: &str) -> Option<Ref<'a>> {
    for i in 0..entries.array_size() {
        let pair = entries.array_get(i);
        if let Ok(n) = pair.field(0).downcast::<Name>()
            && name_string(n) == ext_name
        {
            return Some(pair.field(1));
        }
    }
    None
}

/// Extract `Lean.IR.declMapExt` declarations from a raw `Array (Name × Array EnvExtensionEntry)` table.
pub fn extract_ir_decls_from_entries<'a>(entries: Ref<'a>) -> Vec<Ref<'a, IrDecl>> {
    let Some(arr) = lookup_entries_in_array(entries, "Lean.IR.declMapExt") else {
        return Vec::new();
    };
    let mut out = Vec::with_capacity(arr.array_size());
    for i in 0..arr.array_size() {
        if let Ok(d) = arr.array_get(i).downcast::<IrDecl>() {
            out.push(d);
        }
    }
    out
}

/// Read `Lean.modPkgExt` (`Array (Option String)`) from a raw entries array.
pub fn read_mod_pkg_from_entries(entries: Ref<'_>) -> Option<String> {
    let es = lookup_entries_in_array(entries, "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt")
        .or_else(|| lookup_entries_in_array(entries, "Lean.modPkgExt"))?;
    if es.array_size() == 0 {
        return None;
    }
    let opt = es.array_get(0);
    if opt.is_scalar() || opt.tag() == 0 {
        return None;
    }
    let s = opt.field(0);
    let Ok(st) = s.downcast::<Str>() else {
        return None;
    };
    let text = st.as_str();
    (!text.is_empty()).then(|| text.to_owned())
}

/// Read `Lean.modPkgExt` (`Array (Option String)`) from a `ModuleData` root.
/// In Lean 4.37 (`Lean/Compiler/ModPkgExt.lean`), `modPkgExt` is a private extension in a `module`
/// file (`_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt`); older builds use `Lean.modPkgExt`.
pub fn read_mod_pkg(root: Ref<'_>) -> Option<String> {
    read_mod_pkg_from_entries(root.field(module_data::ENTRIES))
}

/// Read `(line, column)` declaration start positions from `Lean.declRangeExt` in a raw entries array.
pub fn read_decl_positions_from_entries(
    entries: Ref<'_>,
    out: &mut FxHashMap<ExeName, (usize, usize)>,
) {
    let Some(es) = lookup_entries_in_array(entries, "Lean.declRangeExt") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl_n) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let ranges = entry.field(1);
        if ranges.is_scalar() {
            continue;
        }
        let range = ranges.field(0);
        if range.is_scalar() {
            continue;
        }
        let pos = range.field(0);
        if pos.is_scalar() {
            continue;
        }
        let line_obj = pos.field(0);
        let col_obj = pos.field(1);
        if line_obj.is_scalar() && col_obj.is_scalar() {
            out.entry(ExeName::from_lean(decl_n))
                .or_insert((line_obj.unbox(), col_obj.unbox()));
        }
    }
}

/// Read `(line, column)` declaration start positions from `Lean.declRangeExt` (`MapDeclarationExtension DeclarationRanges`).
fn read_decl_positions(root: Ref<'_>, out: &mut FxHashMap<ExeName, (usize, usize)>) {
    read_decl_positions_from_entries(root.field(module_data::ENTRIES), out);
}

/// Read `ModuleData.isModule` (scalar byte 0 after the 7 object fields of `ModuleData`).
pub fn read_is_module(root: Ref<'_>) -> bool {
    root.scalars().first().copied().unwrap_or(0) != 0
}

/// Read `ModuleData.imports` preserving header order and `importAll`/`isExported`/`isMeta` flags.
pub fn read_imports(
    root: Ref<'_>,
    known: &FxHashSet<ExeName>,
    module_pkgs: &FxHashMap<ExeName, Option<String>>,
) -> Vec<ExeImport> {
    let imps = root.field(module_data::IMPORTS);
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    for i in 0..imps.array_size() {
        let imp = imps.array_get(i);
        let Ok(n) = imp.field(0).downcast::<Name>() else {
            continue;
        };
        let module = ExeName::from_lean(n);
        if !known.contains(&module) {
            continue;
        }
        let sc = imp.scalars();
        let import_all = sc.first().copied().unwrap_or(0) != 0;
        let is_exported = sc.get(1).copied().unwrap_or(1) != 0;
        let is_meta = sc.get(2).copied().unwrap_or(0) != 0;
        if seen.insert((module.clone(), is_meta)) {
            let pkg = module_pkgs.get(&module).and_then(|p| p.clone());
            out.push(ExeImport {
                module,
                pkg,
                is_meta,
                is_exported,
                is_all: import_all,
            });
        }
    }
    out
}

pub fn read_init_attr_from_entries(
    entries: Ref<'_>,
    ext: &str,
    is_builtin: bool,
    out: &mut Vec<InitEntry>,
) {
    let Some(es) = lookup_entries_in_array(entries, ext) else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let init_val = entry.field(1);
        let init_opt = if init_val.is_scalar() {
            None
        } else {
            init_val
                .downcast::<Name>()
                .ok()
                .map(ExeName::from_lean)
                .filter(|n| !n.is_empty())
        };
        out.push(InitEntry {
            decl: ExeName::from_lean(decl),
            init_fn: init_opt,
            is_builtin,
        });
    }
}

pub fn read_init_attr(root: Ref<'_>, ext: &str, is_builtin: bool, out: &mut Vec<InitEntry>) {
    read_init_attr_from_entries(root.field(module_data::ENTRIES), ext, is_builtin, out);
}

pub fn read_export_attr_from_entries(entries: Ref<'_>) -> Vec<(ExeName, String)> {
    let Some(es) = lookup_entries_in_array(entries, "Lean.exportAttr") else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        if let (Ok(decl), Ok(sym)) = (
            entry.field(0).downcast::<Name>(),
            entry.field(1).downcast::<Name>(),
        ) {
            out.push((ExeName::from_lean(decl), name_string(sym)));
        }
    }
    out
}

pub fn read_export_attr(root: Ref<'_>) -> Vec<(ExeName, String)> {
    read_export_attr_from_entries(root.field(module_data::ENTRIES))
}

pub fn read_meta_ext_from_entries(entries: Ref<'_>, out: &mut FxHashSet<ExeName>) {
    // Match `EmitC.lean:1051` (`isMarkedMeta`): ONLY `metaExt` (never `declMetaExt`, which is a
    // superset containing runtime declarations transitively used by `meta` code).
    for ext_name in [
        "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
        "Lean.metaExt",
    ] {
        let Some(es) = lookup_entries_in_array(entries, ext_name) else {
            continue;
        };
        for i in 0..es.array_size() {
            let entry = es.array_get(i);
            if let Ok(n) = entry.downcast::<Name>() {
                out.insert(ExeName::from_lean(n));
            }
        }
    }
}

pub fn read_meta_ext(root: Ref<'_>, out: &mut FxHashSet<ExeName>) {
    read_meta_ext_from_entries(root.field(module_data::ENTRIES), out);
}

/// Decode `Lean.ExternAttrData` from `Lean.externAttr` entries (`(declName, { entries : List ExternEntry })`),
/// taking the **first** entry whose backend is `all` or `c` (`ExternAttr.lean:getExternEntryForAux`).
pub fn read_extern_attr_from_entries(
    entries: Ref<'_>,
    out: &mut FxHashMap<ExeName, ExternEntryKind>,
) {
    let Some(es) = lookup_entries_in_array(entries, "Lean.externAttr") else {
        return;
    };
    for i in 0..es.array_size() {
        let entry = es.array_get(i);
        let Ok(decl_n) = entry.field(0).downcast::<Name>() else {
            continue;
        };
        let mut list = entry.field(1);
        let mut chosen: Option<ExternEntryKind> = None;
        while !list.is_scalar() && list.tag() == 1 {
            let item = list.field(0);
            list = list.field(1);
            if item.is_scalar() {
                // Tag 3 = `ExternEntry.opaque` (0 fields, backend `all`)
                if item.unbox() == 3 {
                    chosen = Some(ExternEntryKind::Opaque);
                    break;
                }
                continue;
            }
            match item.tag() {
                0 => {
                    // adhoc (backend : Name)
                    if let Ok(b) = item.field(0).downcast::<Name>() {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Adhoc);
                            break;
                        }
                    }
                }
                1 => {
                    // inline (backend : Name) (pattern : String)
                    if let (Ok(b), Ok(pat)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Inline(pat.as_str().to_owned()));
                            break;
                        }
                    }
                }
                2 => {
                    // standard (backend : Name) (fn : String)
                    if let (Ok(b), Ok(fn_s)) = (
                        item.field(0).downcast::<Name>(),
                        item.field(1).downcast::<Str>(),
                    ) {
                        let bs = name_string(b);
                        if bs == "all" || bs == "c" {
                            chosen = Some(ExternEntryKind::Standard(fn_s.as_str().to_owned()));
                            break;
                        }
                    }
                }
                _ => {}
            }
        }
        // No entry matching `all` or `c` behaves like `ExternEntry.opaque` (`EmitC.lean`:
        // `| some .opaque | none` emits an ordinary Lean call).
        let kind = chosen.unwrap_or(ExternEntryKind::Opaque);
        out.insert(ExeName::from_lean(decl_n), kind);
    }
}

pub fn read_extern_attr(root: Ref<'_>, out: &mut FxHashMap<ExeName, ExternEntryKind>) {
    read_extern_attr_from_entries(root.field(module_data::ENTRIES), out);
}

/// The order in which a module's native code initializes its declarations (`Leap.initOrderExt`), which a module of leap's has when it
/// has both `[builtin_init]` and `[init]` ones.
pub fn read_init_order_from_entries(entries: Ref<'_>, out: &mut Vec<ExeName>) {
    let Some(es) = lookup_entries_in_array(entries, "Leap.initOrderExt") else { return };
    if out.is_empty() {
        out.extend((0..es.array_size()).filter_map(|i| es.array_get(i).downcast::<Name>().ok()).map(ExeName::from_lean));
    }
}

/// Merge `preserveOrder := true` `builtinInitAttr` and `regularInitAttr` lists by the module's own `order`, or else into source order
/// using `Lean.declRangeExt` start positions (builtin first when positions are equal or absent).
pub fn merge_init_entries(
    builtin_inits: Vec<InitEntry>,
    regular_inits: Vec<InitEntry>,
    order: &[ExeName],
    decl_positions: &FxHashMap<ExeName, (usize, usize)>,
) -> Vec<InitEntry> {
    let mut inits = Vec::with_capacity(builtin_inits.len() + regular_inits.len());
    if !order.is_empty() {
        let at: FxHashMap<&ExeName, usize> = order.iter().enumerate().map(|(i, decl)| (decl, i)).collect();
        inits.extend(builtin_inits.into_iter().chain(regular_inits));
        inits.sort_by_key(|init| at.get(&init.decl).copied());
        return inits;
    }
    let (mut bi, mut ri) = (0usize, 0usize);
    while bi < builtin_inits.len() && ri < regular_inits.len() {
        let bpos = decl_positions.get(&builtin_inits[bi].decl);
        let rpos = decl_positions.get(&regular_inits[ri].decl);
        let take_regular = matches!((bpos, rpos), (Some(bp), Some(rp)) if rp < bp);
        if take_regular {
            inits.push(regular_inits[ri].clone());
            ri += 1;
        } else {
            inits.push(builtin_inits[bi].clone());
            bi += 1;
        }
    }
    inits.extend(builtin_inits.into_iter().skip(bi));
    inits.extend(regular_inits.into_iter().skip(ri));
    inits
}

/// Whether `entries` contains a non-empty `Lean.Compiler.LCNF.postponedCompileDeclsExt` array.
pub fn has_postponed_compile_entries(entries: Ref<'_>) -> bool {
    lookup_entries_in_array(entries, "Lean.Compiler.LCNF.postponedCompileDeclsExt")
        .is_some_and(|es| es.array_size() > 0)
}

#[derive(Default)]
struct DeltaCallees {
    by_name: FxHashMap<ExeName, u32>,
    names: Vec<ExeName>,
}

impl Resolve for DeltaCallees {
    fn fun(&mut self, n: Ref<'_, Name>) -> u32 {
        let name = ExeName::from_lean(n);
        if let Some(&id) = self.by_name.get(&name) {
            id
        } else {
            let id = self.names.len() as u32;
            self.names.push(name.clone());
            self.by_name.insert(name, id);
            id
        }
    }
}

/// Extract a serializable `ModuleWorldDelta` from a module's raw entries tables (`.oleap`
/// `Section::Ir` and `Section::Entries` parts) and decoded IR declarations, without borrow
/// analysis (used only when no import world is available).
pub fn extract_world_delta(
    module_name: ExeName,
    is_module: bool,
    entry_tables: &[Ref<'_>],
    ir_decls: &[Ref<'_, IrDecl>],
) -> ModuleWorldDelta {
    let empty_world = ExeWorld::default();
    extract_world_delta_with_borrow(
        module_name,
        is_module,
        entry_tables,
        ir_decls,
        &empty_world,
        None,
        true,
    )
}

/// Extract a finalized `ModuleWorldDelta` from pre-extracted module metadata (`is_module`, `pkg`,
/// `exports`, `externs`) and decoded IR declarations, resolving `FnExcl`, `closed_pap`, and
/// `ownership::check`-verified `borrow_workers` strictly against `world` restricted to
/// `allowed_mods`. Matches `exe.rs`'s `last_idx` deduplication for duplicate IR declarations.
#[allow(clippy::too_many_arguments)]
pub fn extract_world_delta_from_meta(
    module_name: ExeName,
    is_module: bool,
    pkg: Option<String>,
    exports: &[(ExeName, String)],
    externs: &[(ExeName, ExternEntryKind)],
    ir_decls: &[Ref<'_, IrDecl>],
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    is_stock_core: bool,
) -> ModuleWorldDelta {
    let mut export_map: FxHashMap<ExeName, String> = FxHashMap::default();
    for (d, s) in exports {
        export_map.insert(d.clone(), s.clone());
    }
    let mut extern_map: FxHashMap<ExeName, ExternEntryKind> = FxHashMap::default();
    for (d, k) in externs {
        extern_map.insert(d.clone(), k.clone());
    }

    // Match `exe.rs` `last_idx` deduplication so world summaries match emitted definitions.
    let mut last_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
    let mut decoded_heads = Vec::with_capacity(ir_decls.len());
    for (i, &d) in ir_decls.iter().enumerate() {
        let head = decode_head(d);
        let fname = ExeName::from_lean(head.name());
        last_idx.insert(fname.clone(), i);
        decoded_heads.push((fname, head));
    }

    let mut callees = DeltaCallees::default();
    let mut decls = Vec::with_capacity(decoded_heads.len());
    let mut borrow_rows: Vec<(ExeName, lean_rt::ir::DeclHead, Option<lean_rt::ir::Code>)> =
        Vec::with_capacity(decoded_heads.len());
    for (i, (fname, head)) in decoded_heads.into_iter().enumerate() {
        if last_idx.get(&fname) != Some(&i) {
            continue;
        }
        let ptys: Vec<Ty> = head.params.iter().map(|p| p.ty).collect();
        let mut orig_borrow = 0u64;
        if head.params.len() <= 64 {
            for (pi, p) in head.params.iter().enumerate() {
                if p.borrow {
                    orig_borrow |= 1u64 << pi;
                }
            }
        }
        let first_ext_sym = head.ext.as_ref().and_then(|v| v.first().cloned());
        decls.push(IrDeclSummary {
            name: fname.clone(),
            params: ptys,
            orig_borrow,
            ret: head.ret,
            first_ext_sym,
        });
        let code = if head.ext.is_none() && head.body().is_some() {
            Some(decode_code(&head, &mut callees))
        } else {
            None
        };
        borrow_rows.push((fname, head, code));
    }

    let borrow_inputs: Vec<BorrowDeclInput<'_>> = borrow_rows
        .iter()
        .map(|(name, head, code)| BorrowDeclInput {
            name,
            head,
            code: code.as_ref(),
            ext_kind: extern_map.get(name),
        })
        .collect();
    let analysis = analyze_module_borrow(
        &borrow_inputs,
        &callees.names,
        world,
        allowed_mods,
        is_stock_core,
    );

    decls.sort_by(|a, b| a.name.cmp(&b.name));
    let mut decl_export: Vec<(ExeName, String)> = export_map.into_iter().collect();
    decl_export.sort_by(|a, b| a.0.cmp(&b.0));
    let mut extern_attrs: Vec<(ExeName, ExternEntryKind)> = extern_map.into_iter().collect();
    extern_attrs.sort_by(|a, b| a.0.cmp(&b.0));
    ModuleWorldDelta {
        module_name,
        pkg,
        is_module,
        decl_export,
        extern_attrs,
        ir_decls: decls,
        fn_excl: analysis.fn_excl,
        closed_pap: analysis.closed_pap,
        borrow_workers: analysis.workers,
    }
}

/// Extract a finalized `ModuleWorldDelta` including `orig_borrow`, whole-function `FnExcl`,
/// nullary `closed_pap`, and `ownership::check`-verified `borrow_workers` resolved strictly
/// against `world` restricted to `allowed_mods` (this module's transitive import closure).
/// Matches `exe.rs`'s `last_idx` deduplication for duplicate IR declarations.
pub fn extract_world_delta_with_borrow(
    module_name: ExeName,
    is_module: bool,
    entry_tables: &[Ref<'_>],
    ir_decls: &[Ref<'_, IrDecl>],
    world: &ExeWorld,
    allowed_mods: Option<&ModSet>,
    is_stock_core: bool,
) -> ModuleWorldDelta {
    let mut pkg = None;
    let mut exports: Vec<(ExeName, String)> = Vec::new();
    let mut extern_map: FxHashMap<ExeName, ExternEntryKind> = FxHashMap::default();
    for &tbl in entry_tables {
        if pkg.is_none() {
            pkg = read_mod_pkg_from_entries(tbl);
        }
        exports.extend(read_export_attr_from_entries(tbl));
        read_extern_attr_from_entries(tbl, &mut extern_map);
    }
    let externs: Vec<(ExeName, ExternEntryKind)> = extern_map.into_iter().collect();
    extract_world_delta_from_meta(
        module_name,
        is_module,
        pkg,
        &exports,
        &externs,
        ir_decls,
        world,
        allowed_mods,
        is_stock_core,
    )
}

/// Detect whether `main` in the root module returns `IO UInt32`.
pub fn main_returns_uint32(images: &Images, mod_idx: usize) -> bool {
    let Ok(parts) = images.olean(mod_idx) else {
        return false;
    };
    for part in parts {
        let root = part.root();
        let names = root.field(module_data::CONST_NAMES);
        let consts = root.field(module_data::CONSTANTS);
        let n = names.array_size().min(consts.array_size());
        for i in 0..n {
            if let Ok(nm) = names.array_get(i).downcast::<Name>()
                && ExeName::from_lean(nm).is_main()
            {
                let ci = consts.array_get(i);
                let Some(ci_fields) = ci.ctor_fields() else {
                    return false;
                };
                let Some(val) = ci_fields.first() else {
                    return false;
                };
                let Some(val_fields) = val.ctor_fields() else {
                    return false;
                };
                let Some(cval) = val_fields.first() else {
                    return false;
                };
                let Some(cval_fields) = cval.ctor_fields() else {
                    return false;
                };
                if cval_fields.len() < 3 {
                    return false;
                }
                let mut ty = cval_fields[2];
                while !ty.is_scalar() && ty.tag() == 7 {
                    ty = ty.field(2);
                }
                if !ty.is_scalar() && ty.tag() == 5 {
                    let arg = ty.field(1);
                    if !arg.is_scalar()
                        && arg.tag() == 4
                        && let Ok(an) = arg.field(0).downcast::<Name>()
                    {
                        return ExeName::from_lean(an).matches_strs(&["UInt32"]);
                    }
                }
                return false;
            }
        }
    }
    false
}

/// Extract the full `ExeWorld` and ordered `Vec<ExeModuleInfo>` from loaded `Images`.
pub fn extract_exe_program<'a>(
    images: &'a Images,
    root_mod: &ExeName,
) -> (ExeWorld, Vec<ExeModuleInfo<'a>>) {
    // Pass 1: extract topological module deltas (including exact `orig_borrow`, `FnExcl`,
    // `closed_pap`, and ownership-verified `borrow_workers` scoped to each module's import closure).
    let mut world = ExeWorld::default();
    let mut known_modules: FxHashSet<ExeName> = FxHashSet::default();
    for (delta, _) in extract_world_deltas_from_images(images) {
        let is_core = delta.module_name.is_in_namespace("Init")
            || delta.module_name.is_in_namespace("Std")
            || delta.module_name.is_in_namespace("Lean")
            || delta.module_name.is_in_namespace("Lake");
        known_modules.insert(delta.module_name.clone());
        world.apply_delta_owned(delta, is_core);
    }

    // Pass 2: assemble complete per-module `ExeModuleInfo` records.
    let mut infos = Vec::with_capacity(images.modules().len());
    let mut mod_uses_lean: FxHashMap<ExeName, bool> = FxHashMap::default();
    for (idx, m) in images.modules().iter().enumerate() {
        let mname = ExeName::from_lean(images.module_name(idx));
        let pkg = world.module_pkgs.get(&mname).and_then(|p| p.clone());
        let is_module = world.module_is_module.get(&mname).copied().unwrap_or(false);
        let ir = images.ir(idx);
        let decls: Vec<Ref<'a, IrDecl>> = images
            .ir_decls(idx)
            .map(|a| a.iter().collect())
            .unwrap_or_default();

        // Merge imports across all `.olean` parts and `.ir`, preserving header order and keeping
        // runtime (`is_meta == false`) precedence when a module appears in both phases.
        let mut imports: Vec<ExeImport> = Vec::new();
        let mut imp_idx: FxHashMap<ExeName, usize> = FxHashMap::default();
        let mut merge_imports = |root: Ref<'_>| {
            for imp in read_imports(root, &known_modules, &world.module_pkgs) {
                if let Some(&pos) = imp_idx.get(&imp.module) {
                    if !imp.is_meta {
                        imports[pos].is_meta = false;
                    }
                    imports[pos].is_exported |= imp.is_exported;
                    imports[pos].is_all |= imp.is_all;
                } else {
                    imp_idx.insert(imp.module.clone(), imports.len());
                    imports.push(imp);
                }
            }
        };
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                merge_imports(part.root());
            }
        }
        merge_imports(ir.root());

        // Match `EmitC.lean:1029` (`usesModuleFrom env `Lean`): ignore comptime-only (`meta`) imports.
        let uses_lean_pkg = imports.iter().any(|imp| {
            !imp.is_meta
                && (imp.module.is_in_namespace("Lean")
                    || mod_uses_lean.get(&imp.module).copied().unwrap_or(false))
        });
        mod_uses_lean.insert(mname.clone(), uses_lean_pkg);

        let mut builtin_inits = Vec::new();
        let mut regular_inits = Vec::new();
        let mut seen_inits = FxHashSet::default();
        let mut init_order = Vec::new();
        let mut decl_positions: FxHashMap<ExeName, (usize, usize)> = FxHashMap::default();
        let mut exports = Vec::new();
        let mut seen_exports = FxHashSet::default();
        let mut meta_decls = FxHashSet::default();
        let mut collect = |root: Ref<'_>| {
            let mut btmp = Vec::new();
            read_init_attr(root, "Lean.builtinInitAttr", true, &mut btmp);
            for item in btmp {
                if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                    builtin_inits.push(item);
                }
            }
            let mut rtmp = Vec::new();
            read_init_attr(root, "Lean.regularInitAttr", false, &mut rtmp);
            for item in rtmp {
                if seen_inits.insert((item.decl.clone(), item.init_fn.clone(), item.is_builtin)) {
                    regular_inits.push(item);
                }
            }
            read_init_order_from_entries(root.field(module_data::ENTRIES), &mut init_order);
            read_decl_positions(root, &mut decl_positions);
            for item in read_export_attr(root) {
                if seen_exports.insert(item.clone()) {
                    exports.push(item);
                }
            }
            read_meta_ext(root, &mut meta_decls);
        };
        collect(ir.root());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                collect(part.root());
            }
        }
        let inits = merge_init_entries(builtin_inits, regular_inits, &init_order, &decl_positions);

        let mut closed_terms = FxHashSet::default();
        for &d in &decls {
            let head = decode_head(d);
            if head.ext.is_none() && head.params.is_empty() {
                let fname = ExeName::from_lean(head.name());
                if fname.is_closed_term() {
                    closed_terms.insert(fname);
                }
            }
        }

        let main_info = if mname == *root_mod {
            let main_arity = decls
                .iter()
                .find_map(|&d| {
                    let h = decode_head(d);
                    (h.ext.is_none() && ExeName::from_lean(h.name()).is_main())
                        .then_some(h.params.len() as u32)
                })
                .expect("root module must define `main`");
            let ret_u32 = main_returns_uint32(images, idx);
            Some((main_arity, ret_u32))
        } else {
            None
        };

        let mut fp = blake3::Hasher::new();
        fp.update(&m.ir_fingerprint());
        if let Ok(parts) = images.olean(idx) {
            for part in parts {
                fp.update(&part.fingerprint);
            }
        }

        infos.push(ExeModuleInfo {
            module_name: mname,
            pkg,
            is_module,
            uses_lean_pkg,
            imports,
            decls,
            meta_decls,
            inits,
            exports,
            closed_terms,
            main_info,
            fingerprint: *fp.finalize().as_bytes(),
        });
    }

    (world, infos)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stock_name_mangling_matches_lean_4_37() {
        assert_eq!(mangle_str("foo_bar"), "foo__bar");
        assert_eq!(mangle_str("foo'"), "foo_x27");
        assert_eq!(
            ExeName::from_strs(&["Init", "Prelude"]).mangle("initialize_"),
            "initialize_Init_Prelude"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::All),
            "initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::Runtime),
            "runtime_initialize_cedar_Cedar_Main"
        );
        assert_eq!(
            mk_module_init_fn(&ExeName::from_strs(&["Cedar", "Main"]), Some("cedar"), InitPhase::Comptime),
            "meta_initialize_cedar_Cedar_Main"
        );
        assert_eq!(to_c_name(&ExeName::from_strs(&["main"]), None, None), "_lean_main");
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "bar"]), Some("my_c_export"), Some("pkg")),
            "my_c_export"
        );
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "bar"]), None, Some("my_pkg")),
            "lp_my__pkg_Foo_bar"
        );
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Foo", "_boxed"]), None, None),
            "l_Foo___boxed"
        );
        // Embedded dots and string-vs-numeric segments stay distinct (exact `Name.mangleAux`).
        assert_eq!(
            to_c_name(&ExeName::from_strs(&["Rat", "term_/._"]), None, None),
            "l_Rat_term___x2f_x2e__"
        );
        assert_ne!(
            to_c_name(&ExeName::from_strs(&["a", "b.c"]), None, None),
            to_c_name(&ExeName::from_strs(&["a", "b", "c"]), None, None)
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("_private".into()),
                    NameSeg::Str("Init".into()),
                    NameSeg::Num(0),
                    NameSeg::Str("foo".into()),
                ]),
                None,
                None,
            ),
            "l___private_Init_0__foo"
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("a".into()),
                    NameSeg::Str("0".into()),
                ]),
                None,
                None,
            ),
            "l_a_000"
        );
        assert_eq!(
            to_c_name(
                &ExeName(vec![
                    NameSeg::Str("a".into()),
                    NameSeg::Num(0),
                ]),
                None,
                None,
            ),
            "l_a_0_"
        );
    }

    #[test]
    fn flat_base_world_matches_exe_world_and_workspace_overrides() {
        let m_init = ExeName::from_strs(&["Init", "Core"]);
        let m_lean = ExeName::from_strs(&["Lean", "Env"]);
        let fn_add = ExeName::from_strs(&["Nat", "add"]);
        let fn_null = ExeName::from_strs(&["Init", "unitVal"]);
        let fn_exp = ExeName::from_strs(&["Lean", "exportedFn"]);
        let fn_ext = ExeName::from_strs(&["Lean", "externFn"]);
        let fn_ext_only = ExeName::from_strs(&["Lean", "externOnly"]);

        let d1 = ModuleWorldDelta {
            module_name: m_init.clone(),
            pkg: None,
            is_module: true,
            decl_export: Vec::new(),
            extern_attrs: vec![(fn_ext.clone(), ExternEntryKind::Adhoc)],
            ir_decls: vec![
                IrDeclSummary {
                    name: fn_add.clone(),
                    params: vec![Ty::Object, Ty::Object],
                    orig_borrow: 0b11,
                    ret: Ty::Object,
                    first_ext_sym: None,
                },
                IrDeclSummary {
                    name: fn_null.clone(),
                    params: Vec::new(),
                    orig_borrow: 0,
                    ret: Ty::U32,
                    first_ext_sym: None,
                },
                IrDeclSummary {
                    name: fn_ext.clone(),
                    params: vec![Ty::U64],
                    orig_borrow: 0,
                    ret: Ty::U8,
                    first_ext_sym: Some("c_extern_fn".into()),
                },
            ],
            fn_excl: vec![(fn_add.clone(), FnExcl::FREE)],
            closed_pap: vec![(fn_null.clone(), fn_add.clone())],
            borrow_workers: Vec::new(),
        };
        let d2 = ModuleWorldDelta {
            module_name: m_lean.clone(),
            pkg: Some("lean".into()),
            is_module: false,
            decl_export: vec![(fn_exp.clone(), "lean_custom_exp".into())],
            extern_attrs: vec![(fn_ext_only.clone(), ExternEntryKind::Opaque)],
            ir_decls: vec![IrDeclSummary {
                name: fn_exp.clone(),
                params: vec![Ty::Object],
                orig_borrow: 0,
                ret: Ty::Object,
                first_ext_sym: None,
            }],
            fn_excl: vec![(fn_exp.clone(), FnExcl::only_via_one(0, 2))],
            closed_pap: Vec::new(),
            borrow_workers: Vec::new(),
        };

        let mut ref_world = ExeWorld::default();
        ref_world.apply_delta(&d1, true);
        ref_world.apply_delta(&d2, true);

        let base_key = [0x42u8; 32];
        let entries = vec![(d1, false), (d2, true)];
        let (nm, nd, _, _) = verify_flat_base_parity(&entries).unwrap();
        assert_eq!(nm, 2);
        assert_eq!(nd, 5);
        let flat = FlatBaseWorld::build("build-1", &base_key, &entries).unwrap();
        let reloaded = FlatBaseWorld::from_bytes(flat.as_bytes().to_vec(), "build-1", &base_key).unwrap();
        assert!(FlatBaseWorld::from_bytes(flat.as_bytes().to_vec(), "build-2", &base_key).is_err());
        let mut damaged = flat.as_bytes().to_vec();
        let last = damaged.len() - 1;
        damaged[last] ^= 0xff;
        assert!(FlatBaseWorld::from_bytes(damaged.clone(), "build-1", &base_key).is_err());

        // Also exercise the zero-copy `FlatBaseWorld::from_file` mmap loader (damaged copy in its
        // own file so the active immutable mapping `mapped` is never overwritten in place).
        let tmp_path = std::env::temp_dir().join(format!(
            "leap-flat-base-test-{}.bin",
            leap_sys::fs::unique_name()
        ));
        let tmp_damaged = std::env::temp_dir().join(format!(
            "leap-flat-base-damaged-{}.bin",
            leap_sys::fs::unique_name()
        ));
        std::fs::write(&tmp_path, flat.as_bytes()).unwrap();
        std::fs::write(&tmp_damaged, &damaged).unwrap();
        let mapped = FlatBaseWorld::from_file(&tmp_path, "build-1", &base_key).unwrap();
        assert_eq!(mapped.as_bytes(), reloaded.as_bytes());
        assert!(FlatBaseWorld::from_file(&tmp_path, "build-2", &base_key).is_err());
        assert!(FlatBaseWorld::from_file(&tmp_damaged, "build-1", &base_key).is_err());
        let _ = std::fs::remove_file(&tmp_path);
        let _ = std::fs::remove_file(&tmp_damaged);

        let mut flat_world = ExeWorld::with_base(mapped);
        assert!(flat_world.has_module(&m_init));
        assert!(flat_world.module_is_module(&m_init));
        assert!(!flat_world.base_uses_lean(&m_init));
        assert_eq!(flat_world.module_pkg(&m_init), None);
        assert!(flat_world.has_module(&m_lean));
        assert!(!flat_world.module_is_module(&m_lean));
        assert!(flat_world.base_uses_lean(&m_lean));
        assert_eq!(flat_world.module_pkg(&m_lean), Some("lean"));

        for d in [&fn_add, &fn_null, &fn_exp, &fn_ext, &fn_ext_only] {
            assert_eq!(flat_world.arity(d), ref_world.arity(d), "arity for {d}");
            assert_eq!(flat_world.decl_sig(d), ref_world.decl_sig(d), "sig for {d}");
            assert_eq!(flat_world.nullary_ty(d), ref_world.nullary_ty(d), "nullary for {d}");
            assert_eq!(flat_world.has_c_extern(d), ref_world.has_c_extern(d), "has_ext for {d}");
            assert_eq!(flat_world.c_extern(d).is_some(), ref_world.c_extern(d).is_some());
            assert_eq!(flat_world.c_name(d), ref_world.c_name(d), "c_name for {d}");
            assert_eq!(flat_world.is_stock_core_decl(d), ref_world.is_stock_core_decl(d));
        }

        // Workspace module overrides base cleanly.
        let m_ws = ExeName::from_strs(&["Main"]);
        let ws_delta = ModuleWorldDelta {
            module_name: m_ws.clone(),
            pkg: Some("app".into()),
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![IrDeclSummary {
                name: fn_add.clone(),
                params: vec![Ty::U64],
                orig_borrow: 0,
                ret: Ty::U64,
                first_ext_sym: None,
            }],
            fn_excl: Vec::new(),
            closed_pap: Vec::new(),
            borrow_workers: Vec::new(),
        };
        flat_world.reserve_decls(ws_delta.ir_decls.len());
        flat_world.apply_delta_owned(ws_delta, false);
        assert!(!flat_world.is_stock_core_decl(&fn_add));
        assert_eq!(flat_world.arity(&fn_add), Some(1));
        assert_eq!(flat_world.c_name(&fn_add), "lp_app_Nat_add");

        // Core-layer filtering: `Init` is always available, `Lean` requires `CORE_LEAN`.
        assert!(flat_world.decl_available_at_runtime(&fn_null, None, 0));
        assert!(!flat_world.decl_available_at_runtime(&fn_exp, None, 0));
        assert!(flat_world.decl_available_at_runtime(&fn_exp, None, CORE_LEAN));
        assert!(!flat_world.decl_available_at_runtime(&fn_ext_only, None, 0));
        assert!(flat_world.decl_available_at_runtime(&fn_ext_only, None, CORE_LEAN));

        // Overriding an existing workspace declaration clears stale `fn_excl`, `closed_pap`,
        // `borrow_workers`, and nullary status, and updates its package.
        let m_ws2 = ExeName::from_strs(&["Main2"]);
        let ws_null_first = ModuleWorldDelta {
            module_name: m_ws.clone(),
            pkg: Some("app".into()),
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![IrDeclSummary {
                name: fn_null.clone(),
                params: Vec::new(),
                orig_borrow: 0,
                ret: Ty::Object,
                first_ext_sym: None,
            }],
            fn_excl: vec![(fn_null.clone(), FnExcl::FREE)],
            closed_pap: vec![(fn_null.clone(), fn_add.clone())],
            borrow_workers: vec![(
                fn_null.clone(),
                BorrowWorkerSummary {
                    orig_borrow: 0,
                    add_borrow: 1,
                },
            )],
        };
        flat_world.apply_delta_owned(ws_null_first, false);
        assert_eq!(flat_world.nullary_ty(&fn_null), Some(Ty::Object));
        assert_eq!(flat_world.fn_excl_in_closure(&fn_null, None), FnExcl::FREE);
        assert_eq!(
            flat_world.closed_pap_in_closure(&fn_null, None),
            Some(fn_add.clone())
        );
        assert!(flat_world.borrow_worker_in_closure(&fn_null, None).is_some());

        let ws_null_override = ModuleWorldDelta {
            module_name: m_ws2,
            pkg: Some("app2".into()),
            is_module: false,
            decl_export: Vec::new(),
            extern_attrs: Vec::new(),
            ir_decls: vec![IrDeclSummary {
                name: fn_null.clone(),
                params: vec![Ty::Object],
                orig_borrow: 1,
                ret: Ty::U64,
                first_ext_sym: None,
            }],
            fn_excl: Vec::new(),
            closed_pap: Vec::new(),
            borrow_workers: Vec::new(),
        };
        flat_world.apply_delta_owned(ws_null_override, false);
        assert_eq!(flat_world.nullary_ty(&fn_null), None);
        assert_eq!(flat_world.arity(&fn_null), Some(1));
        assert_eq!(flat_world.orig_borrow_in_closure(&fn_null, None), Some(1));
        assert_eq!(flat_world.fn_excl_in_closure(&fn_null, None), FnExcl::MayTest);
        assert_eq!(flat_world.closed_pap_in_closure(&fn_null, None), None);
        assert_eq!(flat_world.borrow_worker_in_closure(&fn_null, None), None);
        assert_eq!(flat_world.c_name(&fn_null), "lp_app2_Init_unitVal");
    }
}
