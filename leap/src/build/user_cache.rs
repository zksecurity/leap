//! The user's cache of module artifacts across `leap build`s:
//! `~/.cache/leap/artifacts/`, a store as a build's is (files named by their artifact hash), and `~/.cache/leap/index/`,
//! one file per key, which names the artifact built for the key, the module's messages, which a build that takes
//! the artifact reports again, and the files its commands read (`include_str` and the like) with their BLAKE3, which
//! a lookup checks: the artifact is the key's only while they are unchanged. What its linters read, and what else its
//! elaboration took from outside (a directory's listing, the environment, its own path), a build does not check, as Lake
//! does not; `lean FILE` does, for FILE ([`UserCache::for_lean_file`]). A module's key is BLAKE3 over its module key
//! and its direct imports' artifact hashes in header order; the module key is BLAKE3 over the build identity of the binary
//! that elaborates it (`LEAP_BUILD_ID`: its sources, LeapMeta's and the toolchain's, the artifact format among them), the
//! identity of the toolchain's set it is built over (its artifact's header names it, the same whether the build took the
//! rest of its imports from a dependency set or built them), the module's name, its source and its Lake settings (all its
//! effective options). `~/.cache/leap/modules/` has an empty file for each module key the cache has an entry under: a
//! module without one is built whatever its imports' artifacts are.
//! Artifacts and entries are written once, by rename, so concurrent builds need no lock.
use super::output;
use crate::artifact::Hash;
use crate::build::plan_cache::Stamp;
use crate::elab::lean_meta::FileReads;
use lean_rt::prims::io::ObservedRead;
use rustc_hash::FxHashMap;
use serde::Deserialize;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, RwLock};

const STAMP_MAGIC: &[u8; 8] = b"LFSC0003";
const STAMP_ENTRY_BYTES: usize = 128;
const MAX_STAMP_ENTRIES: usize = 65_536;
const MAX_STAMP_WORKSPACES: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct VerifiedFile {
    stat: Stamp,
    lstat: Stamp,
    hash: Hash,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StampEntry {
    path_hash: Hash,
    file: VerifiedFile,
}

fn encode_stamp(s: Stamp, out: &mut Vec<u8>) {
    let (len, modified, dev, ino) = s.parts();
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&modified.to_le_bytes());
    out.extend_from_slice(&dev.to_le_bytes());
    out.extend_from_slice(&ino.to_le_bytes());
}

fn decode_stamp(b: &[u8]) -> Stamp {
    let len = u64::from_le_bytes(b[0..8].try_into().unwrap());
    let modified = i64::from_le_bytes(b[8..16].try_into().unwrap());
    let dev = u64::from_le_bytes(b[16..24].try_into().unwrap());
    let ino = u64::from_le_bytes(b[24..32].try_into().unwrap());
    Stamp::from_parts(len, modified, dev, ino)
}

fn encode_stamp_entries(entries: &[StampEntry]) -> Vec<u8> {
    let mut out = Vec::with_capacity(STAMP_MAGIC.len() + entries.len() * STAMP_ENTRY_BYTES);
    out.extend_from_slice(STAMP_MAGIC);
    for e in entries {
        out.extend_from_slice(&e.path_hash);
        encode_stamp(e.file.stat, &mut out);
        encode_stamp(e.file.lstat, &mut out);
        out.extend_from_slice(&e.file.hash);
    }
    out
}

fn decode_stamp_entries(bytes: &[u8]) -> Option<Vec<StampEntry>> {
    let rest = bytes.strip_prefix(STAMP_MAGIC)?;
    if rest.len() % STAMP_ENTRY_BYTES != 0 {
        return None;
    }
    let count = (rest.len() / STAMP_ENTRY_BYTES).min(MAX_STAMP_ENTRIES);
    let mut out = Vec::with_capacity(count);
    for chunk in rest.chunks_exact(STAMP_ENTRY_BYTES).take(count) {
        let path_hash: Hash = chunk[0..32].try_into().unwrap();
        let stat = decode_stamp(&chunk[32..64]);
        let lstat = decode_stamp(&chunk[64..96]);
        let hash: Hash = chunk[96..128].try_into().unwrap();
        out.push(StampEntry { path_hash, file: VerifiedFile { stat, lstat, hash } });
    }
    Some(out)
}

// Parallel validators can each encounter large stock artifacts. Keep only a
// streaming buffer per thread, independent of artifact size.
fn file_digest(path: &Path) -> Option<Hash> {
    let file = std::fs::File::open(path).ok()?;
    let mut hasher = blake3::Hasher::new();
    hasher.update_reader(file).ok()?;
    Some(*hasher.finalize().as_bytes())
}

fn path_stamp_key(path: &Path) -> Hash {
    *blake3::hash(path.as_os_str().as_encoded_bytes()).as_bytes()
}

/// The digest of a module's source `bytes` as a module's key has it, with `\n` for each `\r\n`, as Lean reads the file and Lake hashes it: a
/// checkout with the line endings of Windows is of the same sources.
pub(crate) fn source_digest(bytes: &[u8]) -> Hash {
    if memchr::memmem::find(bytes, b"\r\n").is_none() { return *blake3::hash(bytes).as_bytes(); }
    let mut hasher = blake3::Hasher::new();
    let mut from = 0;
    for at in memchr::memmem::find_iter(bytes, b"\r\n") {
        hasher.update(&bytes[from..at]);
        from = at + 1;
    }
    *hasher.update(&bytes[from..]).finalize().as_bytes()
}

/// Which digest of a file is asked for.
#[derive(Clone, Copy, PartialEq)]
enum DigestOf {
    /// Its bytes.
    File,
    /// [`source_digest`].
    Source,
}

impl DigestOf {
    fn read(self, path: &Path) -> Option<Hash> {
        match self {
            DigestOf::File => file_digest(path),
            DigestOf::Source => std::fs::read(path).ok().map(|bytes| source_digest(&bytes)),
        }
    }

    /// The key of its stamp: the two digests of a file have one each.
    fn stamp_key(self, path: &Path) -> Hash {
        let key = path_stamp_key(path);
        match self {
            DigestOf::File => key,
            DigestOf::Source => *blake3::hash(&key).as_bytes(),
        }
    }
}

/// Settled `(lstat, stat) -> blake3` verification cache persisted per workspace under
/// `~/.cache/leap/file-stamps/<ws_hash>.bin`. Keys are BLAKE3 hashes of paths stored in a single
/// sorted flat `Vec<StampEntry>` (zero per-entry heap allocations) so loading, binary search, and
/// releasing before `fork()` keep memory minimal. Only files already older than `plan_cache::RACY`
/// whose `(lstat, stat)` held unchanged across the read are ever persisted, so a warm repeat edit
/// validates unchanged `.lean`/`.olean`/`.ir`/`.trace` and read files via `lstat`+`stat` alone
/// while any edit, truncation, atomic replace, deletion, or symlink retargeting forces re-hashing.
struct FileStampStore {
    path: PathBuf,
    loaded: Vec<StampEntry>,
    dirty: Mutex<FxHashMap<Hash, VerifiedFile>>,
}

impl FileStampStore {
    fn open(stamps_dir: &Path, canon_ws: &Path) -> Self {
        let ws_hash = blake3::hash(canon_ws.as_os_str().as_encoded_bytes()).to_hex();
        let path = stamps_dir.join(format!("{}.bin", &ws_hash[..32]));
        let mut loaded: Vec<StampEntry> = std::fs::read(&path)
            .ok()
            .and_then(|bytes| decode_stamp_entries(&bytes))
            .unwrap_or_default();
        if !loaded.is_sorted_by_key(|e| e.path_hash) {
            loaded.sort_unstable_by_key(|e| e.path_hash);
            loaded.dedup_by_key(|e| e.path_hash);
        }
        Self { path, loaded, dirty: Mutex::new(FxHashMap::default()) }
    }

    fn lookup_loaded(&self, key: &Hash) -> Option<VerifiedFile> {
        self.loaded
            .binary_search_by_key(key, |e| e.path_hash)
            .ok()
            .map(|idx| self.loaded[idx].file)
    }

    fn digest_for_file(&self, path: &Path, of: DigestOf) -> Option<Hash> {
        let (cur_lstat, cur_stat) = crate::build::plan_cache::file_stamps(path)?;
        let key = of.stamp_key(path);
        if let Some(rec) = self.lookup_loaded(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        if let Ok(dirty) = self.dirty.lock()
            && let Some(rec) = dirty.get(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        let before = crate::build::plan_cache::now();
        let actual = of.read(path)?;
        if cur_stat.settled(before)
            && cur_lstat.settled(before)
            && crate::build::plan_cache::file_stamps(path) == Some((cur_lstat, cur_stat))
            && let Ok(mut dirty) = self.dirty.lock()
            && dirty.len() < MAX_STAMP_ENTRIES
        {
            dirty.insert(key, VerifiedFile { stat: cur_stat, lstat: cur_lstat, hash: actual });
        }
        Some(actual)
    }

    #[cfg(test)]
    fn verify_blake3(&self, path: &Path, expected_hex: &str) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.digest_for_file(path, DigestOf::File).is_some_and(|actual| actual == expected)
    }

    fn flush(&self) {
        let Ok(mut dirty_guard) = self.dirty.lock() else { return };
        if dirty_guard.is_empty() {
            return;
        }
        let dirty = std::mem::take(&mut *dirty_guard);
        drop(dirty_guard);
        let mut merged: Vec<StampEntry> = Vec::with_capacity((self.loaded.len() + dirty.len()).min(MAX_STAMP_ENTRIES));
        for (&path_hash, &file) in &dirty {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            merged.push(StampEntry { path_hash, file });
        }
        for &entry in &self.loaded {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            if !dirty.contains_key(&entry.path_hash) {
                merged.push(entry);
            }
        }
        merged.sort_unstable_by_key(|e| e.path_hash);
        let Some(dir) = self.path.parent() else { return };
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        let out = encode_stamp_entries(&merged);
        let staging = self.path.with_extension(format!("bin.tmp-{}", leap_sys::fs::unique_name()));
        if std::fs::write(&staging, &out).is_ok() {
            if std::fs::rename(&staging, &self.path).is_err() {
                let _ = std::fs::remove_file(&staging);
                return;
            }
        } else {
            let _ = std::fs::remove_file(&staging);
            return;
        }
        if let Ok(read_dir) = std::fs::read_dir(dir) {
            let mut others: Vec<(std::time::SystemTime, PathBuf)> = read_dir
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| p != &self.path && p.extension().is_some_and(|ext| ext == "bin"))
                .map(|p| (std::fs::metadata(&p).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH), p))
                .collect();
            if others.len() >= MAX_STAMP_WORKSPACES {
                others.sort_by(|a, b| b.0.cmp(&a.0));
                for (_, old) in others.into_iter().skip(MAX_STAMP_WORKSPACES.saturating_sub(1)) {
                    let _ = std::fs::remove_file(old);
                }
            }
        }
    }
}

pub(crate) struct UserCache {
    /// Where entries are looked up: the cache's own directories, or a run's read-only home cache
    /// (`lean_meta::cache_base_dir`).
    read_store: PathBuf,
    read_index: PathBuf,
    read_modules: PathBuf,
    /// Where entries are recorded.
    store: PathBuf,
    index: PathBuf,
    modules: PathBuf,
    stamps_dir: Option<PathBuf>,
    /// Whether the stamps of the files that it verifies go there.
    keeps_stamps: bool,
    file_stamps: RwLock<Option<FileStampStore>>,
    /// The index of an archive being admitted, read where the cache's own has no entry ([`UserCache::with_staged`]).
    staged: Option<PathBuf>,
    /// The headers of artifacts that are not in the store, by their hashes, which stand for them in a lookup ([`UserCache::with_headers`]).
    headers: Option<PathBuf>,
    /// The file `lean` checks ([`UserCache::for_lean_file`]).
    lean_file: Option<PathBuf>,
    /// Whether lookups for [`UserCache::lean_file`] must always miss (e.g. `--load-dynlib`, which is not in the cache key).
    bypass_lean_file: bool,
    /// The dependency set the lookups are over ([`UserCache::over`]).
    set: Mutex<Option<LookupSet>>,
}

/// A dependency set that modules are looked up over: its directory, and its modules' artifacts once an entry asks.
struct LookupSet {
    dir: PathBuf,
    artifacts: Option<FxHashMap<String, String>>,
}

impl Drop for UserCache {
    fn drop(&mut self) {
        self.flush_and_release_stamps();
    }
}

/// What a module's cache entry says of the module's elaboration besides its artifact and messages.
pub(super) struct Observed<'a> {
    /// What it read and otherwise had to do with the outside of its process.
    pub(super) files: &'a FileReads,
    /// Its library's extra inputs ([`super::plan::NativeKey::inputs`]).
    pub(super) inputs: Option<&'a str>,
    /// The dependency modules outside its own import closure that it imported with `Lean.importModules`, with their
    /// artifacts, if it called that at all.
    pub(super) imported: Option<&'a [(String, Hash)]>,
    /// Whether its artifact or messages contain its checkout's path: the entry then serves that source path alone.
    pub(super) path_dependent: bool,
}

#[derive(Default)]
enum RawReadHash {
    #[default]
    Missing,
    Null,
    Str(String),
    Invalid,
}

fn drain_seq<'de, A: serde::de::SeqAccess<'de>>(mut seq: A) -> Result<(), A::Error> {
    while seq.next_element::<serde::de::IgnoredAny>()?.is_some() {}
    Ok(())
}

fn drain_map<'de, A: serde::de::MapAccess<'de>>(mut map: A) -> Result<(), A::Error> {
    while map.next_entry::<serde::de::IgnoredAny, serde::de::IgnoredAny>()?.is_some() {}
    Ok(())
}

macro_rules! ignore_non_matching_json {
    ($ret:expr, $($kind:ident),* $(,)?) => {
        $(ignore_non_matching_json!(@one $kind, $ret);)*
    };
    (@one bool, $ret:expr) => {
        fn visit_bool<E: serde::de::Error>(self, _: bool) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one i64, $ret:expr) => {
        fn visit_i64<E: serde::de::Error>(self, _: i64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one u64, $ret:expr) => {
        fn visit_u64<E: serde::de::Error>(self, _: u64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one f64, $ret:expr) => {
        fn visit_f64<E: serde::de::Error>(self, _: f64) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one str, $ret:expr) => {
        fn visit_str<E: serde::de::Error>(self, _: &str) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one bytes, $ret:expr) => {
        fn visit_bytes<E: serde::de::Error>(self, _: &[u8]) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one unit, $ret:expr) => {
        fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> { Ok($ret) }
    };
    (@one seq, $ret:expr) => {
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
            drain_seq(seq)?;
            Ok($ret)
        }
    };
    (@one map, $ret:expr) => {
        fn visit_map<A: serde::de::MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
            drain_map(map)?;
            Ok($ret)
        }
    };
}

fn deserialize_raw_hash<'de, D>(de: D) -> Result<RawReadHash, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = RawReadHash;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string, null, or ignored JSON value")
        }
        fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
            Ok(RawReadHash::Null)
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            Ok(RawReadHash::Str(v.to_owned()))
        }
        fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
            Ok(RawReadHash::Str(v))
        }
        ignore_non_matching_json!(RawReadHash::Invalid, bool, i64, u64, f64, bytes, seq, map);
    }
    de.deserialize_any(V)
}

struct RawReadHashField(RawReadHash);

impl<'de> serde::Deserialize<'de> for RawReadHashField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        deserialize_raw_hash(de).map(Self)
    }
}

enum NullableStrField {
    Null,
    Str(String),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for NullableStrField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = NullableStrField;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a string, null, or ignored JSON value")
            }
            fn visit_unit<E: serde::de::Error>(self) -> Result<Self::Value, E> {
                Ok(NullableStrField::Null)
            }
            fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
                Ok(NullableStrField::Str(v.to_owned()))
            }
            fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
                Ok(NullableStrField::Str(v))
            }
            ignore_non_matching_json!(NullableStrField::Invalid, bool, i64, u64, f64, bytes, seq, map);
        }
        de.deserialize_any(V)
    }
}

struct RawReadEntry {
    kind: Option<String>,
    path: Option<String>,
    hash: RawReadHash,
}

enum RawReadItem {
    Obj(RawReadEntry),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for RawReadItem {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = RawReadItem;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a read object or ignored JSON value")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
                let mut kind = None;
                let mut path = None;
                let mut hash = RawReadHash::Missing;
                let mut seen_kind = false;
                let mut seen_path = false;
                let mut seen_hash = false;
                let mut invalid = false;
                while let Some(key) = map.next_key::<std::borrow::Cow<'de, str>>()? {
                    match key.as_ref() {
                        "kind" => {
                            if seen_kind {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_kind = true;
                                match map.next_value::<NullableStrField>()? {
                                    NullableStrField::Null => kind = None,
                                    NullableStrField::Str(s) => kind = Some(s),
                                    NullableStrField::Invalid => invalid = true,
                                }
                            }
                        }
                        "path" => {
                            if seen_path {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_path = true;
                                match map.next_value::<NullableStrField>()? {
                                    NullableStrField::Null => path = None,
                                    NullableStrField::Str(s) => path = Some(s),
                                    NullableStrField::Invalid => invalid = true,
                                }
                            }
                        }
                        "hash" => {
                            if seen_hash {
                                invalid = true;
                                let _ = map.next_value::<serde::de::IgnoredAny>()?;
                            } else {
                                seen_hash = true;
                                hash = map.next_value::<RawReadHashField>()?.0;
                            }
                        }
                        _ => {
                            let _ = map.next_value::<serde::de::IgnoredAny>()?;
                        }
                    }
                }
                if invalid {
                    Ok(RawReadItem::Invalid)
                } else {
                    Ok(RawReadItem::Obj(RawReadEntry { kind, path, hash }))
                }
            }
            ignore_non_matching_json!(RawReadItem::Invalid, bool, i64, u64, f64, str, bytes, unit, seq);
        }
        de.deserialize_any(V)
    }
}

enum RawStockItem {
    Pair(String, String),
    Invalid,
}

impl<'de> serde::Deserialize<'de> for RawStockItem {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = RawStockItem;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a [path, hash] pair or ignored JSON value")
            }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let first = match seq.next_element::<RawOptStringField>()? {
                    Some(RawOptStringField(RawOptString::Str(s))) => s,
                    Some(_) => {
                        drain_seq(seq)?;
                        return Ok(RawStockItem::Invalid);
                    }
                    None => return Ok(RawStockItem::Invalid),
                };
                let second = match seq.next_element::<RawOptStringField>()? {
                    Some(RawOptStringField(RawOptString::Str(s))) => s,
                    Some(_) => {
                        drain_seq(seq)?;
                        return Ok(RawStockItem::Invalid);
                    }
                    None => return Ok(RawStockItem::Invalid),
                };
                if seq.next_element::<serde::de::IgnoredAny>()?.is_some() {
                    drain_seq(seq)?;
                    return Ok(RawStockItem::Invalid);
                }
                Ok(RawStockItem::Pair(first, second))
            }
            ignore_non_matching_json!(RawStockItem::Invalid, bool, i64, u64, f64, str, bytes, unit, map);
        }
        de.deserialize_any(V)
    }
}

#[derive(Default)]
enum RawOptString {
    #[default]
    Missing,
    Str(String),
    Other,
}

impl RawOptString {
    fn is_present(&self) -> bool {
        !matches!(self, Self::Missing)
    }

    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            Self::Missing | Self::Other => None,
        }
    }
}

fn deserialize_raw_opt_string<'de, D>(de: D) -> Result<RawOptString, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = RawOptString;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a string or ignored JSON value")
        }
        fn visit_str<E: serde::de::Error>(self, v: &str) -> Result<Self::Value, E> {
            Ok(RawOptString::Str(v.to_owned()))
        }
        fn visit_string<E: serde::de::Error>(self, v: String) -> Result<Self::Value, E> {
            Ok(RawOptString::Str(v))
        }
        ignore_non_matching_json!(RawOptString::Other, bool, i64, u64, f64, bytes, unit, seq, map);
    }
    de.deserialize_any(V)
}

struct RawOptStringField(RawOptString);

impl<'de> serde::Deserialize<'de> for RawOptStringField {
    fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
        deserialize_raw_opt_string(de).map(Self)
    }
}

fn deserialize_opt_bool<'de, D>(de: D) -> Result<Option<bool>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = Option<bool>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a boolean or ignored JSON value")
        }
        fn visit_bool<E: serde::de::Error>(self, v: bool) -> Result<Self::Value, E> {
            Ok(Some(v))
        }
        ignore_non_matching_json!(None, i64, u64, f64, str, bytes, unit, seq, map);
    }
    de.deserialize_any(V)
}

fn deserialize_opt_vec<'de, D, T>(de: D) -> Result<Option<Vec<T>>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::Deserialize<'de>,
{
    struct V<T>(std::marker::PhantomData<T>);
    impl<'de, T: serde::Deserialize<'de>> serde::de::Visitor<'de> for V<T> {
        type Value = Option<Vec<T>>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an array or ignored JSON value")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut out = Vec::with_capacity(seq.size_hint().unwrap_or(0));
            while let Some(item) = seq.next_element::<T>()? {
                out.push(item);
            }
            Ok(Some(out))
        }
        ignore_non_matching_json!(None, bool, i64, u64, f64, str, bytes, unit, map);
    }
    de.deserialize_any(V(std::marker::PhantomData))
}

fn deserialize_opt_self_digests<'de, D>(de: D) -> Result<Option<crate::build::interface::SelfDigests>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct V;
    impl<'de> serde::de::Visitor<'de> for V {
        type Value = Option<crate::build::interface::SelfDigests>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a 3- or 4-element array of hex digests or ignored JSON value")
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut hashes = [[0u8; 32]; 4];
            let mut count = 0usize;
            let mut valid = true;
            while let Some(RawOptStringField(s)) = seq.next_element::<RawOptStringField>()? {
                if valid && count < 4 {
                    if let RawOptString::Str(hex) = s
                        && let Ok(h) = crate::artifact::of_hex(&hex)
                    {
                        hashes[count] = h;
                    } else {
                        valid = false;
                    }
                } else {
                    valid = false;
                }
                count += 1;
            }
            if !valid {
                return Ok(None);
            }
            match count {
                3 => Ok(Some(crate::build::interface::SelfDigests {
                    pub_hash: hashes[0],
                    meta_hash: hashes[1],
                    all_hash: hashes[2],
                    kernel_pub_hash: hashes[2],
                })),
                4 => Ok(Some(crate::build::interface::SelfDigests {
                    pub_hash: hashes[0],
                    meta_hash: hashes[1],
                    all_hash: hashes[2],
                    kernel_pub_hash: hashes[3],
                })),
                _ => Ok(None),
            }
        }
        ignore_non_matching_json!(None, bool, i64, u64, f64, str, bytes, unit, map);
    }
    de.deserialize_any(V)
}

#[derive(serde::Deserialize)]
struct RawIndexEntry {
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    path_dependent: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    check_only: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    artifact: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    messages: RawOptString,
    #[serde(default, deserialize_with = "deserialize_opt_vec")]
    reads: Option<Vec<RawReadItem>>,
    #[serde(default, deserialize_with = "deserialize_opt_vec")]
    stock_files: Option<Vec<RawStockItem>>,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    source_path: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    real_source_path: RawOptString,
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    workspace: RawOptString,
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    stand_in: Option<bool>,
    /// [`Facts::seal`].
    #[serde(default, deserialize_with = "deserialize_raw_opt_string")]
    facts: RawOptString,
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    untracked: Option<bool>,
    #[serde(default, deserialize_with = "deserialize_opt_vec")]
    linter_reads: Option<Vec<RawReadItem>>,
    /// The source path the module was built at, as named and resolved, when its elaboration observed it.
    #[serde(default)]
    observed_path: Option<(String, String)>,
    #[serde(default)]
    inputs: Option<String>,
    #[serde(default, deserialize_with = "deserialize_opt_bool")]
    no_interface: Option<bool>,
    /// The dependency modules outside its imports that its elaboration imported, with their artifacts' hashes.
    #[serde(default)]
    imported: Vec<(String, String)>,
    #[serde(default, deserialize_with = "deserialize_opt_self_digests")]
    self_digests: Option<crate::build::interface::SelfDigests>,
}

/// Candidate entry read from an index file before validating its `stock_files` and `reads` hashes,
/// enabling `cached_prefix` to walk topological artifact hashes first and validate files in parallel.
pub(crate) struct CandidateEntry {
    pub(crate) artifact: Hash,
    messages: String,
    reads: Vec<RawReadItem>,
    stock_files: Vec<(String, Hash)>,
    norm_src: PathBuf,
    path_dependent: bool,
    pub(crate) from_stand_in: bool,
    no_interface: bool,
    stand_in: Option<bool>,
    sealed: Option<std::sync::Arc<Sealed>>,
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
    /// Whether it is taken as its publisher built it ([`published_key`]).
    as_published: bool,
}

impl CandidateEntry {
    /// Whether it is of files that may be others here.
    fn has_conditions(&self) -> bool {
        !self.stock_files.is_empty() || self.reads.iter().any(|read| !self.as_published || !matches!(read, RawReadItem::Obj(read) if read.kind.as_deref() == Some("cwd")))
    }

    /// Whether validating this candidate can consult the workspace's `FileStampStore` (`verify_blake3`).
    pub(crate) fn needs_file_stamps(&self) -> bool {
        !self.stock_files.is_empty()
            || self.reads.iter().any(|r| matches!(r, RawReadItem::Obj(e) if matches!(e.hash, RawReadHash::Str(_))))
    }
}

/// What an index entry says of its artifact besides its hash, which spares a build of many cached modules opening every artifact. An entry
/// without it is as good: the artifact is read.
#[derive(Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct Facts {
    /// Whether the artifact and its whole import closure are leap's own builds ([`leap_built`]).
    leap_built: bool,
    pub(crate) header: crate::artifact::Header,
    pub(crate) directory: crate::artifact::Directory,
    /// [`super::deps::cold_exts`].
    pub(crate) cold_exts: Option<Vec<String>>,
}

impl Facts {
    /// What the artifact `artifact` in the store `store` says itself.
    fn read(store: &Path, artifact: &Hash) -> Result<Facts, String> {
        let a = crate::artifact::Artifact::open(store, artifact)?;
        Ok(Facts { leap_built: is_leap_built(&a)?, header: a.header.clone(), directory: a.directory().clone(), cold_exts: super::deps::cold_exts(&a)? })
    }

    /// Whether the artifact is made of stock's build ([`crate::artifact::Origin::StandIn`]).
    pub(crate) fn is_stand_in(&self) -> bool {
        self.header.origin == crate::artifact::Origin::StandIn
    }

    fn checksum(format: &str, artifact: &Hash, bytes: &[u8]) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap index entry v1: the facts of an artifact");
        // Of an artifact of another format this version says itself that it can't read it.
        h.update(format.as_bytes());
        h.update(artifact);
        h.update(bytes);
        *h.finalize().as_bytes()
    }

    /// The facts of the artifact `artifact` as its entry has them: in hexadecimal digits, after a checksum over them, the artifact's hash
    /// and the format that this version reads.
    fn seal(&self, artifact: &Hash) -> String {
        let bytes = bincode::serialize(self).expect("the facts of an artifact");
        Self::checksum(crate::artifact::FORMAT_DIGEST, artifact, &bytes).iter().chain(&bytes).flat_map(|b| [b >> 4, b & 15]).map(|d| char::from_digit(d.into(), 16).expect("a digit")).collect()
    }

    /// The facts `text` of the artifact `artifact`, whose file has `len` bytes: none when they are not sealed for it, or it has another length.
    fn unseal(text: &str, artifact: &Hash, len: u64) -> Option<Facts> {
        let digit = |b: u8| char::from(b).to_digit(16).map(|d| d as u8);
        let digits = text.as_bytes();
        if digits.len() % 2 != 0 { return None; }
        let bytes = digits.chunks_exact(2).map(|d| Some(digit(d[0])? << 4 | digit(d[1])?)).collect::<Option<Vec<u8>>>()?;
        let (checksum, bytes) = bytes.split_first_chunk::<32>()?;
        if *checksum != Self::checksum(crate::artifact::FORMAT_DIGEST, artifact, bytes) { return None; }
        let facts: Facts = bincode::deserialize(bytes).ok()?;
        facts.directory.readable(artifact, usize::try_from(len).ok()?).is_ok().then_some(facts)
    }

    /// Make `entry` one of the artifact `artifact`, which `store` has: what the entry said of another goes, and it says only what is read
    /// of this one now, so nothing when that fails.
    fn name(entry: &mut serde_json::Value, store: &Path, artifact: &Hash) {
        entry["artifact"] = crate::artifact::hex(artifact).into();
        Self::remove(entry);
        let Ok(facts) = Self::read(store, artifact) else { return };
        entry["stand_in"] = facts.is_stand_in().into();
        entry["facts"] = facts.seal(artifact).into();
    }

    /// Take out of `entry` what it says of its artifact, as of one that a package brings or takes along: a machine believes only what it read
    /// of an artifact itself.
    pub(crate) fn remove(entry: &mut serde_json::Value) {
        if let Some(entry) = entry.as_object_mut() {
            entry.remove("stand_in");
            entry.remove("facts");
        }
    }
}

/// An entry's facts as the entry has them, unsealed when one is asked for: a build that opens no artifact for them asks for none.
#[derive(Debug)]
pub(crate) struct Sealed {
    text: String,
    artifact: Hash,
    /// The length of the artifact's file.
    len: u64,
    facts: std::sync::OnceLock<Option<Facts>>,
}

impl Sealed {
    pub(crate) fn facts(&self) -> Option<&Facts> {
        self.facts.get_or_init(|| Facts::unseal(&self.text, &self.artifact, self.len)).as_ref()
    }
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
    /// The existing files its elaboration read, which the lookup found unchanged.
    pub(crate) reads: Vec<PathBuf>,
    /// The absent paths its elaboration probed (`ENOENT`), which the lookup found still absent.
    pub(crate) missing_reads: Vec<PathBuf>,
    /// The stock `.trace`/`.olean*`/`.ir*` files a converted stand-in entry depends on (empty for source builds).
    pub(crate) stock_files: Vec<PathBuf>,
    /// Whether the module's artifact or messages contain its checkout's path (scoped per source path).
    pub(crate) path_dependent: bool,
    /// Whether the entry depends on an absolute file outside the workspace/package tree (e.g. a toolchain binary):
    /// reusable across worktrees on the same machine, omitted from portable release dependency packs.
    pub(crate) has_external_abs: bool,
    /// Cached stand-in origin flag (`Origin::StandIn`) when recorded in the index entry, avoiding per-hit artifact opens.
    pub(crate) stand_in: Option<bool>,
    pub(crate) sealed: Option<std::sync::Arc<Sealed>>,
    /// Whether elaboration dynamically imported modules (`Lean.importModules`) outside `import_trace`:
    /// exact-key lookup must not reuse this entry over a baseline-substituted import (`on_baseline_override`).
    pub(crate) no_interface: bool,
    /// Cached per-level interface digests (`pub`, `meta`, `all`) when recorded by the producer.
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
}

impl Entry {
    /// What the entry says of its artifact, if that is sealed for it.
    pub(crate) fn facts(&self) -> Option<&Facts> {
        self.sealed.as_ref()?.facts()
    }
}

enum StandInLookup {
    Hit(Entry),
    OtherArtifact,
    Miss,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        UserCache::open_in(crate::elab::lean_meta::cache_dir(), crate::elab::lean_meta::cache_base_dir())
    }

    /// The user's cache for lookups that leave nothing in it, not even a directory, and say nothing.
    pub(crate) fn to_look() -> UserCache {
        UserCache::at(crate::elab::lean_meta::cache_dir(), crate::elab::lean_meta::cache_base_dir(), false)
    }

    /// The cache in `root`, its entries looked up in `base` instead when a run caches apart from its read-only home cache.
    pub(crate) fn open_in(root: PathBuf, base: Option<PathBuf>) -> UserCache {
        let cache = UserCache::at(root, base, true);
        for dir in [&cache.store, &cache.index, &cache.modules] {
            if output::skip_cache_writes() { break; }
            if let Err(e) = std::fs::create_dir_all(dir) { output::cache_failure(dir, e); }
        }
        cache
    }

    fn at(root: PathBuf, base: Option<PathBuf>, keeps_stamps: bool) -> UserCache {
        let (store, index, modules, stamps_dir) = (root.join("artifacts"), root.join("index"), root.join("modules"), root.join("file-stamps"));
        // A run that caches in its workspace finds entries in the read-only home cache alone, and keeps no file stamps:
        // what it records lands in its own cache, which the project could have written, and is never looked up.
        let stamps_dir = base.is_none().then_some(stamps_dir);
        let read = base.unwrap_or(root);
        UserCache {
            read_store: read.join("artifacts"),
            read_index: read.join("index"),
            read_modules: read.join("modules"),
            store,
            index,
            modules,
            stamps_dir,
            keeps_stamps,
            file_stamps: RwLock::new(None),
            staged: None,
            headers: None,
            lean_file: None,
            bypass_lean_file: false,
            set: Mutex::new(None),
        }
    }

    /// Look modules up over the dependency set in `dir` from here on: an entry whose elaboration imported dependency
    /// modules by `Lean.importModules` is found only over a set with the same artifacts of them, and never without a set.
    pub(crate) fn over(&self, dir: &Path) {
        let mut set = self.set.lock().expect("lookup set lock");
        if set.as_ref().is_none_or(|s| s.dir != dir) {
            *set = Some(LookupSet { dir: dir.to_owned(), artifacts: None });
        }
    }

    /// Whether the set the lookups are over has each of `imported`, a module and its artifact's hash.
    fn set_has(&self, imported: &[(String, String)]) -> bool {
        if imported.is_empty() { return true; }
        let mut set = self.set.lock().expect("lookup set lock");
        let Some(LookupSet { dir, artifacts }) = set.as_mut() else { return false };
        let artifacts = artifacts.get_or_insert_with(|| {
            std::fs::read_to_string(dir.join("modules.txt")).unwrap_or_default().lines()
                .filter_map(|line| line.rsplit_once(' ')).map(|(m, hash)| (m.to_owned(), hash.to_owned())).collect()
        });
        imported.iter().all(|(m, hash)| artifacts.get(m) == Some(hash))
    }

    /// The cache for a command by which `lean` checks the source `file`, which stock elaborates each time: that file's result is
    /// one of the cache only when an elaboration would see what the entry's saw. That is, everything it read is unchanged, its
    /// linters' reads too, it touched nothing the cache cannot check ([`FileReads`]), and it is at the entry's path if
    /// that was observed. Nor is it stock's.
    pub(crate) fn for_lean_file(mut self, file: Option<&Path>) -> UserCache {
        self.lean_file = file.map(normalize_source);
        self
    }

    /// Force cache lookups for [`UserCache::lean_file`] to miss while keeping normal caching for its imports
    /// (used when `--load-dynlib` is passed for the checked file).
    pub(crate) fn bypass_lean_file(mut self, bypass: bool) -> UserCache {
        self.bypass_lean_file = bypass;
        self
    }

    /// The user's cache with `staged`, the index entries of a downloaded archive not yet admitted, read where its own
    /// index has none: what a lookup of the archive's package's modules finds once it is admitted, from which `leap cache
    /// get` computes the keys it admits. It keeps no file stamps.
    pub(crate) fn with_staged(staged: PathBuf) -> UserCache {
        let mut cache = UserCache::open();
        cache.stamps_dir = None;
        cache.staged = Some(staged);
        cache
    }

    /// [`UserCache::with_staged`] with entries of artifacts of which only the headers are here, in the directory `headers`: what a lookup finds
    /// tells which artifacts a set's modules have, not that they are here.
    pub(crate) fn with_headers(staged: PathBuf, headers: PathBuf) -> UserCache {
        let mut cache = UserCache::with_staged(staged);
        cache.headers = Some(headers);
        cache
    }

    /// Preload the workspace's settled file-stamp cache before a parallel lookup batch.
    pub(crate) fn preload_stamps(&self, canon_ws: &Path) {
        if let Some(dir) = &self.stamps_dir
            && let Ok(guard) = self.file_stamps.read()
            && guard.is_none()
        {
            drop(guard);
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, canon_ws));
            }
        }
    }

    /// Persist any newly verified settled stamps and drop the in-memory stamp table (e.g. before `fork()`).
    pub(crate) fn flush_and_release_stamps(&self) {
        let store = self.file_stamps.write().ok().and_then(|mut w| w.take());
        if let Some(store) = store.filter(|_| self.keeps_stamps) {
            store.flush();
        }
    }

    /// Whether the workspace file-stamp table is currently loaded in memory.
    pub(crate) fn stamps_loaded(&self) -> bool {
        self.file_stamps.read().is_ok_and(|g| g.is_some())
    }

    /// Cheap check whether the cache's index directory has at least one entry.
    pub(crate) fn has_index_entries(&self) -> bool {
        std::fs::read_dir(&self.read_index).ok().and_then(|mut it| it.next()).is_some()
    }

    fn digest_for_file(&self, path: &Path, of: DigestOf, canon_ws: Option<&Path>) -> Option<Hash> {
        if let (Some(dir), Some(ws)) = (&self.stamps_dir, canon_ws) {
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.digest_for_file(path, of);
            }
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, ws));
            }
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.digest_for_file(path, of);
            }
        }
        std::fs::metadata(path).ok().filter(|m| m.is_file())?;
        of.read(path)
    }

    fn verify_blake3_hash(&self, path: &Path, expected: &Hash, canon_ws: Option<&Path>) -> bool {
        self.digest_for_file(path, DigestOf::File, canon_ws).is_some_and(|actual| actual == *expected)
    }

    fn verify_blake3(&self, path: &Path, expected_hex: &str, canon_ws: Option<&Path>) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.verify_blake3_hash(path, &expected, canon_ws)
    }

    /// Compute a module's key from `path`, reusing the workspace's settled `(lstat, stat) -> blake3`
    /// file-stamp store when `stamps_dir` is active so unchanged `.lean` files avoid `open`/`read`/BLAKE3
    /// on repeat builds while sharing one per-path digest entry across binaries, toolchains, and settings.
    pub(crate) fn module_key_for_file(
        &self,
        path: &Path,
        base: &Hash,
        module: &str,
        settings: &str,
        native_key: Option<&str>,
        canon_ws: &Path,
    ) -> Option<Hash> {
        let source_digest = self.digest_for_file(path, DigestOf::Source, Some(canon_ws))?;
        Some(Self::module_key_with_natives_from_digest(base, module, &source_digest, settings, native_key))
    }

    /// The digest of the file `path` of the source, and [`Self::module_key_for_file`] of it.
    pub(crate) fn source_and_module_key(path: &Path, base: &Hash, module: &str, settings: &str, native_key: Option<&str>) -> Option<(Hash, Hash)> {
        // Both of the same bytes: the file may change at any time.
        let bytes = std::fs::read(path).ok()?;
        Some((*blake3::hash(&bytes).as_bytes(), Self::module_key_with_natives(base, module, &bytes, settings, native_key)))
    }

    /// The module key of module `module`, built over the toolchain's set `base` (its identity), with source `source` and
    /// Lake settings `settings`.
    pub(crate) fn module_key(base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        Self::module_key_of(env!("LEAP_BUILD_ID"), base, module, source, settings)
    }

    /// Like [`UserCache::module_key`], folding in `native_key` when the module belongs to or transitively imports a
    /// library with native link inputs. When `native_key` is `None` (pure-Lean modules), returns the exact same hash
    /// as [`UserCache::module_key`].
    pub(crate) fn module_key_with_natives(
        base: &Hash,
        module: &str,
        source: &[u8],
        settings: &str,
        native_key: Option<&str>,
    ) -> Hash {
        let source_digest = source_digest(source);
        Self::module_key_with_natives_from_digest(base, module, &source_digest, settings, native_key)
    }

    pub(crate) fn module_key_with_natives_from_digest(
        base: &Hash,
        module: &str,
        source_digest: &Hash,
        settings: &str,
        native_key: Option<&str>,
    ) -> Hash {
        let mk = Self::module_key_of_digest(env!("LEAP_BUILD_ID"), base, module, source_digest, settings);
        let Some(nk) = native_key else { return mk };
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: module+natives"));
        let mut h = H.clone();
        h.update(&mk);
        h.update(&(nk.len() as u64).to_le_bytes());
        h.update(nk.as_bytes());
        *h.finalize().as_bytes()
    }

    /// [`UserCache::module_key`] as the binary of build identity `build` computes it.
    fn module_key_of(build: &str, base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        let source_digest = source_digest(source);
        Self::module_key_of_digest(build, base, module, &source_digest, settings)
    }

    fn module_key_of_digest(build: &str, base: &Hash, module: &str, source_digest: &Hash, settings: &str) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v5: module"));
        let mut h = H.clone();
        h.update(build.as_bytes());
        h.update(base);
        let lean_version = lean_rt::patches::active().version;
        for part in [lean_version.as_bytes(), module.as_bytes(), source_digest.as_slice(), settings.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        *h.finalize().as_bytes()
    }

    /// The key of the module of module key `module` with direct imports' artifacts `imports`.
    pub(crate) fn key(module: &Hash, imports: &[Hash]) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3"));
        let mut h = H.clone();
        h.update(module);
        for import in imports {
            h.update(import);
        }
        *h.finalize().as_bytes()
    }

    /// The interface-keyed cache key of the module of module key `module`, module-system flag `is_module`, and
    /// visibility-projected `import_trace` (`build::interface::compute_import_and_trans`).
    pub(crate) fn interface_key(module: &Hash, is_module: bool, import_trace: &Hash) -> Hash {
        static H: std::sync::LazyLock<blake3::Hasher> =
            std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: iface"));
        let mut h = H.clone();
        h.update(module);
        h.update(&[u8::from(is_module)]);
        h.update(import_trace);
        *h.finalize().as_bytes()
    }

    /// Whether the cache has an entry under a key of module key `module`.
    pub(crate) fn has_module(&self, module: &Hash) -> bool {
        self.read_modules.join(crate::artifact::hex(module)).exists()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.read_store
    }

    /// Look up `key` for `source` in `workspace`: prefers Leap's own source-built entry (portable or
    /// source-path-scoped), and when `!leap_only` falls back to a workspace-, source-, and stock-file-scoped
    /// `.olean` conversion (`Origin::StandIn`) so unknown stock provenance never leaks across checkouts, distinct
    /// lexical symlinks, or rebuilt `.olean`s, while preserving same-checkout warm hits and `--no-olean` independence.
    #[cfg(test)]
    pub(crate) fn lookup_in(&self, key: &Hash, source: &Path, workspace: &Path, leap_only: bool) -> Option<Entry> {
        self.lookup_in_prefer(key, source, workspace, leap_only, None, None, None)
    }

    /// Like [`UserCache::lookup_in`], additionally preserving `preferred_stand_in` when `!leap_only` and this
    /// workspace's stand-in slot still holds that exact validated artifact (preventing a later source build in
    /// another workspace from invalidating a warm mixed workspace's downstream dependents). `inputs` are the current extra
    /// inputs of the module's library ([`super::plan::NativeKey::inputs`]), which the entry must be of, leap's own build
    /// or a conversion of stock's; without them, as in a command that runs no job of Lake's, any will do. `archive` is the one that
    /// the workspace takes the module's package from ([`published_key`]): none for a module of the project's, or of a package without one.
    pub(crate) fn lookup_in_prefer(
        &self,
        key: &Hash,
        source: &Path,
        workspace: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
        inputs: Option<&str>,
        archive: Option<&Hash>,
    ) -> Option<Entry> {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        if self.bypass_lean_file && self.is_lean_file(&norm_src) {
            return None;
        }
        let real_src = canonical_path(&norm_src);
        self.lookup_in_precomputed(key, &norm_src, &real_src, &canon_ws, leap_only, preferred_stand_in, inputs, archive)
    }

    /// Like [`UserCache::lookup_in_prefer`], reusing already-normalized/canonicalized workspace and source paths.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lookup_in_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
        inputs: Option<&str>,
        archive: Option<&Hash>,
    ) -> Option<Entry> {
        if self.bypass_lean_file && self.is_lean_file(norm_src) {
            return None;
        }
        let mut stand_in_checked = false;
        if !leap_only
            && let Some(pref) = preferred_stand_in
        {
            match self.lookup_stand_in_precomputed(key, norm_src, real_src, canon_ws, Some(pref), inputs) {
                StandInLookup::Hit(entry) => return Some(entry),
                StandInLookup::Miss => stand_in_checked = true,
                StandInLookup::OtherArtifact => {}
            }
        }
        for (key, as_published) in self.entry_keys(key, norm_src, archive) {
            if let Some(cand) = self.read_built_candidate(&key, norm_src, Some(real_src), inputs, self.is_lean_file(norm_src), as_published)
                && let Some(entry) = self.validate_candidate_ref(&cand, canon_ws)
                && (!leap_only || leap_built(self, &entry))
            {
                return Some(entry);
            }
        }
        if leap_only || stand_in_checked {
            return None;
        }
        match self.lookup_stand_in_precomputed(key, norm_src, real_src, canon_ws, None, inputs) {
            StandInLookup::Hit(entry) => Some(entry),
            StandInLookup::Miss | StandInLookup::OtherArtifact => None,
        }
    }

    fn lookup_stand_in_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        expected_artifact: Option<&Hash>,
        inputs: Option<&str>,
    ) -> StandInLookup {
        let Some(cand) = self.read_stand_in_candidate(key, norm_src, real_src, canon_ws, inputs) else {
            return StandInLookup::Miss;
        };
        if let Some(expected) = expected_artifact
            && cand.artifact != *expected
        {
            return StandInLookup::OtherArtifact;
        }
        match self.validate_candidate_ref(&cand, canon_ws) {
            Some(entry) => StandInLookup::Hit(entry),
            None => StandInLookup::Miss,
        }
    }

    /// Phase 1 of batch lookup: read index metadata and check artifact presence/scoping without hashing
    /// `stock_files` or `reads`, so callers can resolve topological artifact keys before validating files in parallel.
    /// When `!leap_only` and `preferred_stand_in` matches this workspace's stand-in slot, returns that candidate first;
    /// if it later fails Phase 2 validation (e.g. modified `.olean`), callers fall back to
    /// [`UserCache::lookup_in_precomputed`] which falls through to any valid source-built entry at `key`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn read_candidate(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
        preferred_stand_in: Option<&Hash>,
        inputs: Option<&str>,
        archive: Option<&Hash>,
    ) -> Option<CandidateEntry> {
        if self.bypass_lean_file && self.is_lean_file(norm_src) {
            return None;
        }
        let mut other_stand_in = None;
        let mut stand_in_checked = false;
        if !leap_only
            && let Some(pref) = preferred_stand_in
        {
            stand_in_checked = true;
            if let Some(cand) = self.read_stand_in_candidate(key, norm_src, real_src, canon_ws, inputs) {
                if cand.artifact == *pref {
                    return Some(cand);
                }
                other_stand_in = Some(cand);
            }
        }
        let strict = self.is_lean_file(norm_src);
        let read = |key: &Hash, as_published: bool| -> Option<CandidateEntry> {
            let cand = self.read_built_candidate(key, norm_src, Some(real_src), inputs, strict, as_published)?;
            let is_leap_built = || cand.sealed.as_ref().and_then(|sealed| sealed.facts()).map_or_else(|| leap_built_artifact(self, &cand.artifact), |facts| facts.leap_built);
            (!leap_only || is_leap_built()).then_some(cand)
        };
        for (key, as_published) in self.entry_keys(key, norm_src, archive) {
            // The module's own entry counts where a file of its package is another than the published one's, which most need no look at a file for.
            if let Some(cand) = read(&key, as_published)
                && (!as_published || !cand.has_conditions() || self.validate_candidate_ref(&cand, canon_ws).is_some()) { return Some(cand); }
        }
        if leap_only {
            return None;
        }
        if other_stand_in.is_some() {
            return other_stand_in;
        }
        if stand_in_checked {
            return None;
        }
        self.read_stand_in_candidate(key, norm_src, real_src, canon_ws, inputs)
    }

    fn read_stand_in_candidate(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        inputs: Option<&str>,
    ) -> Option<CandidateEntry> {
        let skey = stand_in_key(key, canon_ws, norm_src, real_src);
        let (path, mut entry) = self.read_index_typed(&skey)?;
        if entry.workspace.as_str() != Some(canon_ws.to_string_lossy().as_ref()) {
            return None;
        }
        let stock_files_raw = entry.stock_files.take()?;
        if stock_files_raw.is_empty() {
            return None;
        }
        let mut stock_files = Vec::with_capacity(stock_files_raw.len());
        for item in stock_files_raw {
            let RawStockItem::Pair(file, hash_hex) = item else { return None };
            let hash = crate::artifact::of_hex(&hash_hex).ok()?;
            stock_files.push((file, hash));
        }
        if self.is_lean_file(norm_src) {
            return None;
        }
        self.parse_candidate(entry, &path, norm_src, Some((norm_src, real_src)), stock_files, true, true, inputs, false)
    }

    /// Look up a check-only standalone entry (`leap lean FILE`) under its dedicated workspace- and source-scoped key.
    /// Applies full strict validation (`set_has`, `inputs`, `reads`, `linter_reads`, `untracked`, `observed_path`,
    /// lexical + canonical source path, workspace) and never returns or requires an `.oleap` artifact.
    pub(crate) fn lookup_check_only(
        &self,
        key: &Hash,
        source: &Path,
        workspace: &Path,
        inputs: Option<&str>,
    ) -> Option<String> {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        if self.bypass_lean_file && self.is_lean_file(&norm_src) {
            return None;
        }
        let real_src = canonical_path(&norm_src);
        let ckey = check_only_key(key, &canon_ws, &norm_src, &real_src);
        let (_, entry) = self.read_index_typed(&ckey)?;
        if entry.check_only != Some(true) {
            return None;
        }
        if entry.workspace.as_str() != Some(canon_ws.to_string_lossy().as_ref())
            || entry.source_path.as_str() != Some(norm_src.to_string_lossy().as_ref())
            || entry.real_source_path.as_str() != Some(real_src.to_string_lossy().as_ref())
        {
            return None;
        }
        if !self.set_has(&entry.imported) {
            return None;
        }
        if entry.inputs.as_deref() != inputs {
            return None;
        }
        let at = |(named, real): &(String, String)| Path::new(named) == norm_src && Path::new(real) == real_src;
        if entry.untracked == Some(true) || entry.observed_path.as_ref().is_some_and(|p| !at(p)) {
            return None;
        }
        let mut reads = entry.reads?;
        reads.extend(entry.linter_reads.unwrap_or_default());
        self.validate_reads_typed(&reads, &norm_src, Some(&canon_ws), false)?;
        match entry.messages {
            RawOptString::Str(s) => Some(s),
            RawOptString::Missing | RawOptString::Other => None,
        }
    }

    /// Record a check-only standalone result (messages + strict observed inputs, no `.oleap` artifact) under its
    /// dedicated workspace- and source-scoped key, leaving normal `index/<key>` and `modules/<module>` untouched so
    /// `leap build`, importers, `--run`, and exact/interface lookups never consume it.
    pub(super) fn record_check_only(
        &self,
        key: &Hash,
        messages: &str,
        observed: &Observed<'_>,
        source: &Path,
        workspace: &Path,
        module_name: Option<&str>,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let canon_ws = canonical_path(workspace);
        let roots = {
            let mod_root = module_name.and_then(|n| module_source_root(&norm_src, n));
            let canon_mod_root = mod_root.as_ref().map(|r| canonical_path(r));
            [Some(normalize_source(workspace)), mod_root, canon_mod_root].into_iter().flatten().collect::<Vec<_>>()
        };
        let (reads, linter_reads, untracked) = recorded_reads(observed.files, &norm_src, &canon_ws, &roots);
        let mut entry = serde_json::json!({
            "check_only": true,
            "messages": messages,
            "reads": reads,
            "workspace": canon_ws.to_string_lossy(),
            "source_path": norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
        });
        if !linter_reads.is_empty() { entry["linter_reads"] = linter_reads.into(); }
        if untracked { entry["untracked"] = true.into(); }
        if observed.files.path_observed {
            entry["observed_path"] = serde_json::json!([norm_src.to_string_lossy(), real_src.to_string_lossy()]);
        }
        if let Some(inputs) = observed.inputs { entry["inputs"] = inputs.into(); }
        if let Some(imported) = observed.imported {
            entry["no_interface"] = true.into();
            if !imported.is_empty() {
                entry["imported"] = imported.iter().map(|(m, hash)| serde_json::json!([m, crate::artifact::hex(hash)])).collect();
            }
        }
        self.write_index(&check_only_key(key, &canon_ws, &norm_src, &real_src), &entry);
        !output::skip_cache_writes()
    }

    /// Whether `norm_src` is the file that `lean` checks ([`UserCache::for_lean_file`]).
    fn is_lean_file(&self, norm_src: &Path) -> bool {
        self.lean_file.as_deref() == Some(norm_src)
    }

    /// Phase 2 of batch lookup: validate `stock_files`, `reads`, and `missing_reads` of a [`CandidateEntry`].
    pub(crate) fn validate_candidate_ref(&self, cand: &CandidateEntry, canon_ws: &Path) -> Option<Entry> {
        self.validate_candidate_ref_in(cand, Some(canon_ws))
    }

    fn validate_candidate_ref_in(&self, cand: &CandidateEntry, canon_ws: Option<&Path>) -> Option<Entry> {
        let mut stock_files = Vec::with_capacity(cand.stock_files.len());
        for (file, hash) in &cand.stock_files {
            // Verify the recorded current path directly (without canonicalizing away symlinks) so retargeting a
            // symlink invalidates even if the old target file still exists on disk.
            if !self.verify_blake3_hash(Path::new(file), hash, canon_ws) {
                return None;
            }
            stock_files.push(PathBuf::from(file));
        }
        let (reads, missing_reads, has_external_abs) =
            self.validate_reads_typed(&cand.reads, &cand.norm_src, canon_ws, cand.as_published)?;
        Some(Entry {
            artifact: cand.artifact,
            messages: cand.messages.clone(),
            reads,
            missing_reads,
            stock_files,
            path_dependent: cand.path_dependent,
            has_external_abs,
            stand_in: cand.stand_in,
            sealed: cand.sealed.clone(),
            no_interface: cand.no_interface,
            self_digests: cand.self_digests,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_candidate(
        &self,
        entry: RawIndexEntry,
        path: &Path,
        source: &Path,
        expected_source_path: Option<(&Path, &Path)>,
        stock_files: Vec<(String, Hash)>,
        path_dependent: bool,
        from_stand_in: bool,
        inputs: Option<&str>,
        strict: bool,
    ) -> Option<CandidateEntry> {
        if let Some((norm_src, real_src)) = expected_source_path {
            if entry.source_path.as_str() != Some(norm_src.to_string_lossy().as_ref()) {
                return None;
            }
            if entry.real_source_path.as_str() != Some(real_src.to_string_lossy().as_ref()) {
                return None;
            }
        } else if entry.source_path.is_present()
            || entry.real_source_path.is_present()
            || entry.workspace.is_present()
        {
            return None;
        }
        if !self.set_has(&entry.imported) {
            return None;
        }
        if inputs.is_some() && entry.inputs.as_deref() != inputs {
            return None;
        }
        if strict {
            let at = |(named, real): &(String, String)| Path::new(named) == source && Path::new(real) == canonical_path(source);
            if entry.untracked == Some(true) || entry.observed_path.as_ref().is_some_and(|p| !at(p)) {
                return None;
            }
        }
        let artifact = crate::artifact::of_hex(entry.artifact.as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let stored = crate::artifact::path(&self.read_store, &artifact);
        let file = regular_file(&stored).or_else(|| regular_file(&self.headers.as_ref()?.join(crate::artifact::hex(&artifact))))?;
        if crate::build::partial::evicted(&artifact, &stored) {
            return None;
        }
        let sealed = match entry.facts {
            RawOptString::Str(text) => Some(std::sync::Arc::new(Sealed { text, artifact, len: file.len(), facts: Default::default() })),
            RawOptString::Missing | RawOptString::Other => None,
        };
        let mut reads = entry.reads.expect("an index entry's reads");
        if strict { reads.extend(entry.linter_reads.unwrap_or_default()); }
        let messages = match entry.messages {
            RawOptString::Str(s) => s,
            RawOptString::Missing | RawOptString::Other => panic!("an index entry's messages"),
        };
        let self_digests = entry.self_digests;
        let stand_in = if from_stand_in {
            Some(true)
        } else {
            entry.stand_in
        };
        Some(CandidateEntry {
            artifact,
            messages,
            reads,
            stock_files,
            norm_src: source.to_path_buf(),
            path_dependent,
            from_stand_in,
            no_interface: entry.no_interface == Some(true),
            stand_in,
            sealed,
            self_digests,
            as_published: false,
        })
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged: those its entry
    /// names relative to the directory of the module's source `source`, as [`UserCache::record`] keeps them, so that an
    /// entry another machine's build made serves a checkout of the same package anywhere. When the module's artifact or
    /// messages contain its checkout's path, lookup redirects to the entry scoped to both `source`'s lexical path (matching Lake's
    /// `mod.leanFile`) and its canonical target (so symlink retargeting with identical bytes still invalidates).
    #[cfg(test)]
    pub(crate) fn lookup(&self, key: &Hash, source: &Path) -> Option<Entry> {
        let norm_src = normalize_source(source);
        if self.bypass_lean_file && self.is_lean_file(&norm_src) {
            return None;
        }
        self.lookup_with_workspace_precomputed(key, &norm_src, None, None, None, self.is_lean_file(&norm_src))
    }

    fn lookup_with_workspace_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: Option<&Path>,
        canon_ws: Option<&Path>,
        inputs: Option<&str>,
        strict: bool,
    ) -> Option<Entry> {
        self.validate_candidate_ref_in(&self.read_built_candidate(key, norm_src, real_src, inputs, strict, false)?, canon_ws)
    }

    /// The keys of the entries that may be of the module of source `norm_src`, whose key is `key`, in the order in which they are taken, and whether
    /// each is taken as it was published: the one of `archive`, which the workspace takes the module's package from ([`published_key`]).
    fn entry_keys<'a>(&self, key: &'a Hash, norm_src: &Path, archive: Option<&'a Hash>) -> impl Iterator<Item = (Hash, bool)> + use<'a> {
        // The file that `lean` checks is elaborated as it would be now.
        let archive = archive.filter(|_| !self.is_lean_file(norm_src));
        archive.map(|archive| (published_key(key, archive), true)).into_iter().chain([(*key, false)])
    }

    /// The entry of `key` itself, its files not looked at: of a build of leap's, or of a conversion of stock's that is no workspace's own.
    fn read_built_candidate(&self, key: &Hash, norm_src: &Path, real_src: Option<&Path>, inputs: Option<&str>, strict: bool, as_published: bool) -> Option<CandidateEntry> {
        let (path, entry) = self.read_index_typed(key)?;
        let cand = if entry.path_dependent == Some(true) {
            let owned_real;
            let real_src = match real_src {
                Some(r) => r,
                None => {
                    owned_real = canonical_path(norm_src);
                    &owned_real
                }
            };
            let path_key = key_for_path(key, norm_src, real_src);
            let (scoped_path, scoped_entry) = self.read_index_typed(&path_key)?;
            self.parse_candidate(scoped_entry, &scoped_path, norm_src, Some((norm_src, real_src)), Vec::new(), true, false, inputs, strict)?
        } else {
            self.parse_candidate(entry, &path, norm_src, None, Vec::new(), false, false, inputs, strict)?
        };
        Some(CandidateEntry { as_published, ..cand })
    }

    fn read_index_text(&self, key: &Hash) -> Option<(PathBuf, String)> {
        let name = crate::artifact::hex(key);
        let local = self.read_index.join(&name);
        // An archive's staged entry is read where the cache has none.
        let path = match self.staged.as_ref().map(|dir| dir.join(&name)) {
            Some(staged) if !local.exists() && staged.exists() => staged,
            _ => local,
        };
        match std::fs::read_to_string(&path) {
            Ok(text) => Some((path, text)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => panic!("{}: {e}", path.display()),
        }
    }

    fn read_index(&self, key: &Hash) -> Option<(PathBuf, serde_json::Value)> {
        let (path, text) = self.read_index_text(key)?;
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    fn read_index_typed(&self, key: &Hash) -> Option<(PathBuf, RawIndexEntry)> {
        let (path, text) = self.read_index_text(key)?;
        let entry: RawIndexEntry = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    /// The files of the rows `reads_raw` that the module of source `source` read, which are there, and those that were not there, as they still are: none
    /// when one is another now. With `as_published`, for an entry that is taken as its publisher built it ([`published_key`]), a file by a path
    /// from the directory of whoever builds is no matter.
    fn validate_reads_typed(
        &self,
        reads_raw: &[RawReadItem],
        source: &Path,
        canon_ws: Option<&Path>,
        as_published: bool,
    ) -> Option<(Vec<PathBuf>, Vec<PathBuf>, bool)> {
        let mut reads = Vec::new();
        let mut missing_reads = Vec::new();
        let mut has_external_abs = false;
        for item in reads_raw {
            let RawReadItem::Obj(entry) = item else { return None };
            let kind = entry.kind.as_deref()?;
            let raw_path = entry.path.as_deref()?;
            if raw_path.is_empty() {
                return None;
            }
            let hash = match &entry.hash {
                RawReadHash::Str(s) => Some(s.as_str()),
                RawReadHash::Null => None,
                RawReadHash::Missing | RawReadHash::Invalid => return None,
            };
            let file = read_path(kind, raw_path, source, canon_ws)?;
            if as_published && kind == "cwd" { continue; }
            has_external_abs |= kind == "external_abs";
            let is_as_read = match hash {
                Some(hash) => self.verify_blake3(&file, hash, canon_ws),
                None => std::fs::metadata(&file).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound),
            };
            if !is_as_read { return None; }
            if hash.is_some() { reads.push(file) } else { missing_reads.push(file) }
        }
        Some((reads, missing_reads, has_external_abs))
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        let (source, target) = (crate::artifact::path(&self.read_store, artifact), crate::artifact::path(build, artifact));
        let Err(e) = link(&source, &target) else { return };
        // A copy, across filesystems, reads the artifact: one that cannot be read is made again.
        if let Err(unreadable) = std::fs::File::open(&source) {
            let unreadable = leap_sys::mmap::unless_limit(unreadable);
            super::partial::refused(artifact, None, &format!("{}: {unreadable}", source.display()));
        }
        output::fatal(format_args!("fetch artifact into {}", target.display()), e)
    }

    /// [`UserCache::record_module`] of a module whose elaboration read `reads`, under its key alone.
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        reads: &[ObservedRead],
        source: &Path,
        workspace: &Path,
        build: &Path,
        path_dependent: bool,
    ) -> bool {
        let files = FileReads { files: reads.to_vec(), ..Default::default() };
        let observed = Observed { files: &files, inputs: None, imported: None, path_dependent };
        self.record_module(module, key, None, None, artifact, messages, &observed, source, workspace, None, build)
    }

    /// [`UserCache::record_module`] of a module whose elaboration read `reads`.
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_with_interface(&self, module: &Hash, key: &Hash, iface_key: Option<&Hash>, self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash, messages: &str, reads: &[ObservedRead], source: &Path, workspace: &Path, module_name: Option<&str>, build: &Path) -> bool
    {
        let files = FileReads { files: reads.to_vec(), ..Default::default() };
        let observed = Observed { files: &files, inputs: None, imported: None, path_dependent: false };
        self.record_module(module, key, iface_key, self_digests, artifact, messages, &observed, source, workspace, module_name, build)
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, a key of module key `module`, with the
    /// module's messages `messages` and what its elaboration observed. With `iface_key` also under that key, storing
    /// `self_digests`, so that downstream `module` builds can reuse the artifact across private edits to its imports.
    /// A read file in the module's workspace or package is recorded relative to the module or the workspace, so that a
    /// lookup in another checkout checks its own. When the artifact or the messages contain the checkout's path, the entry
    /// is stored under a key scoped to both the lexical source path and its canonical target, with a redirect marker at `key`.
    /// When elaboration dynamically imported modules (`Lean.importModules`) outside `import_trace`, the entry isn't
    /// published under `iface_key`; it holds the dependency modules among them that are not in the module's own import
    /// closure, with their artifacts, over which alone the entry is found ([`UserCache::over`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_module(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        observed: &Observed<'_>,
        source: &Path,
        workspace: &Path,
        module_name: Option<&str>,
        build: &Path,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        let norm_src = normalize_source(source);
        let canon_ws = canonical_path(workspace);
        // `lean FILE` elaborated a file whose entry it could not take: builds go on taking it.
        if self.is_lean_file(&norm_src)
            && self.lookup_with_workspace_precomputed(key, &norm_src, None, Some(&canon_ws), observed.inputs, false).is_some()
        {
            return true;
        }
        let roots = {
            let mod_root = module_name.and_then(|n| module_source_root(&norm_src, n));
            let canon_mod_root = mod_root.as_ref().map(|r| canonical_path(r));
            [Some(normalize_source(workspace)), mod_root, canon_mod_root].into_iter().flatten().collect::<Vec<_>>()
        };
        let (reads, linter_reads, untracked) = recorded_reads(observed.files, &norm_src, &canon_ws, &roots);
        let target = crate::artifact::path(&self.store, artifact);
        if let Err(e) = link(&crate::artifact::path(build, artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        let mut entry = serde_json::json!({"messages": messages, "reads": reads});
        Facts::name(&mut entry, &self.store, artifact);
        if !linter_reads.is_empty() { entry["linter_reads"] = linter_reads.into(); }
        if untracked { entry["untracked"] = true.into(); }
        if observed.files.path_observed {
            entry["observed_path"] = serde_json::json!([norm_src.to_string_lossy(), canonical_path(&norm_src).to_string_lossy()]);
        }
        if let Some(inputs) = observed.inputs { entry["inputs"] = inputs.into(); }
        if let Some(imported) = observed.imported {
            entry["no_interface"] = true.into();
            if !imported.is_empty() {
                entry["imported"] = imported.iter().map(|(m, hash)| serde_json::json!([m, crate::artifact::hex(hash)])).collect();
            }
        }
        if let Some(d) = self_digests {
            entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        for k in std::iter::once(key).chain(iface_key.filter(|_| observed.imported.is_none())) {
            if observed.path_dependent {
                self.write_scoped(k, entry.clone(), &norm_src);
                self.write_index(k, &serde_json::json!({"path_dependent": true}));
            } else {
                self.write_index(k, &entry);
            }
        }
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    /// Write `entry` under `key` scoped to the source path `norm_src`.
    fn write_scoped(&self, key: &Hash, mut entry: serde_json::Value, norm_src: &Path) {
        let real_src = canonical_path(norm_src);
        entry["source_path"] = serde_json::Value::from(norm_src.to_string_lossy());
        entry["real_source_path"] = serde_json::Value::from(real_src.to_string_lossy());
        self.write_index(&key_for_path(key, norm_src, &real_src), &entry);
    }

    /// Record a converted stock `.olean` (`Origin::StandIn`) under a workspace- and source-scoped key bound to the
    /// exact `(current_path, blake3)` pairs consumed during conversion (`stock_files`), leaving `index/<key>` untouched
    /// so portable source builds and `--no-olean` remain independent and unknown stock provenance never crosses
    /// checkouts. Fails closed (declines to publish) if `stock_files` is empty or if any current path on disk no longer
    /// matches the consumed hash (e.g. concurrent Lake replacement or symlink retargeting).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_stand_in(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        self.record_stand_in_with_interface(module, key, None, None, artifact, messages, None, source, workspace, stock_files, build)
    }

    /// Like [`UserCache::record_stand_in`], additionally publishing under `iface_key` and storing `self_digests`, for
    /// a module whose library has the extra inputs `inputs` ([`super::plan::NativeKey::inputs`]).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in_with_interface(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        inputs: Option<&str>,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        if stock_files.is_empty() {
            return false;
        }
        let canon_ws = canonical_path(workspace);
        let mut hashed = Vec::with_capacity(stock_files.len());
        for (file, consumed_hash) in stock_files {
            let current = if file.is_absolute() { file.clone() } else { canon_ws.join(file) };
            let Ok(bytes) = std::fs::read(&current) else { return false };
            if blake3::hash(&bytes).as_bytes() != consumed_hash {
                return false;
            }
            hashed.push([current.to_string_lossy().into_owned(), crate::artifact::hex(consumed_hash)]);
        }
        let target = crate::artifact::path(&self.store, artifact);
        if let Err(e) = link(&crate::artifact::path(build, artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let mut entry = serde_json::json!({
            "artifact": crate::artifact::hex(artifact),
            "messages": messages,
            "reads": [],
            "workspace": canon_ws.to_string_lossy(),
            "source_path": norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
            "stock_files": hashed,
        });
        if let Some(inputs) = inputs { entry["inputs"] = inputs.into(); }
        if let Some(d) = self_digests {
            entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        self.write_index(&stand_in_key(key, &canon_ws, &norm_src, &real_src), &entry);
        if let Some(ik) = iface_key {
            self.write_index(&stand_in_key(ik, &canon_ws, &norm_src, &real_src), &entry);
        }
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    /// Record a kernel-repacked artifact (`new_artifact`, built from `old_artifact` after an interface-key hit at
    /// `iface_key`) under `exact_key` (and refresh `iface_key`), preserving all validated metadata (`messages`, `reads`,
    /// `stock_files`, scoping, `self_digests`) verbatim from the original index entry.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_repacked(
        &self,
        module: &Hash,
        exact_key: &Hash,
        iface_key: &Hash,
        old_artifact: &Hash,
        new_artifact: &Hash,
        source: &Path,
        workspace: &Path,
        build: &Path,
        leap_only: bool,
    ) -> bool {
        if output::skip_cache_writes() { return false; }
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let old_hex = crate::artifact::hex(old_artifact);

        // Locate the original index entry at `iface_key` (portable, path-dependent, or stand-in).
        enum Kind {
            Portable(serde_json::Value),
            PathScoped(serde_json::Value),
            StandIn(serde_json::Value),
        }
        let found = if let Some((_, entry)) = self.read_index(iface_key) {
            if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
                let pkey = key_for_path(iface_key, &norm_src, &real_src);
                self.read_index(&pkey)
                    .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                    .map(|(_, e)| Kind::PathScoped(e))
            } else if entry.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()) {
                Some(Kind::Portable(entry))
            } else {
                None
            }
        } else {
            None
        }
        .or_else(|| {
            if leap_only {
                return None;
            }
            let skey = stand_in_key(iface_key, &canon_ws, &norm_src, &real_src);
            self.read_index(&skey)
                .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                .map(|(_, e)| Kind::StandIn(e))
        });
        let Some(kind) = found else { return false };

        let target = crate::artifact::path(&self.store, new_artifact);
        if let Err(e) = link(&crate::artifact::path(build, new_artifact), &target) {
            output::cache_failure(&target, e);
            return false;
        }
        match kind {
            Kind::Portable(mut e) => {
                Facts::name(&mut e, &self.store, new_artifact);
                self.write_index(exact_key, &e);
                self.write_index(iface_key, &e);
            }
            Kind::PathScoped(mut e) => {
                Facts::name(&mut e, &self.store, new_artifact);
                self.write_index(&key_for_path(exact_key, &norm_src, &real_src), &e);
                self.write_index(exact_key, &serde_json::json!({"path_dependent": true}));
                self.write_index(&key_for_path(iface_key, &norm_src, &real_src), &e);
                self.write_index(iface_key, &serde_json::json!({"path_dependent": true}));
            }
            Kind::StandIn(mut e) => {
                Facts::name(&mut e, &self.store, new_artifact);
                self.write_index(&stand_in_key(exact_key, &canon_ws, &norm_src, &real_src), &e);
                self.write_index(&stand_in_key(iface_key, &canon_ws, &norm_src, &real_src), &e);
            }
        }
        self.touch_module_mark(module);
        !output::skip_cache_writes()
    }

    fn touch_module_mark(&self, module: &Hash) {
        if output::skip_cache_writes() { return; }
        let mark = self.modules.join(crate::artifact::hex(module));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&mark) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => output::cache_failure(&mark, e),
        }
    }

    fn write_index(&self, key: &Hash, entry: &serde_json::Value) {
        if output::skip_cache_writes() { return; }
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", leap_sys::fs::unique_name()));
        if let Err(e) = std::fs::write(&staging, entry.to_string()).and_then(|()| std::fs::rename(&staging, &path)) {
            let _ = std::fs::remove_file(&staging);
            output::cache_failure(&path, e);
        }
    }
}

/// The index entry's rows of the files that the elaboration of the module of source `norm_src` read and of those that only its
/// linters did ([`recorded_read`]), and whether anything it took from outside is untracked: also a read that no lookup could check.
///
/// Lean code gets the absolute path of a file in the checkout from the module's own place, or it is written out: then the
/// module reads that very file in every checkout. A source that spells out its checkout's path may do either, so the entry
/// has both files, with one hash. A linter's path is not the source's.
fn recorded_reads(files: &FileReads, norm_src: &Path, canon_ws: &Path, roots: &[PathBuf]) -> (Vec<serde_json::Value>, Vec<serde_json::Value>, bool) {
    // As the build decodes it. One that is gone could have had any path.
    let source = std::cell::LazyCell::new(|| std::fs::read(norm_src).ok().map(|bytes| super::driver::decode_lossy_utf8(&bytes)));
    let is_spelled_out = |read: &ObservedRead| {
        if read.source_relative || !read.raw.is_absolute() { return false; }
        let checkout = read.raw.ancestors().take_while(|dir| in_checkout(&normalize_source(dir), norm_src, canon_ws, roots)).last();
        checkout.is_some_and(|checkout| source.as_ref().is_none_or(|source| source.contains(&*checkout.to_string_lossy())))
    };
    let mut untracked = files.untracked;
    let mut recorded = |reads: &[ObservedRead], by_linters: bool| -> Vec<serde_json::Value> {
        let rows: Vec<_> = reads.iter().filter_map(|read| recorded_read(read, norm_src, canon_ws, roots).map(|row| (read, row))).collect();
        untracked |= rows.len() < reads.len();
        rows.into_iter().flat_map(|(read, row)| {
            let fixed = (!by_linters && is_spelled_out(read)).then(|| serde_json::json!({"kind": "external_abs", "path": normalize_source(&read.abs).to_string_lossy(), "hash": row["hash"]}));
            [Some(row), fixed].into_iter().flatten()
        }).collect()
    };
    let (reads, linter_reads) = (recorded(&files.files, false), recorded(&files.linter_files, true));
    (reads, linter_reads, untracked)
}

/// Whether `file` is in the workspace, in the module's directory or in one of `roots`.
fn in_checkout(file: &Path, norm_src: &Path, canon_ws: &Path, roots: &[PathBuf]) -> bool {
    file.starts_with(canon_ws) || file.starts_with(norm_src.parent().expect("a source's directory")) || roots.iter().any(|r| file.starts_with(r))
}

/// The index entry's row of the file `read` that the module of source `norm_src` in the workspace `canon_ws` read, with the
/// file's current hash: by its path from the workspace when it was read by a relative one, else from the module's directory when
/// it is in one of `roots` or the workspace. None when a lookup could not tell which file it is, or it cannot be hashed.
fn recorded_read(read: &ObservedRead, norm_src: &Path, canon_ws: &Path, roots: &[PathBuf]) -> Option<serde_json::Value> {
    if read.raw.as_os_str().is_empty() || !read.abs.is_absolute() {
        return None;
    }
    let dir = norm_src.parent().expect("a source's directory");
    let file = normalize_source(&read.abs);
    let (kind, stored_path) = if !read.raw.is_absolute() {
        // After a change of the current directory, by its path from the workspace.
        let raw_at = normalize_source(&canon_ws.join(&read.raw));
        ("cwd", if raw_at == file { read.raw.clone() } else { file.strip_prefix(canon_ws).ok()?.to_owned() })
    } else if !read.source_relative && !in_checkout(&file, norm_src, canon_ws, roots) {
        // Outside the workspace and the package (e.g. the toolchain's `cadical`): the same file for every checkout on this
        // machine, omitted from packs.
        ("external_abs", file.clone())
    } else {
        let rel = relative(dir, &file);
        let up = leading_parents(&rel);
        if normalize_source(&read.raw) != file || rel.as_os_str().is_empty() || rel.is_absolute() || (up > 0 && !no_symlink_ancestors(dir, up)) {
            return None;
        }
        (if up == 0 { "source_rel" } else { "parent_rel" }, rel)
    };
    let hash = match std::fs::metadata(&file) {
        Ok(meta) if meta.is_file() => Some(crate::artifact::hex(&file_digest(&file)?)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        _ => return None,
    };
    Some(serde_json::json!({"kind": kind, "path": stored_path.to_string_lossy(), "hash": hash}))
}

/// Which file a row of the kind `kind` with the path `path` ([`recorded_read`]) is for the module of source `source` in the workspace `canon_ws`:
/// none when a lookup could not tell, or the row is none that leap writes.
fn read_path(kind: &str, path: &str, source: &Path, canon_ws: Option<&Path>) -> Option<PathBuf> {
    let rel = Path::new(path);
    if path.is_empty() || rel.is_absolute() != (kind == "external_abs") { return None; }
    let dir = source.parent().expect("a source's directory");
    match kind {
        "cwd" => Some(canon_ws?.join(rel)),
        "source_rel" => Some(dir.join(rel)),
        "parent_rel" => no_symlink_ancestors(dir, leading_parents(rel)).then(|| dir.join(rel)),
        "external_abs" => Some(rel.to_path_buf()),
        _ => None,
    }
}

/// The first file of its package that the module of source `source` read when it was published with the index entry `entry`, and that is another here.
/// The entry is a server's: only what is a regular file is read.
pub(crate) fn other_read(entry: &serde_json::Value, source: &Path) -> Option<PathBuf> {
    entry["reads"].as_array()?.iter().find_map(|read| {
        let (kind, path) = (read["kind"].as_str()?, read["path"].as_str()?);
        if matches!(kind, "external_abs" | "cwd") { return None; }
        let file = read_path(kind, path, source, None)?;
        let digest = std::fs::metadata(&file).ok().filter(|meta| meta.is_file()).and_then(|_| file_digest(&file)).map(|hash| crate::artifact::hex(&hash));
        (digest.as_deref() != read["hash"].as_str()).then_some(file)
    })
}

fn leading_parents(path: &Path) -> usize {
    path.components().take_while(|c| matches!(c, std::path::Component::ParentDir)).count()
}

/// Whether none of the `up` directory levels popped by `..` starting at `dir` is a symlink.
fn no_symlink_ancestors(dir: &Path, up: usize) -> bool {
    let mut cur = dir;
    for _ in 0..up {
        match std::fs::symlink_metadata(cur) {
            Ok(meta) if !meta.file_type().is_symlink() => {}
            _ => return false,
        }
        let Some(parent) = cur.parent() else { return false };
        cur = parent;
    }
    true
}

/// The key under which the index has the entry of the module of key `key` as the archive `archive` of its package published it
/// ([`super::dependency_cache::key`]), where that says something else than the entry of `key` itself ([`looks_outside`]).
///
/// As stock's Lake, leap takes the published build of a dependency as it was made, whatever files lie in the project that takes it. That is the
/// build of the archive that the workspace's revision of the package has. Any other build, one made here or another archive's, may be of other files:
/// a definition can hold what a file of the project said. It is the module's only when each file that it read is as it was, and so it is with the
/// published package's own modules where it is the project.
pub(crate) fn published_key(key: &Hash, archive: &Hash) -> Hash {
    *blake3::Hasher::new_derive_key("leap index entry v1: published").update(archive).update(key).finalize().as_bytes()
}

/// Whether the index entry `entry` is of a module that read a file by a path from the directory of whoever builds.
pub(crate) fn looks_outside(entry: &serde_json::Value) -> bool {
    entry["reads"].as_array().is_some_and(|reads| reads.iter().any(|read| read["kind"] == "cwd"))
}

/// Normalize `source` to a clean lexical absolute path (removing `.` components) without resolving symlinks.
/// Compute the package source root of `source` for dotted Lean `module_name` by peeling matching trailing
/// components (e.g. `.../mathlib/Mathlib/Data/Nat/Basic.lean` for `Mathlib.Data.Nat.Basic` yields `.../mathlib`).
pub(crate) fn module_source_root(source: &Path, module_name: &str) -> Option<PathBuf> {
    let parts: Vec<&str> = crate::name::module_parts(module_name).collect();
    if parts.is_empty() {
        return None;
    }
    if source.file_stem().and_then(|s| s.to_str()) != Some(*parts.last()?) {
        return None;
    }
    let mut cur = source.parent()?;
    for &part in parts[..parts.len() - 1].iter().rev() {
        if cur.file_name().and_then(|s| s.to_str()) != Some(part) {
            return None;
        }
        cur = cur.parent()?;
    }
    Some(cur.to_path_buf())
}

fn is_clean_abs_path(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes[0] != b'/' {
        return false;
    }
    if bytes.len() == 1 {
        return true;
    }
    if bytes[bytes.len() - 1] == b'/' {
        return false;
    }
    let mut i = 1usize;
    while i < bytes.len() {
        let start = i;
        while i < bytes.len() && bytes[i] != b'/' {
            i += 1;
        }
        let seg = &bytes[start..i];
        if seg.is_empty() || seg == b"." || seg == b".." {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn normalize_source(source: &Path) -> PathBuf {
    if is_clean_abs_path(source.as_os_str().as_encoded_bytes()) {
        return source.to_path_buf();
    }
    let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
    let mut out = PathBuf::new();
    for comp in abs.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

pub(crate) fn canonical_path(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| normalize_source(path))
}

/// Normalize and canonicalize each path in `sources`, caching canonicalized parent directories
/// so symlinked package/workspace roots are resolved once per unique parent instead of repeating
/// `std::fs::canonicalize` for every file. Produces the exact same `(norm_src, real_src)` pair as
/// `(normalize_source(p), canonical_path(&norm_src))`.
pub(crate) fn canonicalize_sources(sources: &[&Path]) -> Vec<(PathBuf, PathBuf)> {
    use std::path::Component;
    if sources.len() <= 8 {
        return sources
            .iter()
            .map(|p| {
                let norm = normalize_source(p);
                let real = canonical_path(&norm);
                (norm, real)
            })
            .collect();
    }
    fn split_normal(p: &Path) -> Option<(&Path, &std::ffi::OsStr, bool)> {
        let bytes = p.as_os_str().as_encoded_bytes();
        let trailing_slash = bytes.ends_with(b"/");
        let mut comps = p.components();
        let last = comps.next_back()?;
        let Component::Normal(name) = last else { return None };
        let parent = comps.as_path();
        if parent.as_os_str().is_empty() {
            return None;
        }
        Some((parent, name, trailing_slash))
    }
    let norms: Vec<PathBuf> = super::par::map(sources, |p| normalize_source(p));
    let mut unique_parents: Vec<&Path> = Vec::new();
    let mut seen_parents: rustc_hash::FxHashSet<&[u8]> = rustc_hash::FxHashSet::default();
    for norm in &norms {
        if let Some((parent, _, _)) = split_normal(norm)
            && seen_parents.insert(parent.as_os_str().as_encoded_bytes())
        {
            unique_parents.push(parent);
        }
    }
    let never = std::sync::atomic::AtomicBool::new(false);
    let resolved_parents = super::plan_cache::canonicalize_parents(&unique_parents, &never);
    let parent_map: rustc_hash::FxHashMap<&[u8], Option<PathBuf>> = unique_parents
        .into_iter()
        .map(|p| p.as_os_str().as_encoded_bytes())
        .zip(resolved_parents)
        .collect();
    let reals: Vec<PathBuf> = super::par::map(&norms, |norm| {
        if let Some((parent, name, trailing_slash)) = split_normal(norm)
            && let Some(Some(real_parent)) = parent_map.get(parent.as_os_str().as_encoded_bytes())
        {
            let candidate = real_parent.join(name);
            if let Ok(meta) = std::fs::symlink_metadata(&candidate)
                && !meta.file_type().is_symlink()
                && (!trailing_slash || meta.is_dir())
            {
                return candidate;
            }
        }
        canonical_path(norm)
    });
    norms.into_iter().zip(reals).collect()
}

fn key_for_path(key: &Hash, source: &Path, real_source: &Path) -> Hash {
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v3: path"));
    let mut h = H.clone();
    h.update(key);
    for part in [source.as_os_str().as_encoded_bytes(), real_source.as_os_str().as_encoded_bytes()] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn stand_in_key(key: &Hash, workspace: &Path, source: &Path, real_source: &Path) -> Hash {
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v4: stand-in"));
    let mut h = H.clone();
    h.update(key);
    for part in [
        workspace.as_os_str().as_encoded_bytes(),
        source.as_os_str().as_encoded_bytes(),
        real_source.as_os_str().as_encoded_bytes(),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn check_only_key(key: &Hash, workspace: &Path, source: &Path, real_source: &Path) -> Hash {
    static H: std::sync::LazyLock<blake3::Hasher> =
        std::sync::LazyLock::new(|| blake3::Hasher::new_derive_key("leap module cache v4: check-only"));
    let mut h = H.clone();
    h.update(key);
    for part in [
        workspace.as_os_str().as_encoded_bytes(),
        source.as_os_str().as_encoded_bytes(),
        real_source.as_os_str().as_encoded_bytes(),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

/// Whether the artifact `artifact` in `cache`'s store is a stand-in of stock's build of the module.
pub(crate) fn stand_in_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    let path = crate::artifact::path(cache.store(), artifact);
    crate::artifact::Artifact::read_origin(&path).is_ok_and(|o| o == crate::artifact::Origin::StandIn)
}

/// Whether the artifact of `entry` is a stand-in of stock's build of the module (converted from its `.olean`).
pub(crate) fn stand_in(cache: &UserCache, entry: &Entry) -> bool {
    entry.stand_in.unwrap_or_else(|| stand_in_artifact(cache, &entry.artifact))
}

fn leap_built_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    use crate::artifact::Artifact;
    let path = crate::artifact::path(cache.store(), artifact);
    // One that is not here, from its header.
    if let Some(headers) = cache.headers.as_ref().filter(|_| regular_file(&path).is_none()) {
        return std::fs::read(headers.join(crate::artifact::hex(artifact))).map_err(|e| e.to_string()).and_then(|bytes| {
            let (header, directory) = Artifact::header_alone(&bytes, artifact)?;
            Ok(is_without_stand_ins(&header, &directory.imports(&bytes)?))
        }).unwrap_or(false);
    }
    Artifact::map(&path, artifact).and_then(|a| is_leap_built(&a)).unwrap_or(false)
}

fn is_leap_built(artifact: &crate::artifact::Artifact) -> Result<bool, String> {
    Ok(is_without_stand_ins(&artifact.header, &artifact.imports()?))
}

/// Whether neither the artifact of the header `header` nor any that it is over, by `imports`, is a stand-in.
fn is_without_stand_ins(header: &crate::artifact::Header, imports: &crate::artifact::Imports) -> bool {
    header.origin != crate::artifact::Origin::StandIn && !imports.stand_ins()
}

/// Whether the artifact of `entry` is leap's own build over leap's own builds: not a stand-in of stock's build of the
/// module, and none in its import closure ([`crate::artifact::Imports::stand_ins`]).
pub(crate) fn leap_built(cache: &UserCache, entry: &Entry) -> bool {
    entry.facts().map_or_else(|| leap_built_artifact(cache, &entry.artifact), |facts| facts.leap_built)
}

/// `path` (absolute) relative to the directory `dir` (absolute): `..` for each of `dir`'s components past their common
/// prefix, then the rest of `path`.
fn relative(dir: &Path, path: &Path) -> PathBuf {
    let (a, b): (Vec<_>, Vec<_>) = (dir.components().collect(), path.components().collect());
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut out: PathBuf = std::iter::repeat_n(std::path::Component::ParentDir, a.len() - common).collect();
    out.extend(&b[common..]);
    out
}

/// The file at `path`, when there is one and `path` is no symbolic link: an artifact's place in a store holds the artifact.
/// A link may name a file outside the user's cache, whose kernel section the kernel does not take.
fn regular_file(path: &Path) -> Option<std::fs::Metadata> {
    std::fs::symlink_metadata(path).ok().filter(|m| m.is_file())
}

/// `to` as a hard link to `from`, or a copy across filesystems or where the link is refused (`fs.protected_hardlinks`,
/// when another user owns `from`), unless it exists; a copy is written beside its place and renamed into it.
fn link(from: &Path, to: &Path) -> std::io::Result<()> {
    let mut link_err = match std::fs::hard_link(from, to) {
        Ok(()) => return Ok(()),
        Err(e) => e,
    };
    if link_err.kind() == std::io::ErrorKind::NotFound {
        // The build may already hold the artifact when a concurrent prune removes the cache's copy.
        if regular_file(to).is_some() {
            return Ok(());
        }
        std::fs::create_dir_all(to.parent().expect("a store's directory"))?;
        match std::fs::hard_link(from, to) {
            Ok(()) => return Ok(()),
            Err(e) => link_err = e,
        }
    }
    match link_err.kind() {
        std::io::ErrorKind::AlreadyExists => {
            // A whole artifact replaces a partial prefix atomically, preserving existing mappings of the prefix.
            if let Some(had) = regular_file(to)
                && !std::fs::metadata(from).is_ok_and(|m| m.len() > had.len())
            {
                return Ok(());
            }
        }
        std::io::ErrorKind::CrossesDevices | std::io::ErrorKind::PermissionDenied => {
            if let Some(had) = regular_file(to) {
                if !std::fs::metadata(from).is_ok_and(|m| m.len() > had.len()) {
                    return Ok(());
                }
            } else {
                std::fs::create_dir_all(to.parent().expect("a store's directory"))?;
            }
        }
        _ => return Err(link_err),
    }
    let staging = to.with_extension(format!("{}.whole", leap_sys::fs::unique_name()));
    let made = std::fs::hard_link(from, &staging).or_else(|e| match e.kind() {
        std::io::ErrorKind::CrossesDevices | std::io::ErrorKind::PermissionDenied => std::fs::copy(from, &staging).map(|_| ()),
        _ => Err(e),
    });
    let result = made.and_then(|()| std::fs::rename(&staging, to));
    if result.is_err() { let _ = std::fs::remove_file(staging); }
    result
}

#[cfg(test)]
mod tests {
    use super::{FileReads, Hash, Observed, ObservedRead, UserCache};

    fn src_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: true, redirected_from: None }
    }

    fn cwd_read(ws: &std::path::Path, rel: &str) -> ObservedRead {
        ObservedRead { raw: std::path::PathBuf::from(rel), abs: ws.join(rel), source_relative: false, redirected_from: None }
    }

    fn abs_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: false, redirected_from: None }
    }

    /// A run that caches apart from its read-only home cache finds entries there alone: an index entry, artifact or
    /// module mark put into its own cache, by the project or by the run, is never a hit.
    #[test]
    fn a_runs_own_cache_never_serves_an_entry() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-run-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (home, run, build) = (root.join("home"), root.join("run"), root.join("build"));
        let src = root.join("M.lean");
        std::fs::create_dir_all(&build).unwrap();
        let built = |bytes: &[u8]| {
            let artifact = *blake3::hash(bytes).as_bytes();
            let file = crate::artifact::path(&build, &artifact);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(&file, bytes).unwrap();
            artifact
        };
        // The home cache, as an image warmed it.
        let warm = built(b"a checked artifact");
        let home_cache = UserCache::open_in(home.clone(), None);
        assert!(home_cache.record(&[1; 32], &[2; 32], &warm, "", &[], &src, &root, &build, false));
        let cache = UserCache::open_in(run.clone(), Some(home.clone()));
        assert_eq!(cache.store(), home.join("artifacts"));
        assert_eq!(cache.lookup(&[2; 32], &src).map(|e| e.artifact), Some(warm), "the home cache's entry");
        assert!(cache.has_module(&[1; 32]));
        // What the run's own cache holds: entries it recorded, and ones the project planted (an index entry for a key
        // the build will look up, naming an artifact only the run's store has).
        let own = built(b"an artifact this run recorded");
        assert!(cache.record(&[3; 32], &[4; 32], &own, "", &[], &src, &root, &build, false));
        assert!(cache.lookup(&[4; 32], &src).is_none(), "an entry the run recorded");
        assert!(!cache.has_module(&[3; 32]));
        let planted = *blake3::hash(b"an unchecked artifact").as_bytes();
        let planted_file = crate::artifact::path(&run.join("artifacts"), &planted);
        std::fs::create_dir_all(planted_file.parent().unwrap()).unwrap();
        std::fs::write(&planted_file, b"an unchecked artifact").unwrap();
        let entry = std::fs::read_to_string(home.join("index").join(crate::artifact::hex(&[2; 32]))).unwrap();
        let entry = entry.replace(&crate::artifact::hex(&warm), &crate::artifact::hex(&planted));
        std::fs::write(run.join("index").join(crate::artifact::hex(&[5; 32])), entry).unwrap();
        std::fs::write(run.join("modules").join(crate::artifact::hex(&[6; 32])), "").unwrap();
        assert!(cache.lookup(&[5; 32], &src).is_none(), "a planted index entry");
        assert!(!cache.has_module(&[6; 32]), "a planted module mark");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module another binary built is not this binary's: its entry is under the other build's key.
    #[test]
    fn another_binarys_entry_misses() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build] { std::fs::create_dir_all(dir).unwrap(); }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        let (base, imports) = ([1; 32], [[2; 32]]);
        let other_module = UserCache::module_key_of("another build", &base, "M", b"def x := 1", "[]");
        let other = UserCache::key(&other_module, &imports);
        assert!(cache.record(&other_module, &other, &artifact, "", &[], &root.join("M.lean"), &root, &build, false));
        assert!(cache.lookup(&other, &root.join("M.lean")).is_some());
        assert!(cache.has_module(&other_module));
        let own_module = UserCache::module_key(&base, "M", b"def x := 1", "[]");
        assert_eq!(own_module, UserCache::module_key_of(env!("LEAP_BUILD_ID"), &base, "M", b"def x := 1", "[]"));
        assert!(!cache.has_module(&own_module), "another binary's entry marks this one's module");
        let own = UserCache::key(&own_module, &imports);
        assert!(cache.lookup(&own, &root.join("M.lean")).is_none(), "another binary's entry serves this one");
        assert_eq!(UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", None), own_module);
        let nat_a = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("aaa"));
        let nat_b = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("bbb"));
        assert_ne!(nat_a, own_module);
        assert_ne!(nat_a, nat_b);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module's read files are kept relative to its source: the entry serves a checkout of the package elsewhere,
    /// with the files there, and misses when one of them changed.
    #[test]
    fn reads_follow_the_checkout() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-reads-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("a/pkg/Src"), &root.join("a/pkg/js"), &root.join("b/pkg/Src"), &root.join("b/pkg/js")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        for side in ["a", "b"] { std::fs::write(root.join(side).join("pkg/js/widget.js"), "widget").unwrap(); }
        let key = [3; 32];
        assert!(cache.record(&[4; 32], &key, &artifact, "", &[src_read(root.join("a/pkg/js/widget.js"))], &root.join("a/pkg/Src/M.lean"), &root.join("a"), &build, false));
        let entry = cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).expect("the entry from the other checkout");
        assert!(!entry.path_dependent);
        assert_eq!(entry.reads, [root.join("b/pkg/Src/../js/widget.js")]);
        std::fs::write(root.join("b/pkg/js/widget.js"), "changed").unwrap();
        assert!(cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).is_none(), "a changed read file");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A build takes an entry built with its library's current extra inputs, whatever the module's linters read and however
    /// else its elaboration depended on its surroundings; `lean FILE` takes FILE's only when an elaboration would see the same.
    #[test]
    fn builds_check_declared_inputs_and_lean_file_checks_all() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-observed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let src = |c: &str| root.join(c).join("Pkg/M.lean");
        for c in ["a", "b"] {
            std::fs::create_dir_all(root.join(c).join("Pkg")).unwrap();
            std::fs::write(src(c), "def x := 1").unwrap();
            for file in ["data", "linted"] { std::fs::write(root.join(c).join(file), "one").unwrap(); }
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let (art, other_art) = (write_art(b"artifact"), write_art(b"other artifact"));
        let record = |cache: &UserCache, key: &Hash, art: &Hash, files: &FileReads, inputs: Option<&str>| {
            let observed = Observed { files, inputs, imported: None, path_dependent: false };
            assert!(cache.record_module(&[1; 32], key, None, None, art, "", &observed, &src("a"), &root.join("a"), Some("Pkg.M"), &build));
        };
        let look = |key: &Hash, c: &str, inputs: Option<&str>| {
            cache.lookup_in_prefer(key, &src(c), &root.join(c), false, None, inputs, None).map(|e| e.artifact)
        };
        let lean = |c: &str| UserCache::open_in(root.clone(), None).for_lean_file(Some(&src(c)));
        let lean_takes = |key: &Hash, c: &str| lean(c).lookup_in(key, &src(c), &root.join(c), false).is_some();

        // The files its commands read count for a build, those its linters read for `lean` alone.
        let reads = FileReads { files: vec![abs_read(root.join("a/data"))], linter_files: vec![abs_read(root.join("a/linted"))], ..Default::default() };
        let key = [2; 32];
        record(&cache, &key, &art, &reads, None);
        assert!(look(&key, "a", None).is_some() && look(&key, "b", None).is_some());
        assert!(lean_takes(&key, "a") && lean_takes(&key, "b"));
        std::fs::write(root.join("b/linted"), "two").unwrap();
        assert!(look(&key, "b", None).is_some(), "a file a linter read");
        assert!(!lean_takes(&key, "b"), "a file a linter read, for `lean`");
        // An elaboration of `lean` leaves the entry that builds take, and replaces one that they do not.
        record(&lean("a"), &key, &other_art, &reads, None);
        assert_eq!(look(&key, "a", None), Some(art));
        std::fs::write(root.join("a/data"), "two").unwrap();
        assert!(look(&key, "a", None).is_none(), "a file a command read");
        record(&lean("a"), &key, &other_art, &reads, None);
        assert_eq!(look(&key, "a", None), Some(other_art));

        // Its path, and what no lookup can check.
        for (n, files) in [
            FileReads { path_observed: true, ..Default::default() },
            FileReads { untracked: true, ..Default::default() },
            FileReads { files: vec![abs_read(root.join("a/Pkg"))], ..Default::default() },
        ].into_iter().enumerate() {
            let key = [10 + n as u8; 32];
            record(&cache, &key, &art, &files, None);
            assert!(look(&key, "a", None).is_some() && look(&key, "b", None).is_some(), "{n}");
            assert_eq!((lean_takes(&key, "a"), lean_takes(&key, "b")), (files.path_observed, false), "{n}");
        }

        // The extra inputs of its library: any will do for a command that does not know them.
        let key = [20; 32];
        record(&cache, &key, &art, &FileReads::default(), Some("one"));
        assert!(look(&key, "b", Some("one")).is_some() && look(&key, "b", None).is_some());
        assert!(look(&key, "b", Some("two")).is_none(), "other extra inputs");
        record(&cache, &key, &art, &FileReads::default(), None);
        assert!(look(&key, "b", Some("one")).is_none(), "unknown extra inputs");

        // A conversion of stock's build is of the inputs that Lake found it up to date with, under either key, preferred or not.
        let (key, iface_key) = ([21; 32], [22; 32]);
        let olean = root.join("M.olean");
        std::fs::write(&olean, "stock").unwrap();
        let stock_files = [(olean, *blake3::hash(b"stock").as_bytes())];
        assert!(cache.record_stand_in_with_interface(&[1; 32], &key, Some(&iface_key), None, &art, "", Some("one"), &src("a"), &root.join("a"), &stock_files, &build));
        let (canon_ws, real_src) = (super::canonical_path(&root.join("a")), super::canonical_path(&src("a")));
        for key in [&key, &iface_key] {
            for preferred in [None, Some(&art)] {
                let found = |inputs: Option<&str>| {
                    let entry = cache.lookup_in_prefer(key, &src("a"), &root.join("a"), false, preferred, inputs, None).is_some();
                    assert_eq!(cache.read_candidate(key, &src("a"), &real_src, &canon_ws, false, preferred, inputs, None).is_some(), entry);
                    entry
                };
                assert_eq!([Some("one"), None, Some("two")].map(found), [true, true, false], "{preferred:?}");
            }
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Path-dependent modules never cross-hit between distinct checkouts, do not thrash each other in a shared cache,
    /// resolve symlinks by canonical source path, and leave path-independent modules portable across checkouts.
    #[test]
    fn path_dependent_entries_isolate_checkouts_without_thrashing() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-pathdep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("checkout-a/Src"), &root.join("checkout-b/Src")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = root.join("checkout-a/Src/M.lean");
        let src_b = root.join("checkout-b/Src/M.lean");
        std::fs::write(&src_a, "def x := 1").unwrap();
        std::fs::write(&src_b, "def x := 1").unwrap();
        let link_a = root.join("link-a");
        std::os::unix::fs::symlink(root.join("checkout-a"), &link_a).unwrap();

        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_a = write_art(b"artifact-from-a");
        let art_b = write_art(b"artifact-from-b");
        let art_pure = write_art(b"artifact-pure");

        let key = [10; 32];
        let mod_key = [11; 32];
        assert!(cache.record(&mod_key, &key, &art_a, "1:0: warning: from-a\n", &[], &src_a, &root.join("checkout-a"), &build, true));

        // Hits in A (including clean lexical aliases like `Src/./M.lean`), misses at a distinct symlink path or checkout B.
        let hit_a = cache.lookup(&key, &src_a).expect("hit in checkout A");
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.artifact, art_a);
        assert_eq!(hit_a.messages, "1:0: warning: from-a\n");
        let hit_clean = cache.lookup(&key, &root.join("checkout-a/Src/./M.lean")).expect("hit via uncleaned lexical path");
        assert_eq!(hit_clean.artifact, art_a);
        assert!(
            cache.lookup(&key, &link_a.join("Src/M.lean")).is_none(),
            "distinct lexical symlink path must not reuse another path's path-dependent entry",
        );
        assert!(cache.lookup(&key, &src_b).is_none(), "must miss in checkout B");

        // Recording B caches B without clobbering A.
        assert!(cache.record(&mod_key, &key, &art_b, "1:0: warning: from-b\n", &[], &src_b, &root.join("checkout-b"), &build, true));
        let hit_b = cache.lookup(&key, &src_b).expect("hit in checkout B");
        assert!(hit_b.path_dependent);
        assert_eq!(hit_b.artifact, art_b);
        assert_eq!(hit_b.messages, "1:0: warning: from-b\n");
        let still_a = cache.lookup(&key, &src_a).expect("checkout A still hits without thrashing");
        assert_eq!(still_a.artifact, art_a);
        assert_eq!(still_a.messages, "1:0: warning: from-a\n");

        // Path-independent entry stays portable across checkouts A and B.
        let pure_key = [12; 32];
        assert!(cache.record(&[13; 32], &pure_key, &art_pure, "1:0: warning: unused\n", &[], &src_a, &root.join("checkout-a"), &build, false));
        let pure_b = cache.lookup(&pure_key, &src_b).expect("portable hit in checkout B");
        assert!(!pure_b.path_dependent);
        assert_eq!(pure_b.artifact, art_pure);
        assert_eq!(pure_b.messages, "1:0: warning: unused\n");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Stock `.olean` stand-ins isolate distinct checkouts and distinct lexical symlinks sharing one canonical file,
    /// invalidate when their `.olean` changes, stay independent of `--no-olean`, and preserve portable source builds.
    #[test]
    fn stand_in_entries_isolate_checkouts_symlinks_and_no_olean() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws_a, ws_b, shared) = (root.join("ws-a"), root.join("ws-checkout-b"), root.join("shared"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b, &shared] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        let sym_a = ws_a.join("M.lean");
        let sym_b = ws_b.join("M.lean");
        std::os::unix::fs::symlink(&shared_src, &sym_a).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym_b).unwrap();
        let olean_a = ws_a.join("M.olean");
        let olean_b = ws_b.join("M.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        std::fs::write(&olean_b, b"stock-olean-b").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();
        let hash_b = *blake3::hash(b"stock-olean-b").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let standin_b = mk_art(Origin::StandIn, b"standin-b");
        let built_portable = mk_art(Origin::Built, b"built-portable");

        let (mod_key, key) = ([20; 32], [21; 32]);
        // Concurrent replacement before publication: consumed hash no longer matches disk -> fails closed.
        let stale_hash = *blake3::hash(b"v1-before-concurrent-lake").as_bytes();
        assert!(
            !cache.record_stand_in(&mod_key, &key, &standin_a, "v1\n", &sym_a, &ws_a, &[(olean_a.clone(), stale_hash)], &build),
            "concurrently replaced stock file must decline to publish",
        );
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none());

        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "from-olean-a\n", &sym_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));

        // Same-checkout warm hit works in A and exposes stock_files for memo invalidation.
        let hit_a = cache.lookup_in(&key, &sym_a, &ws_a, false).expect("warm stand-in hit in ws-a");
        assert_eq!(hit_a.artifact, standin_a);
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.stock_files, vec![olean_a.clone()]);

        // Distinct workspace sharing the SAME canonical source file must MISS.
        assert!(cache.lookup_in(&key, &sym_b, &ws_b, false).is_none(), "stand-in must not cross distinct symlinked workspaces");

        // `--no-olean` (`leap_only = true`) ignores stand-ins completely.
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, true).is_none(), "leap_only must ignore stand-in");

        // Recording B's stand-in does not clobber A's stand-in.
        assert!(cache.record_stand_in(&mod_key, &key, &standin_b, "from-olean-b\n", &sym_b, &ws_b, &[(olean_b.clone(), hash_b)], &build));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);
        assert_eq!(cache.lookup_in(&key, &sym_a, &ws_a, false).unwrap().artifact, standin_a);

        // Symlink retargeting with old target still present on disk MUST invalidate on reuse.
        let (target_v1, target_v2, link_olean) = (shared.join("v1.olean"), shared.join("v2.olean"), ws_a.join("Link.olean"));
        std::fs::write(&target_v1, b"olean-target-v1").unwrap();
        std::fs::write(&target_v2, b"olean-target-v2").unwrap();
        std::os::unix::fs::symlink(&target_v1, &link_olean).unwrap();
        let sym_key = [22; 32];
        let hash_v1 = *blake3::hash(b"olean-target-v1").as_bytes();
        assert!(cache.record_stand_in(&mod_key, &sym_key, &standin_a, "", &sym_a, &ws_a, &[(link_olean.clone(), hash_v1)], &build));
        assert!(cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_some());
        std::fs::remove_file(&link_olean).unwrap();
        std::os::unix::fs::symlink(&target_v2, &link_olean).unwrap();
        assert!(target_v1.is_file(), "old target stays present on disk");
        assert!(
            cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_none(),
            "retargeting symlinked stock file must invalidate even when old target still exists",
        );

        // Modifying A's `.olean` invalidates A's stand-in without affecting B.
        std::fs::write(&olean_a, b"stock-olean-a-v2").unwrap();
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none(), "modified .olean must invalidate stand-in");
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);

        // A verified portable source build (`Origin::Built`) is shared across A and B for both modes.
        assert!(cache.record(&mod_key, &key, &built_portable, "", &[], &sym_a, &ws_a, &build, false));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, true).unwrap().artifact, built_portable);
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, built_portable);

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The published build of the archive that a workspace takes is taken as it was made, whatever file is in the project that the module looked for;
    /// not so for the file that `lean` checks, for the same module where its package is the project or comes from another archive or none, nor when a
    /// file of its own package is another. What was built here is as it was only with each file as it was, and neither stands in the other's way.
    #[test]
    fn a_published_build_is_taken_as_it_was_made() {
        use std::path::Path;
        use super::published_key;
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-published-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let root = root.canonicalize().unwrap();
        let mut cache = UserCache::open_in(root.join("cache"), None);
        let (build, ws) = (root.join("build"), root.join("ws"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws.join("docs")] { std::fs::create_dir_all(dir).unwrap(); }
        // Its place says nothing of whose module it is.
        let source = ws.join("Dep.lean");
        std::fs::write(&source, "def x := 1\n").unwrap();
        let artifact = |text: &[u8]| {
            let header = Header { module: "Dep".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &header, &[], &[(Section::Constants, text)]).unwrap()
        };
        let [here, published, other] = [&b"here"[..], b"published", b"other"].map(artifact);
        let (archive, another) = ([7; 32], [8; 32]);
        let write = |file: &Path, text: Option<&str>| match text {
            Some(text) => std::fs::write(file, text).unwrap(),
            None => { let _ = std::fs::remove_file(file); }
        };
        let looked_for = ObservedRead { raw: "docs/a.bib".into(), abs: ws.join("docs/a.bib"), source_relative: false, redirected_from: None };
        let record = |cache: &UserCache, key: &Hash, artifact: &Hash, read: &ObservedRead| {
            assert!(cache.record(&[100; 32], key, artifact, "", std::slice::from_ref(read), &source, &ws, &build, false));
        };
        let taken = |cache: &UserCache, key: u8, archive: Option<&Hash>| cache.lookup_in_prefer(&[key; 32], &source, &ws, true, None, None, archive).map(|entry| entry.artifact);
        let bib = &looked_for.abs;
        // Published without the file by one archive, with it by another, of another revision with the same module.
        record(&cache, &published_key(&[1; 32], &archive), &published, &looked_for);
        write(bib, Some("one"));
        record(&cache, &published_key(&[1; 32], &another), &other, &looked_for);
        for text in [None, Some("one"), Some("two")] {
            write(bib, text);
            assert_eq!((taken(&cache, 1, Some(&archive)), taken(&cache, 1, Some(&another))), (Some(published), Some(other)));
            assert_eq!((taken(&cache, 1, None), taken(&cache, 1, Some(&[9; 32]))), (None, None), "the project's own, and a package of an archive without it");
        }
        // Built here with the file, which no published build hides, nor is hidden by.
        write(bib, Some("one"));
        record(&cache, &[1; 32], &here, &looked_for);
        assert_eq!((taken(&cache, 1, None), taken(&cache, 1, Some(&[9; 32])), taken(&cache, 1, Some(&archive))), (Some(here), Some(here), Some(published)));
        write(bib, Some("two"));
        assert_eq!((taken(&cache, 1, None), taken(&cache, 1, Some(&[9; 32])), taken(&cache, 1, Some(&archive))), (None, None, Some(published)));
        // A file of its package is another than the published build's, and one is built here with it.
        let of_package = src_read(source.with_file_name("data.txt"));
        record(&cache, &published_key(&[3; 32], &archive), &published, &of_package);
        write(&of_package.abs, Some("one"));
        assert_eq!(taken(&cache, 3, Some(&archive)), None);
        record(&cache, &[3; 32], &here, &of_package);
        assert_eq!(taken(&cache, 3, Some(&archive)), Some(here));
        write(&of_package.abs, None);
        assert_eq!(taken(&cache, 3, Some(&archive)), Some(published));
        cache = cache.for_lean_file(Some(&source));
        assert_eq!(taken(&cache, 1, Some(&archive)), None, "the file that lean checks");
        // What a get says of a read that differs, by a server's entry: nothing of a file elsewhere, or that is none.
        let other_read = |kind: &str, path: &str, hash: Option<&str>| super::other_read(&serde_json::json!({"reads": [{"kind": kind, "path": path, "hash": hash}]}), &source);
        write(&of_package.abs, Some("one"));
        assert_eq!(other_read("source_rel", "data.txt", None), Some(of_package.abs.clone()));
        assert_eq!(other_read("source_rel", "none.txt", Some("00")), Some(source.with_file_name("none.txt")));
        for (kind, path) in [("cwd", "/dev/zero"), ("cwd", "docs/a.bib"), ("source_rel", "/dev/zero"), ("parent_rel", "/dev/zero"), ("external_abs", "/dev/zero"), ("other", "data.txt"), ("source_rel", "")] {
            assert_eq!(other_read(kind, path, Some("00")), None, "{kind} {path}");
        }
        std::os::unix::fs::symlink("/dev/zero", source.with_file_name("zero")).unwrap();
        assert_eq!(other_read("source_rel", "zero", None), None);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// The line endings of Windows make no other source, as for Lean and Lake, by its bytes or its file.
    #[test]
    fn line_endings_make_no_other_source() {
        use super::{DigestOf, source_digest};
        let file = std::env::temp_dir().join(format!("leap-line-endings-{}.lean", std::process::id()));
        let key = |source: &[u8]| UserCache::module_key(&[1; 32], "M", source, "[]");
        let lf = b"def x := 1\n\ndef y := 2\n";
        for (source, is_same) in [(&b"def x := 1\r\n\r\ndef y := 2\r\n"[..], true), (b"def x := 1\r\n\ndef y := 2\n", true), (b"def x := 1\r\n\ndef y := 2\r", false), (b"def x := 1\r\r\n\ndef y := 2\n", false)] {
            assert_eq!(key(source) == key(lf), is_same, "{source:?}");
            std::fs::write(&file, source).unwrap();
            assert_eq!(DigestOf::Source.read(&file), Some(source_digest(source)));
            assert_ne!(DigestOf::File.read(&file), Some(source_digest(lf)));
        }
        std::fs::remove_file(&file).unwrap();
    }

    /// Individual symlinked `.lean` sources and symlinked read files isolate distinct lexical paths sharing one target,
    /// preserve portable cross-checkout hits when adjacent data matches, invalidate when either symlink is retargeted
    /// while its old target remains on disk, and enforce strict portable/scoped slot separation.
    #[test]
    fn symlink_source_and_reads_isolation_and_retargeting() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symlink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws1, ws2, ws3, shared, targets) = (
            root.join("ws-1"),
            root.join("ws-checkout-2"),
            root.join("ws-3"),
            root.join("shared"),
            root.join("targets"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws1.join("Pkg"),
            &ws2.join("Pkg"),
            &ws3.join("Pkg"),
            &shared,
            &targets,
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        std::fs::write(shared.join("data.txt"), "from-target-dir").unwrap();
        std::fs::write(ws1.join("d1.txt"), "from-ws-1").unwrap();
        std::fs::write(ws1.join("d2.txt"), "from-ws-1-retargeted").unwrap();
        std::os::unix::fs::symlink(ws1.join("d1.txt"), ws1.join("Pkg/data.txt")).unwrap();
        std::fs::write(ws2.join("Pkg/data.txt"), "from-ws-2").unwrap();
        std::fs::write(ws3.join("Pkg/data.txt"), "from-ws-1").unwrap();
        let (sym1, sym2, sym3) = (ws1.join("Pkg/M.lean"), ws2.join("Pkg/M.lean"), ws3.join("Pkg/M.lean"));
        std::os::unix::fs::symlink(&shared_src, &sym1).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym2).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym3).unwrap();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art1 = mk_art(Origin::Built, b"built-ws1");
        let art2 = mk_art(Origin::Built, b"built-ws2");
        let art_incl = mk_art(Origin::Built, b"built-include-only");
        let art_standin = mk_art(Origin::StandIn, b"standin-ws1");

        // 1. Path-dependent source builds at distinct lexical symlinks sharing `shared/M.lean` must isolate without thrashing.
        let (mod_key, pd_key) = ([30; 32], [31; 32]);
        assert!(cache.record(&mod_key, &pd_key, &art1, "ws1\n", &[], &sym1, &ws1, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("warm hit in ws1").artifact, art1);
        assert!(cache.lookup(&pd_key, &sym2).is_none(), "distinct lexical symlink must miss");
        assert!(cache.record(&mod_key, &pd_key, &art2, "ws2\n", &[], &sym2, &ws2, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym2).expect("warm hit in ws2").artifact, art2);
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("ws1 still hits without thrash").artifact, art1);

        // 2. Portable static-relative `include_str` keeps reads relative to the symlink's directory:
        // hits when adjacent data matches (ws3), misses when adjacent data differs (ws2), and misses when symlinked
        // `data.txt` is retargeted while `d1.txt` stays on disk.
        let incl_key = [32; 32];
        assert!(cache.record(&[33; 32], &incl_key, &art_incl, "", &[src_read(ws1.join("Pkg/data.txt"))], &sym1, &ws1, &build, false));
        let hit_ws3 = cache.lookup(&incl_key, &sym3).expect("portable hit in ws3 with equal adjacent data");
        assert!(!hit_ws3.path_dependent);
        assert_eq!(hit_ws3.reads, vec![ws3.join("Pkg/data.txt")]);
        assert!(cache.lookup(&incl_key, &sym2).is_none(), "different adjacent data in ws2 must miss");
        std::fs::remove_file(ws1.join("Pkg/data.txt")).unwrap();
        std::os::unix::fs::symlink(ws1.join("d2.txt"), ws1.join("Pkg/data.txt")).unwrap();
        assert!(ws1.join("d1.txt").is_file(), "old data target remains on disk");
        assert!(
            cache.lookup(&incl_key, &sym1).is_none(),
            "retargeting symlinked read file must invalidate even while old target remains on disk",
        );

        // 3. Retargeting a `.lean` source symlink to a different target with identical bytes while the old target
        // remains on disk must invalidate both path-dependent source builds and converted stock stand-ins.
        let (t1, t2) = (targets.join("v1.lean"), targets.join("longer-v2.lean"));
        std::fs::write(&t1, "def same := 1\n").unwrap();
        std::fs::write(&t2, "def same := 1\n").unwrap();
        let ret_src = ws1.join("Pkg/Retarget.lean");
        std::os::unix::fs::symlink(&t1, &ret_src).unwrap();
        let olean = ws1.join("Retarget.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();
        let (ret_key, ret_si_key) = ([34; 32], [35; 32]);
        assert!(cache.record(&[36; 32], &ret_key, &art1, "", &[], &ret_src, &ws1, &build, true));
        assert!(cache.record_stand_in(&[37; 32], &ret_si_key, &art_standin, "", &ret_src, &ws1, &[(olean, olean_hash)], &build));
        assert!(cache.lookup(&ret_key, &ret_src).is_some());
        assert!(cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_some());

        std::fs::remove_file(&ret_src).unwrap();
        std::os::unix::fs::symlink(&t2, &ret_src).unwrap();
        assert!(t1.is_file(), "old source target remains on disk");
        assert!(
            cache.lookup(&ret_key, &ret_src).is_none(),
            "retargeting path-dependent source symlink must invalidate even with identical bytes",
        );
        assert!(
            cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_none(),
            "retargeting stand-in source symlink must invalidate even with identical bytes",
        );

        // 4. Strict slot separation: a direct portable index entry carrying scoped fields is rejected.
        let bad_key = [38; 32];
        cache.write_index(&bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art1),
            "messages": "",
            "reads": [],
            "source_path": sym1.to_string_lossy(),
        }));
        assert!(cache.lookup(&bad_key, &sym1).is_none(), "scoped field in portable slot must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Symlinked package directories (`ws/Pkg -> external/Pkg`) reading workspace-relative files, portable
    /// `parent_rel` reuse into symlinked directories, literal absolute decoys, missing-file probes (`ENOENT`),
    /// and fail-closed unreadable reads (never dropping reads).
    #[test]
    fn symlink_dir_cwd_parent_rel_decoy_and_missing_reads() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symdir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let root = std::fs::canonicalize(&root).unwrap();
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let (ws_sym, external, ws_real, ws_decoy) = (
            root.join("ws-sym"),
            root.join("external"),
            root.join("ws-real"),
            root.join("ws-decoy"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws_sym,
            &external.join("Pkg"),
            &ws_real.join("Pkg"),
            &ws_decoy.join("Pkg"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(external.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_real.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_decoy.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::os::unix::fs::symlink(external.join("Pkg"), ws_sym.join("Pkg")).unwrap();

        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"art-body");

        // 1. `ws_sym/Pkg -> external/Pkg`: workspace-relative `data.txt` starts "A" in both `ws_sym/data.txt` and
        // `external/data.txt`. Changing ONLY `ws_sym/data.txt` to "B" MUST invalidate (never resolve `../data.txt`
        // to `external/data.txt`), and `Entry.reads` must expose `ws_sym/data.txt`.
        std::fs::write(ws_sym.join("data.txt"), "A").unwrap();
        std::fs::write(external.join("data.txt"), "A").unwrap();
        std::fs::write(ws_real.join("data.txt"), "A").unwrap();
        let cwd_key = [40; 32];
        let src_sym = ws_sym.join("Pkg/M.lean");
        let src_real = ws_real.join("Pkg/M.lean");
        assert!(cache.record(&[41; 32], &cwd_key, &art, "", &[cwd_read(&ws_sym, "data.txt")], &src_sym, &ws_sym, &build, false));
        let hit = cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).expect("warm hit with A");
        assert_eq!(hit.reads, vec![ws_sym.join("data.txt")]);
        // Portable reuse into real workspace with matching `ws_real/data.txt = "A"` hits and stamps `ws_real/data.txt`.
        let hit_real = cache.lookup_in(&cwd_key, &src_real, &ws_real, false).expect("portable cwd hit in real ws");
        assert_eq!(hit_real.reads, vec![ws_real.join("data.txt")]);
        // Change ONLY `ws_sym/data.txt` to "B" while `external/data.txt` stays "A": MUST MISS.
        std::fs::write(ws_sym.join("data.txt"), "B").unwrap();
        assert!(
            cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).is_none(),
            "changing ws_sym/data.txt must invalidate even when external/data.txt still holds A",
        );

        // 2. Portable `parent_rel` recorded in a real directory (`ws_real/Pkg`) must conservatively MISS when reused
        // through a symlinked directory (`ws_sym/Pkg -> external/Pkg`), while still hitting in real directories.
        let prel_key = [42; 32];
        assert!(cache.record(
            &[43; 32],
            &prel_key,
            &art,
            "",
            &[src_read(ws_real.join("data.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        assert!(cache.lookup_in(&prel_key, &src_real, &ws_real, false).is_some());
        assert!(
            cache.lookup_in(&prel_key, &src_sym, &ws_sym, false).is_none(),
            "parent_rel crossing symlinked dir in ws_sym must conservatively miss",
        );

        // 3. An absolute read under `source.parent()` is checked in each checkout's own tree.
        std::fs::write(ws_real.join("Pkg/lit.txt"), "same").unwrap();
        std::fs::write(ws_decoy.join("Pkg/lit.txt"), "same").unwrap();
        let lit_key = [44; 32];
        assert!(cache.record(
            &[45; 32],
            &lit_key,
            &art,
            "",
            &[abs_read(ws_real.join("Pkg/lit.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        assert!(cache.lookup_in(&lit_key, &src_real, &ws_real, false).is_some());
        let other = |cache: &UserCache| cache.lookup_in(&lit_key, &ws_decoy.join("Pkg/M.lean"), &ws_decoy, false);
        assert_eq!(other(&cache).expect("the same file there").reads, [ws_decoy.join("Pkg/lit.txt")]);
        std::fs::write(ws_decoy.join("Pkg/lit.txt"), "other").unwrap();
        assert!(other(&cache).is_none());

        // 4. `ENOENT` probe is recorded (never dropped) and invalidates when the absent file is created.
        let miss_key = [46; 32];
        assert!(cache.record(&[47; 32], &miss_key, &art, "", &[cwd_read(&ws_real, "opt.txt")], &src_real, &ws_real, &build, false));
        let hit_missing = cache.lookup_in(&miss_key, &src_real, &ws_real, false).expect("hit while opt.txt absent");
        assert_eq!(hit_missing.missing_reads, vec![ws_real.join("opt.txt")]);
        std::fs::write(ws_real.join("opt.txt"), "now-present").unwrap();
        assert!(cache.lookup_in(&miss_key, &src_real, &ws_real, false).is_none(), "creating absent file must invalidate");

        // 5. A relative read after `setCurrentDir` is of the file read, not of a decoy at the workspace's root.
        std::fs::create_dir_all(ws_real.join("sub")).unwrap();
        std::fs::write(ws_real.join("sub/data.txt"), "sub-v1").unwrap();
        std::fs::write(ws_real.join("data.txt"), "decoy").unwrap();
        let read = |raw: &str, abs: std::path::PathBuf| ObservedRead { raw: raw.into(), abs, source_relative: false, redirected_from: None };
        for (n, (raw, path)) in [("data.txt", "sub/data.txt"), ("missing-opt.txt", "sub/missing-opt.txt")].into_iter().enumerate() {
            let key = [48 + n as u8; 32];
            assert!(cache.record(&[47; 32], &key, &art, "", &[read(raw, ws_real.join(path))], &src_real, &ws_real, &build, false));
            assert!(cache.lookup_in(&key, &src_real, &ws_real, false).is_some());
            std::fs::write(ws_real.join(path), "sub-v2").unwrap();
            assert!(cache.lookup_in(&key, &src_real, &ws_real, false).is_none(), "{path}");
        }

        // 6. A read that no lookup could check leaves the entry to builds: `lean` elaborates its file again.
        let unchecked = [
            cwd_read(&ws_real, "Pkg"),
            read("data.txt", "data.txt".into()),
        ];
        for (n, read) in unchecked.into_iter().enumerate() {
            let key = [50 + n as u8; 32];
            assert!(cache.record(&[47; 32], &key, &art, "", &[read], &src_real, &ws_real, &build, false));
            let hit = cache.lookup_in(&key, &src_real, &ws_real, false).expect("a build's hit");
            assert!(hit.reads.is_empty() && hit.missing_reads.is_empty());
            let lean = UserCache::open_in(root.clone(), None).for_lean_file(Some(&src_real));
            assert!(lean.lookup_in(&key, &src_real, &ws_real, false).is_none(), "{n}");
        }

        // 7. Wrong path kinds and legacy `[rel, hash]` arrays are rejected by `validate_entry`.
        let decoy_hash = blake3::hash(b"decoy").to_hex().to_string();
        let malformed_reads = [
            serde_json::json!([{"kind": "cwd", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "source_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "parent_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "cwd", "path": "", "hash": decoy_hash}]),
            serde_json::json!([["data.txt", decoy_hash]]),
        ];
        for (idx, bad_reads) in malformed_reads.into_iter().enumerate() {
            let k = [60 + idx as u8; 32];
            cache.write_index(&k, &serde_json::json!({
                "artifact": crate::artifact::hex(&art),
                "messages": "",
                "reads": bad_reads,
            }));
            assert!(cache.lookup_in(&k, &src_real, &ws_real, false).is_none(), "malformed read entry #{idx} must be rejected");
        }
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Settled `(lstat, stat) -> blake3` stamp cache accelerates unchanged settled files while invalidating on
    /// overwrite, truncation, atomic replacement, symlink retargeting, ancestor symlink retargeting, deletion,
    /// and never persisting unsettled files modified within `RACY`.
    #[test]
    fn file_stamp_store_freshness_and_symlink_invalidation() {
        use super::FileStampStore;
        let root = std::env::temp_dir().join(format!("leap-file-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let stamps_dir = root.join("stamps");
        let ws = root.join("ws");
        let dir_a = ws.join("dir_a");
        let dir_b = ws.join("dir_b");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();

        let regular = dir_a.join("mod.olean");
        let other = dir_b.join("mod.olean");
        let link_file = ws.join("link.olean");
        let link_dir = ws.join("sub");
        std::fs::write(&regular, b"original-bytes-v1").unwrap();
        std::fs::write(&other, b"other-bytes-v2").unwrap();
        std::os::unix::fs::symlink(&regular, &link_file).unwrap();
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();

        let h_v1 = blake3::hash(b"original-bytes-v1").to_hex().to_string();
        let h_v2 = blake3::hash(b"other-bytes-v2").to_hex().to_string();

        // 1. Freshly written (<2s) file verifies honestly, but must NOT be persisted into the stamp file.
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(!store.verify_blake3(&regular, &h_v2));
            store.flush();
        }
        assert!(
            !stamps_dir.exists() || std::fs::read_dir(&stamps_dir).unwrap().next().is_none(),
            "racy (<2s) file must not be persisted to stamp cache",
        );

        // 2. Age files back by 10 seconds so they are settled (> RACY), then verify + flush + reload.
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
        for p in [&regular, &other] {
            std::fs::File::options().write(true).open(p).unwrap().set_modified(old_time).unwrap();
        }
        // Set symlink mtime back via `touch -h`? On Linux, symlink mtime is checked too; test regular file first,
        // and test symlink retargeting after verifying via `FileStampStore`.
        let via_link_dir = link_dir.join("mod.olean");
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(store.verify_blake3(&via_link_dir, &h_v1));
            store.flush();
        }
        let reloaded = FileStampStore::open(&stamps_dir, &ws);
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&regular)).is_some(), "settled regular file must persist");
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&via_link_dir)).is_some(), "settled file under symlinked dir must persist");
        assert!(reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v1));

        // 2b. `UserCache::flush_and_release_stamps` drops the in-memory table and lazily reloads it on demand.
        {
            let uc = UserCache {
                store: root.join("artifacts"),
                index: root.join("index"),
                modules: root.join("modules"),
                read_store: root.join("artifacts"),
                read_index: root.join("index"),
                read_modules: root.join("modules"),
                stamps_dir: Some(stamps_dir.clone()),
                keeps_stamps: true,
                file_stamps: std::sync::RwLock::new(None),
                staged: None,
                headers: None,
                lean_file: None,
                bypass_lean_file: false,
                set: std::sync::Mutex::new(None),
            };
            uc.preload_stamps(&ws);
            assert!(uc.file_stamps.read().unwrap().is_some());
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)));
            uc.flush_and_release_stamps();
            assert!(uc.file_stamps.read().unwrap().is_none(), "stamp table must be released before fork");
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)), "released stamp table must reload lazily");
            uc.flush_and_release_stamps();
        }

        // 3. In-place overwrite invalidates cached stamp.
        std::fs::write(&regular, b"overwritten-bytes").unwrap();
        let h_over = blake3::hash(b"overwritten-bytes").to_hex().to_string();
        assert!(!reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&regular, &h_over));

        // 4. Truncation invalidates.
        std::fs::write(&regular, b"short").unwrap();
        assert!(!reloaded.verify_blake3(&regular, &h_over));

        // 5. Atomic replace invalidates even with same length.
        let tmp = dir_a.join("mod.olean.new");
        std::fs::write(&tmp, b"SH0RT").unwrap();
        std::fs::rename(&tmp, &regular).unwrap();
        assert!(!reloaded.verify_blake3(&regular, &blake3::hash(b"short").to_hex()));

        // 6. Ancestor directory symlink retargeting invalidates `via_link_dir`.
        std::fs::remove_file(&link_dir).unwrap();
        std::os::unix::fs::symlink(&dir_b, &link_dir).unwrap();
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v2));

        // 7. Trailing symlink retargeting invalidates `link_file`.
        assert!(reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        std::fs::remove_file(&link_file).unwrap();
        std::os::unix::fs::symlink(&other, &link_file).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        assert!(reloaded.verify_blake3(&link_file, &h_v2));

        // 8. Deletion invalidates.
        std::fs::remove_file(&other).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &h_v2));
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v2));

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Regular-file `metadata`/`pathExists` probes invalidate on deletion and restoration while preserving warm hits,
    /// and replacing a probed file with a directory misses lookup and fails closed on record.
    #[test]
    fn metadata_probe_existing_deleted_restored_and_dir_fail_closed() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let root = std::fs::canonicalize(&root).unwrap();
        let cache = UserCache {
            store: root.join("artifacts"),
            index: root.join("index"),
            modules: root.join("modules"),
            read_store: root.join("artifacts"),
            read_index: root.join("index"),
            read_modules: root.join("modules"),
            stamps_dir: None,
            keeps_stamps: true,
            file_stamps: std::sync::RwLock::new(None),
            staged: None,
            headers: None,
            lean_file: None,
            bypass_lean_file: false,
            set: std::sync::Mutex::new(None),
        };
        let build = root.join("build");
        let ws = root.join("ws");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws.join("App")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_present = write_art(b"artifact-opt-true");
        let art_absent = write_art(b"artifact-opt-false");
        let src = ws.join("App/Opt.lean");
        std::fs::write(&src, "def opt : Bool := true").unwrap();
        let opt = ws.join("App/opt.txt");
        let read = cwd_read(&ws, "App/opt.txt");
        let mod_key = [81; 32];
        let key = [82; 32];

        // 1. Existing file -> record -> warm hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file exists");
        assert_eq!(hit.artifact, art_present);
        assert_eq!(hit.reads, vec![ws.join("App/opt.txt")]);
        assert!(hit.missing_reads.is_empty());

        // 2. Delete file -> miss -> record absent -> warm absent hit.
        std::fs::remove_file(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "deleting probed file must invalidate cache");
        assert!(cache.record(&mod_key, &key, &art_absent, "OPT=false\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_absent = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file remains absent");
        assert_eq!(hit_absent.artifact, art_absent);
        assert!(hit_absent.reads.is_empty());
        assert_eq!(hit_absent.missing_reads, vec![ws.join("App/opt.txt")]);

        // 3. Restore file -> miss -> record present -> warm restored hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "restoring probed file must invalidate absent entry");
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_restored = cache.lookup_in(&key, &src, &ws, false).expect("warm hit after restoring probed file");
        assert_eq!(hit_restored.artifact, art_present);

        // 4. Replace file with directory -> miss; a record of it leaves the directory out of `reads`.
        std::fs::remove_file(&opt).unwrap();
        std::fs::create_dir(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "replacing probed file with directory must invalidate");
        assert!(cache.record(&mod_key, &key, &art_present, "", std::slice::from_ref(&read), &src, &ws, &build, false));
        assert!(cache.lookup_in(&key, &src, &ws, false).is_some_and(|e| e.reads.is_empty()));

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn interface_key_and_repack_preserve_digests_and_observations() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-iface-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let root = std::fs::canonicalize(&root).unwrap();
        let ws = root.join("ws");
        let build = root.join("build");
        let cache = UserCache {
            store: root.join("store"),
            index: root.join("index"),
            modules: root.join("modules"),
            read_store: root.join("store"),
            read_index: root.join("index"),
            read_modules: root.join("modules"),
            stamps_dir: None,
            keeps_stamps: true,
            file_stamps: std::sync::RwLock::new(None),
            staged: None,
            headers: None,
            lean_file: None,
            bypass_lean_file: false,
            set: std::sync::Mutex::new(None),
        };
        for d in [&ws.join("Pkg"), &build, &cache.store, &cache.index, &cache.modules] {
            std::fs::create_dir_all(d).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_old = write_art(b"artifact-v1");
        let art_repacked = write_art(b"artifact-repacked-v2");
        let src = ws.join("Pkg/B.lean");
        std::fs::write(&src, "module\nimport Pkg.A\n").unwrap();
        let extra = ws.join("Pkg/data.txt");
        std::fs::write(&extra, b"hello").unwrap();
        let read = cwd_read(&ws, "Pkg/data.txt");
        let mod_key = [91; 32];
        let exact_old = UserCache::key(&mod_key, &[[1; 32]]);
        let exact_new = UserCache::key(&mod_key, &[[2; 32]]);
        let iface_key = UserCache::interface_key(&mod_key, true, &[7; 32]);
        let digests = crate::build::interface::SelfDigests {
            pub_hash: [11; 32],
            meta_hash: [12; 32],
            all_hash: [13; 32],
            kernel_pub_hash: [14; 32],
        };

        assert!(cache.record_with_interface(
            &mod_key, &exact_old, Some(&iface_key), Some(digests),
            &art_old, "warn\n", std::slice::from_ref(&read), &src, &ws, None, &build,
        ));
        let hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("interface key hits");
        assert_eq!(hit.artifact, art_old);
        assert_eq!(hit.self_digests, Some(digests));
        assert_eq!(hit.messages, "warn\n");
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        assert!(cache.record_repacked(
            &mod_key, &exact_new, &iface_key, &art_old, &art_repacked, &src, &ws, &build, false,
        ));
        let exact_hit = cache.lookup_in(&exact_new, &src, &ws, false).expect("repacked exact key hits");
        assert_eq!(exact_hit.artifact, art_repacked);
        assert_eq!(exact_hit.self_digests, Some(digests));
        assert_eq!(exact_hit.messages, "warn\n");
        assert_eq!(exact_hit.reads, vec![ws.join("Pkg/data.txt")]);
        let iface_hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("refreshed interface key hits");
        assert_eq!(iface_hit.artifact, art_repacked);

        // Mutating the observed read invalidates the repacked exact entry as well.
        std::fs::write(&extra, b"changed").unwrap();
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Source-derived reads inside a package tree (including sibling/path dependencies outside the workspace root,
    /// such as linters reading project metadata files) are stored portably as
    /// `parent_rel`, and out-of-tree fixed reads (like toolchain `cadical`)
    /// are stored as `external_abs` (reusable across worktrees on the same machine, omitted from release packs).
    #[test]
    fn source_derived_package_reads_and_external_abs_reuse_across_worktrees() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let tool_bin = root.join("toolchain/bin/cadical");
        let (wt1, wt2) = (root.join("wt1"), root.join("wt2"));
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            tool_bin.parent().unwrap(),
            &wt1.join("app"),
            &wt1.join("deps/mathlib/Mathlib/Data"),
            &wt1.join("deps/mathlib/scripts"),
            &wt2.join("app"),
            &wt2.join("deps/mathlib/Mathlib/Data"),
            &wt2.join("deps/mathlib/scripts"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(&tool_bin, b"cadical-v1").unwrap();
        for wt in [&wt1, &wt2] {
            std::fs::write(wt.join("deps/mathlib/Mathlib.lean"), "import Mathlib.Data.Foo\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/scripts/forbiddenDirs.json"), "{}\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/Mathlib/Data/Foo.lean"), "def x := 1\n").unwrap();
        }
        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Mathlib.Data.Foo".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"mathlib-foo");

        // 1. Package-relative reads marked `source_relative` (as recorded for `include_str` and verified
        // package-relative reads, including path-deps outside `ws`) hit portably in `wt2` via `parent_rel`.
        let key_hdr = [80; 32];
        let src1 = wt1.join("deps/mathlib/Mathlib/Data/Foo.lean");
        let src2 = wt2.join("deps/mathlib/Mathlib/Data/Foo.lean");
        assert!(cache.record_with_interface(
            &[81; 32],
            &key_hdr,
            None,
            None,
            &art,
            "",
            &[
                src_read(wt1.join("deps/mathlib/Mathlib.lean")),
                src_read(wt1.join("deps/mathlib/scripts/forbiddenDirs.json")),
            ],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
        ));
        let hit2 = cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).expect("portable hit in wt2");
        assert!(!hit2.path_dependent);
        assert!(!hit2.has_external_abs);
        // Editing wt2's `forbiddenDirs.json` invalidates wt2's hit.
        std::fs::write(wt2.join("deps/mathlib/scripts/forbiddenDirs.json"), "{\"a\": []}\n").unwrap();
        assert!(cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).is_none());

        // 2. An in-tree absolute read not marked `source_relative` is checked in each checkout's own tree too, and by its very
        // path when the source spells that out.
        let lit_file = wt1.join("deps/mathlib/scripts/forbiddenDirs.json");
        let src_lit1 = wt1.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let src_lit2 = wt2.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let lit_body = format!("def p := \"{}\"\n", lit_file.display());
        std::fs::write(&src_lit1, &lit_body).unwrap();
        std::fs::write(&src_lit2, &lit_body).unwrap();
        let key_lit = [82; 32];
        assert!(cache.record_with_interface(
            &[83; 32],
            &key_lit,
            None,
            None,
            &art,
            "",
            &[abs_read(lit_file.clone())],
            &src_lit1,
            &wt1.join("app"),
            Some("Mathlib.Data.Lit"),
            &build,
        ));
        assert!(cache.lookup_in(&key_lit, &src_lit1, &wt1.join("app"), false).is_some());
        assert!(cache.lookup_in(&key_lit, &src_lit2, &wt2.join("app"), false).is_none(), "wt2's file is another");
        let lit_text = std::fs::read(&lit_file).unwrap();
        std::fs::write(wt2.join("deps/mathlib/scripts/forbiddenDirs.json"), &lit_text).unwrap();
        assert!(cache.lookup_in(&key_lit, &src_lit2, &wt2.join("app"), false).expect("both files are the same").has_external_abs);
        std::fs::write(&lit_file, "{\"b\": []}\n").unwrap();
        assert!(cache.lookup_in(&key_lit, &src_lit2, &wt2.join("app"), false).is_none(), "the file that the source names has changed");
        std::fs::write(&lit_file, &lit_text).unwrap();
        // Also a source that isn't UTF-8 spells it out, and one that is gone may have.
        let rows = |read: std::path::PathBuf| {
            let files = FileReads { files: vec![abs_read(read)], ..Default::default() };
            let (rows, _, untracked) = super::recorded_reads(&files, &src_lit1, &wt1.join("app"), &[wt1.join("deps/mathlib")]);
            assert!(!untracked && rows.iter().all(|row| row["hash"] == rows[0]["hash"]));
            rows.iter().map(|row| row["kind"].as_str().unwrap().to_owned()).collect::<Vec<_>>()
        };
        std::fs::write(&src_lit1, [lit_body.as_bytes(), b"-- \xff\n"].concat()).unwrap();
        assert_eq!(rows(lit_file.clone()), ["parent_rel", "external_abs"]);
        assert_eq!(rows(tool_bin.clone()), ["external_abs"]);
        std::fs::write(&src_lit1, "def p := 1\n").unwrap();
        assert_eq!(rows(lit_file.clone()), ["parent_rel"]);
        std::fs::remove_file(&src_lit1).unwrap();
        assert_eq!(rows(lit_file.clone()), ["parent_rel", "external_abs"]);
        // Lean code made the path from the source's place: the file of the other checkout doesn't matter.
        let key_made = [86; 32];
        assert!(cache.record_with_interface(
            &[87; 32], &key_made, None, None, &art, "", &[abs_read(lit_file.clone())], &src1, &wt1.join("app"), Some("Mathlib.Data.Foo"), &build,
        ));
        std::fs::remove_file(&lit_file).unwrap();
        assert!(!cache.lookup_in(&key_made, &src2, &wt2.join("app"), false).expect("wt2's file is the same").has_external_abs);
        std::fs::write(&lit_file, &lit_text).unwrap();

        // 3. Out-of-tree fixed binary read (toolchain `cadical`) hits across worktrees with `has_external_abs = true`
        // and invalidates when the binary changes.
        let key_ext = [84; 32];
        assert!(cache.record_with_interface(
            &[85; 32],
            &key_ext,
            None,
            None,
            &art,
            "",
            &[abs_read(tool_bin.clone())],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
        ));
        let ext_hit = cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).expect("cross-worktree hit for toolchain binary");
        assert!(!ext_hit.path_dependent);
        assert!(ext_hit.has_external_abs);
        std::fs::write(&tool_bin, b"cadical-v2").unwrap();
        assert!(cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).is_none());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn canonicalize_sources_matches_per_path_across_symlinks_and_missing() {
        let root = std::env::temp_dir().join(format!("leap-canon-sources-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let dir_a = root.join("real/sub");
        let dir_b = root.join("other");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();
        let link_dir = root.join("link_sub");
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();

        let mut owned = Vec::new();
        for i in 0..10 {
            let f = dir_a.join(format!("Mod{i}.lean"));
            std::fs::write(&f, format!("def x{i} := {i}\n")).unwrap();
            owned.push(f);
        }
        // Symlinked parent directory, symlinked file itself, `..` segment, and missing file.
        owned.push(link_dir.join("Mod0.lean"));
        let link_file = dir_b.join("Alias.lean");
        std::os::unix::fs::symlink(dir_a.join("Mod1.lean"), &link_file).unwrap();
        owned.push(link_file);
        owned.push(dir_a.join("../sub/Mod2.lean"));
        owned.push(dir_a.join("Missing.lean"));
        owned.push(root.join("no_such_dir/Missing.lean"));

        let refs: Vec<&std::path::Path> = owned.iter().map(std::path::PathBuf::as_path).collect();
        let batch = super::canonicalize_sources(&refs);
        assert_eq!(batch.len(), refs.len());
        for (p, got) in refs.iter().zip(batch) {
            let norm = super::normalize_source(p);
            let real = super::canonical_path(&norm);
            assert_eq!(got, (norm, real), "mismatch for {}", p.display());
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn candidate_needs_file_stamps_reflects_hashed_reads_and_stock_files() {
        let root = std::env::temp_dir().join(format!("leap-cand-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.join("cache"), None);
        let build = root.join("build");
        std::fs::create_dir_all(&build).unwrap();
        let src = root.join("M.lean");
        std::fs::write(&src, "def a := 1\n").unwrap();
        let read_file = root.join("data.txt");
        std::fs::write(&read_file, "hello").unwrap();
        let missing_file = root.join("absent.txt");
        let art = *blake3::hash(b"dummy-artifact").as_bytes();
        let art_path = crate::artifact::path(&build, &art);
        std::fs::create_dir_all(art_path.parent().unwrap()).unwrap();
        std::fs::write(&art_path, b"dummy-artifact").unwrap();

        let norm = super::normalize_source(&src);
        let real = super::canonical_path(&norm);
        let ws = super::canonical_path(&root);

        let k_none = [91; 32];
        assert!(cache.record(&[90; 32], &k_none, &art, "", &[], &src, &root, &build, false));
        let c_none = cache.read_candidate(&k_none, &norm, &real, &ws, false, None, None, None).expect("candidate without reads");
        assert!(!c_none.needs_file_stamps());

        let k_miss = [92; 32];
        assert!(cache.record(&[90; 32], &k_miss, &art, "", &[src_read(missing_file)], &src, &root, &build, false));
        let c_miss = cache.read_candidate(&k_miss, &norm, &real, &ws, false, None, None, None).expect("candidate with missing read only");
        assert!(!c_miss.needs_file_stamps());

        let k_read = [93; 32];
        assert!(cache.record(&[90; 32], &k_read, &art, "", &[src_read(read_file)], &src, &root, &build, false));
        let c_read = cache.read_candidate(&k_read, &norm, &real, &ws, false, None, None, None).expect("candidate with hashed read");
        assert!(c_read.needs_file_stamps());

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn stand_in_flag_is_cached_in_index_and_falls_back_to_read_origin() {
        use crate::artifact::{Artifact, Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-origin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let ws = root.join("ws");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src = ws.join("M.lean");
        std::fs::write(&src, "def x := 1\n").unwrap();
        let olean = ws.join("M.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let built_art = mk_art(Origin::Built, b"built");
        let standin_art = mk_art(Origin::StandIn, b"standin");
        let boot_art = mk_art(Origin::Bootstrap, b"boot");

        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &built_art)).unwrap(), Origin::Built);
        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &standin_art)).unwrap(), Origin::StandIn);
        assert_eq!(Artifact::read_origin(&crate::artifact::path(&build, &boot_art)).unwrap(), Origin::Bootstrap);

        let key_built = [90; 32];
        assert!(cache.record(&[91; 32], &key_built, &built_art, "", &[], &src, &ws, &build, false));
        let hit_built = cache.lookup_in(&key_built, &src, &ws, false).unwrap();
        assert_eq!(hit_built.stand_in, Some(false));
        assert!(!super::stand_in(&cache, &hit_built));

        let key_standin = [92; 32];
        assert!(cache.record_stand_in(&[93; 32], &key_standin, &standin_art, "", &src, &ws, &[(olean, olean_hash)], &build));
        let hit_standin = cache.lookup_in(&key_standin, &src, &ws, false).unwrap();
        assert_eq!(hit_standin.stand_in, Some(true));
        assert!(super::stand_in(&cache, &hit_standin));

        // Legacy index entry without `"stand_in"` falls back to `Artifact::read_origin`.
        let key_legacy = [94; 32];
        cache.write_index(&key_legacy, &serde_json::json!({
            "artifact": crate::artifact::hex(&standin_art),
            "messages": "",
            "reads": [],
        }));
        let hit_legacy = cache.lookup_in(&key_legacy, &src, &ws, false).unwrap();
        assert_eq!(hit_legacy.stand_in, None);
        assert!(super::stand_in(&cache, &hit_legacy));

        let _ = std::fs::remove_dir_all(&root);
    }

    /// A lookup, also one that takes only leap's own builds, and the set of a build need no artifact opened whose entry says what they ask.
    #[test]
    fn an_entry_says_what_a_build_needs_of_its_artifact() {
        use crate::artifact::{Artifact, DirectImport, Header, Import, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-facts-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let (build, ws) = (root.join("build"), root.join("ws"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws] { std::fs::create_dir_all(dir).unwrap(); }
        let src = ws.join("M.lean");
        std::fs::write(&src, "def m := 1\n").unwrap();
        let header = Header { module: "M".into(), origin: Origin::Built, base: [1; 32], direct: vec![DirectImport { module: "N".into(), public: true, all: false, meta: true }] };
        let made = |stand_in: bool, body: &[u8]| {
            crate::kernel::recorded::store_for_test(&build, &header, &[Import { module: "N".into(), hash: [2; 32], stand_in }], &[(Section::Constants, body)]).unwrap()
        };
        let (own, over_stock) = (made(false, b"own"), made(true, b"over stock"));
        let directory = Artifact::header(&crate::artifact::path(&build, &own), &own).unwrap().1;
        assert!(cache.record(&[9; 32], &[10; 32], &own, "", &[], &src, &ws, &build, false));
        assert!(cache.record(&[9; 32], &[11; 32], &over_stock, "", &[], &src, &ws, &build, false));

        // The artifact's bytes are gone, its length is not: whoever opens it fails.
        let stored = crate::artifact::path(&cache.store, &own);
        let bytes = std::fs::read(&stored).unwrap();
        let put = |bytes: &[u8]| { std::fs::remove_file(&stored).unwrap(); std::fs::write(&stored, bytes).unwrap(); };
        put(&vec![0; bytes.len()]);
        let hit = cache.lookup_in(&[10; 32], &src, &ws, true).expect("leap's own build over leap's own");
        super::super::deps::keep_facts(hit.sealed.clone().map(|sealed| (own, sealed)).into_iter());
        let kept = super::super::deps::kept_facts(&own).unwrap();
        let kept = kept.facts().unwrap();
        assert_eq!((&kept.header, format!("{:?}", kept.directory)), (&header, format!("{directory:?}")));
        // A file of another length is not what the entry speaks of.
        put(&bytes[..bytes.len() - 1]);
        assert!(cache.lookup_in(&[10; 32], &src, &ws, true).is_none(), "a file cut short");
        put(&bytes);

        // The extensions of the cold entries, which the module data names, are among the facts.
        let cold = crate::kernel::recorded::store_for_test(&build, &header, &[], &[(Section::Module, br#"{"cold_entries_exts":["someExt"]}"#), (Section::ColdEntries, b"cold")]).unwrap();
        assert!(cache.record(&[9; 32], &[19; 32], &cold, "", &[], &src, &ws, &build, false));
        assert_eq!(cache.lookup_in(&[19; 32], &src, &ws, true).unwrap().facts().unwrap().cold_exts.as_deref(), Some(&["someExt".to_string()][..]));

        // What an entry says holds of its very artifact, and only whole: else it says nothing, and the artifact is read.
        let file = |key: u8| cache.index.join(crate::artifact::hex(&[key; 32]));
        let entry = |key: u8| -> serde_json::Value { serde_json::from_slice(&std::fs::read(file(key)).unwrap()).unwrap() };
        let facts = |key: u8| cache.lookup_in(&[key; 32], &src, &ws, false).unwrap().sealed.filter(|sealed| sealed.facts().is_some());
        assert!(facts(10).is_some() && facts(11).is_some());
        let (of_own, of_other) = (entry(10), entry(11));
        let with = |facts: &serde_json::Value| { let mut entry = of_other.clone(); entry["facts"] = facts.clone(); cache.write_index(&[11; 32], &entry); };
        with(&of_own["facts"]);
        assert!(facts(11).is_none(), "the facts of another build of the module");
        assert!(cache.lookup_in(&[11; 32], &src, &ws, true).is_none(), "a build over stock's that claims to be leap's own");
        let text = of_other["facts"].as_str().unwrap().to_owned();
        for (format, is_ours) in [(crate::artifact::FORMAT_DIGEST, true), ("another", false)] {
            let bytes: Vec<u8> = (64..text.len()).step_by(2).map(|at| u8::from_str_radix(&text[at..at + 2], 16).unwrap()).collect();
            with(&format!("{}{}", crate::artifact::hex(&super::Facts::checksum(format, &over_stock, &bytes)), &text[64..]).into());
            assert_eq!(facts(11).is_some(), is_ours, "the same facts, sealed for the format {format}");
        }
        for at in [0, 63, 64, text.len() / 2, text.len() - 1] {
            let mut digits = text.clone().into_bytes();
            digits[at] = if digits[at] == b'0' { b'1' } else { b'0' };
            with(&String::from_utf8(digits).unwrap().into());
            assert!(facts(11).is_none(), "digit {at} changed");
        }
        for short in ["", "0", "00", &text[..text.len() - 2], &text[..64]] {
            with(&short.into());
            assert!(facts(11).is_none(), "cut to {} digits", short.len());
        }
        for no_text in [serde_json::Value::Null, serde_json::json!(false), serde_json::json!(1), serde_json::json!([]), serde_json::json!({})] {
            with(&no_text);
            assert!(facts(11).is_none(), "{no_text}");
        }
        // They speak for themselves on stock's builds, whatever the entry says beside them.
        let mut contrary = of_other.clone();
        contrary["stand_in"] = true.into();
        cache.write_index(&[11; 32], &contrary);
        assert!(!cache.lookup_in(&[11; 32], &src, &ws, false).unwrap().facts().unwrap().is_stand_in());
        with(&of_other["facts"]);
        assert!(facts(11).is_some());

        assert!(cache.lookup_in(&[11; 32], &src, &ws, false).is_some());
        assert!(cache.lookup_in(&[11; 32], &src, &ws, true).is_none(), "a build over stock's");

        // Checked again over other imports, a module gets another artifact, and the entry says what holds of that one.
        let portable = made(false, b"by its interface");
        assert!(cache.record(&[9; 32], &[12; 32], &portable, "", &[], &src, &ws, &build, false));
        assert!(cache.lookup_in(&[12; 32], &src, &ws, true).is_some());
        assert!(cache.record_repacked(&[9; 32], &[13; 32], &[12; 32], &portable, &over_stock, &src, &ws, &build, true));
        assert!(cache.lookup_in(&[13; 32], &src, &ws, false).is_some_and(|hit| hit.artifact == over_stock));
        assert!(cache.lookup_in(&[13; 32], &src, &ws, true).is_none(), "checked again over stock's build");

        // The new artifact cannot be read as the entry is written: nothing that was said of the old one stays.
        let unread = made(true, b"over stock, unread");
        let place = crate::artifact::path(&cache.store, &unread);
        std::fs::write(&place, vec![0; std::fs::metadata(crate::artifact::path(&build, &unread)).unwrap().len() as usize]).unwrap();
        assert!(cache.record(&[9; 32], &[16; 32], &portable, "", &[], &src, &ws, &build, false));
        assert!(cache.record_repacked(&[9; 32], &[17; 32], &[16; 32], &portable, &unread, &src, &ws, &build, true));
        std::fs::remove_file(&place).unwrap();
        std::fs::copy(crate::artifact::path(&build, &unread), &place).unwrap();
        assert!(cache.lookup_in(&[17; 32], &src, &ws, true).is_none(), "the old closure's answer");
        let hit = cache.lookup_in(&[17; 32], &src, &ws, false).unwrap();
        assert!(hit.artifact == unread && hit.facts().is_none(), "what was said of the old artifact");

        // A run that caches apart from the home cache has the new artifact in its own store alone.
        let split = UserCache::open_in(root.join("run"), Some(root.clone()));
        for dir in [&split.store, &split.index, &split.modules] { std::fs::create_dir_all(dir).unwrap(); }
        let apart = made(false, b"apart");
        assert!(split.record(&[9; 32], &[18; 32], &apart, "", &[], &src, &ws, &build, false));
        let entry: serde_json::Value = serde_json::from_slice(&std::fs::read(split.index.join(crate::artifact::hex(&[18; 32]))).unwrap()).unwrap();
        assert!(super::Facts::unseal(entry["facts"].as_str().unwrap(), &apart, std::fs::metadata(crate::artifact::path(&split.store, &apart)).unwrap().len()).unwrap().leap_built, "{entry}");

        // An entry that says nothing of it: the artifact is read.
        cache.write_index(&[14; 32], &serde_json::json!({"artifact": crate::artifact::hex(&portable), "messages": "", "reads": []}));
        assert!(cache.lookup_in(&[14; 32], &src, &ws, true).is_some());
        cache.write_index(&[15; 32], &serde_json::json!({"artifact": crate::artifact::hex(&over_stock), "messages": "", "reads": []}));
        assert!(cache.lookup_in(&[15; 32], &src, &ws, true).is_none());
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn preferred_stand_in_survives_other_workspace_source_build() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-prefer-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache::open_in(root.clone(), None);
        let build = root.join("build");
        let ws_a = root.join("ws-a");
        let ws_b = root.join("ws-b");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = ws_a.join("Header.lean");
        let src_b = ws_b.join("Header.lean");
        std::fs::write(&src_a, "def h := 1\n").unwrap();
        std::fs::write(&src_b, "def h := 1\n").unwrap();
        let olean_a = ws_a.join("Header.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Header".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let built_b = mk_art(Origin::Built, b"built-b");
        let other_hash = [99; 32];

        let (mod_key, key, key_only_standin) = ([41; 32], [42; 32], [43; 32]);
        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "", &src_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));
        assert!(cache.record_stand_in(&mod_key, &key_only_standin, &standin_a, "", &src_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));
        // Workspace B publishes a portable source-built artifact under the same key.
        assert!(cache.record(&mod_key, &key, &built_b, "", &[], &src_b, &ws_b, &build, false));

        let canon_a = super::canonical_path(&ws_a);
        let norm_a = super::normalize_source(&src_a);
        let real_a = super::canonical_path(&norm_a);

        // Without prior preference (e.g. fresh workspace or after `--no-olean`), source-first returns B's portable build.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, None, None, None).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, None, None, None).unwrap().artifact, built_b);

        // With A's prior stand-in preference in mixed mode, A retains its still-valid stand-in.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&standin_a), None, None).unwrap().artifact, standin_a);
        let cand = cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&standin_a), None, None).unwrap();
        assert_eq!(cand.artifact, standin_a);
        assert!(cand.from_stand_in);
        assert_eq!(cache.validate_candidate_ref(&cand, &canon_a).unwrap().artifact, standin_a);

        // Explicit `--no-olean` (`leap_only = true`) ignores the preference and returns B's portable build.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, true, Some(&standin_a), None, None).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, true, Some(&standin_a), None, None).unwrap().artifact, built_b);

        // A stale/mismatched preferred hash prefers B's portable build when present, and still falls back to the
        // valid stand-in when no portable build exists.
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&other_hash), None, None).unwrap().artifact, built_b);
        assert_eq!(cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&other_hash), None, None).unwrap().artifact, built_b);
        assert_eq!(cache.lookup_in_prefer(&key_only_standin, &src_a, &ws_a, false, Some(&other_hash), None, None).unwrap().artifact, standin_a);
        assert_eq!(cache.read_candidate(&key_only_standin, &norm_a, &real_a, &canon_a, false, Some(&other_hash), None, None).unwrap().artifact, standin_a);

        // If A's stock `.olean` changes on disk, Phase 2 validation rejects the stand-in candidate and Phase 4
        // exact lookup falls through cleanly to B's portable source build.
        std::fs::write(&olean_a, b"stock-olean-a-modified").unwrap();
        let stale_cand = cache.read_candidate(&key, &norm_a, &real_a, &canon_a, false, Some(&standin_a), None, None).unwrap();
        assert_eq!(stale_cand.artifact, standin_a);
        assert!(cache.validate_candidate_ref(&stale_cand, &canon_a).is_none());
        assert_eq!(cache.lookup_in_prefer(&key, &src_a, &ws_a, false, Some(&standin_a), None, None).unwrap().artifact, built_b);

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn file_stamp_store_flat_format_and_module_key_for_file_cache_settled_sources() {
        let root = std::env::temp_dir().join(format!("leap-source-key-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let dir_a = ws.join("a");
        let dir_b = ws.join("b");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();
        let src = dir_a.join("Mod.lean");
        let alt = dir_b.join("Mod.lean");
        std::fs::write(&src, b"def x : Nat := 1\n").unwrap();
        std::fs::write(&alt, b"def x : Nat := 2\n").unwrap();
        let link_dir = ws.join("link");
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();
        let via_link = link_dir.join("Mod.lean");

        // Flat codec round-trips and rejects wrong magic or truncated payloads.
        let sample = vec![super::StampEntry {
            path_hash: [3u8; 32],
            file: super::VerifiedFile {
                stat: crate::build::plan_cache::Stamp::from_parts(17, 123_456, 7, 99),
                lstat: crate::build::plan_cache::Stamp::from_parts(18, 123_457, 7, 100),
                hash: [9u8; 32],
            },
        }];
        let encoded = super::encode_stamp_entries(&sample);
        assert_eq!(encoded.len(), super::STAMP_MAGIC.len() + super::STAMP_ENTRY_BYTES);
        assert_eq!(super::decode_stamp_entries(&encoded).as_deref(), Some(sample.as_slice()));
        assert!(super::decode_stamp_entries(&encoded[..encoded.len() - 1]).is_none());
        assert!(super::decode_stamp_entries(b"LFSC0002garbage").is_none());

        let base = [11u8; 32];
        let base2 = [12u8; 32];
        let expected_v1 = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=1", Some("n:abc"));
        let expected_v2 = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 2\n", "opts=1", Some("n:abc"));
        let expected_opts = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=2", Some("n:abc"));
        let expected_nat = UserCache::module_key_with_natives(&base, "Mod", b"def x : Nat := 1\n", "opts=1", None);
        let expected_base = UserCache::module_key_with_natives(&base2, "Mod", b"def x : Nat := 1\n", "opts=1", Some("n:abc"));

        let cache = UserCache::open_in(root.join("cache"), None);
        // Racy (<2s) file computes accurately without persisting to the stamp file.
        assert_eq!(cache.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        cache.flush_and_release_stamps();
        let stamps_dir = root.join("cache").join("file-stamps");
        assert!(!stamps_dir.exists() || std::fs::read_dir(&stamps_dir).unwrap().next().is_none());

        // Settled file (> RACY) persists and reloads across sessions, and stays distinct across settings/native/base.
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
        for p in [&src, &alt] {
            std::fs::File::options().write(true).open(p).unwrap().set_modified(old_time).unwrap();
        }
        assert_eq!(cache.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        assert_eq!(cache.module_key_for_file(&via_link, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        cache.flush_and_release_stamps();

        let reloaded = UserCache::open_in(root.join("cache"), None);
        reloaded.preload_stamps(&ws);
        let key_hash = super::DigestOf::Source.stamp_key(&src);
        let expected_digest = *blake3::hash(b"def x : Nat := 1\n").as_bytes();
        {
            let guard = reloaded.file_stamps.read().unwrap();
            let store = guard.as_ref().unwrap();
            assert_eq!(store.loaded.len(), 2, "only one per-path digest entry per settled file");
            assert_eq!(store.lookup_loaded(&key_hash).map(|v| v.hash), Some(expected_digest));
        }
        // Varying settings, native_key, or base reuses the same single per-path digest entry without adding orphans.
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v1));
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=2", Some("n:abc"), &ws), Some(expected_opts));
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", None, &ws), Some(expected_nat));
        assert_eq!(reloaded.module_key_for_file(&src, &base2, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_base));
        assert!(reloaded.file_stamps.read().unwrap().as_ref().unwrap().dirty.lock().unwrap().is_empty());
        assert!(reloaded.verify_blake3_hash(&src, &expected_digest, Some(&ws)));

        // Editing the file or retargeting an ancestor symlink invalidates the cached module key.
        std::fs::write(&src, b"def x : Nat := 2\n").unwrap();
        assert_eq!(reloaded.module_key_for_file(&src, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v2));
        std::fs::remove_file(&link_dir).unwrap();
        std::os::unix::fs::symlink(&dir_b, &link_dir).unwrap();
        assert_eq!(reloaded.module_key_for_file(&via_link, &base, "Mod", "opts=1", Some("n:abc"), &ws), Some(expected_v2));

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn typed_candidate_read_matches_untyped_lookup_and_rejects_malformed_reads() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-typed-cand-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let build = root.join("build");
        let ws = root.join("ws");
        std::fs::create_dir_all(&ws).unwrap();
        let src = ws.join("A.lean");
        let data = ws.join("data.txt");
        std::fs::write(&src, b"-- a").unwrap();
        std::fs::write(&data, b"payload").unwrap();

        let cache = UserCache::open_in(root.join("cache"), None);
        let hdr = Header { module: "A".into(), origin: Origin::Built, base: [2; 32], direct: Vec::new() };
        let art = crate::kernel::recorded::store_for_test(&build, &hdr, &[], &[(Section::Constants, b"body")]).unwrap();
        let data_hash = blake3::hash(b"payload").to_hex().to_string();
        let canon_ws = super::canonical_path(&ws);
        let norm_src = super::normalize_source(&src);
        let real_src = super::canonical_path(&norm_src);

        // Record a valid portable entry with both an existing read and a missing-read probe.
        let key_ok = [61u8; 32];
        let target = crate::artifact::path(&cache.store, &art);
        super::link(&crate::artifact::path(&build, &art), &target).unwrap();
        cache.write_index(&key_ok, &serde_json::json!({
            "artifact": crate::artifact::hex(&art),
            "messages": "ok",
            "reads": [
                {"kind": "source_rel", "path": "data.txt", "hash": data_hash},
                {"kind": "source_rel", "path": "absent.txt", "hash": serde_json::Value::Null},
            ],
        }));
        let cand = cache.read_candidate(&key_ok, &norm_src, &real_src, &canon_ws, false, None, None, None).unwrap();
        assert!(cand.needs_file_stamps());
        let entry_typed = cache.validate_candidate_ref(&cand, &canon_ws).unwrap();
        let entry_untyped = cache.lookup_in(&key_ok, &src, &ws, false).unwrap();
        assert_eq!(entry_typed.artifact, entry_untyped.artifact);
        assert_eq!(entry_typed.messages, entry_untyped.messages);
        assert_eq!(entry_typed.reads, entry_untyped.reads);
        assert_eq!(entry_typed.missing_reads, entry_untyped.missing_reads);

        // Malformed read items (missing hash, numeric hash, non-object item, bad kind) and null source_path on
        // a portable entry must be rejected identically to `lookup_in`.
        for (idx, bad_entry) in [
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "source_rel", "path": "data.txt"}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "source_rel", "path": "data.txt", "hash": 123}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": ["not-an-object"],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [{"kind": "unknown", "path": "data.txt", "hash": serde_json::Value::Null}],
            }),
            serde_json::json!({
                "artifact": crate::artifact::hex(&art), "messages": "",
                "reads": [], "source_path": serde_json::Value::Null,
            }),
        ].into_iter().enumerate() {
            let k = [70u8 + idx as u8; 32];
            cache.write_index(&k, &bad_entry);
            assert!(cache.lookup_in(&k, &src, &ws, false).is_none(), "untyped case {idx}");
            let typed_ok = cache
                .read_candidate(&k, &norm_src, &real_src, &canon_ws, false, None, None, None)
                .and_then(|c| cache.validate_candidate_ref(&c, &canon_ws))
                .is_some();
            assert!(!typed_ok, "typed case {idx}");
        }

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn normalize_source_fast_path_matches_component_walk() {
        use std::path::{Path, PathBuf};
        let reference = |source: &Path| {
            let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
            let mut out = PathBuf::new();
            for comp in abs.components() {
                if !matches!(comp, std::path::Component::CurDir) {
                    out.push(comp.as_os_str());
                }
            }
            out
        };
        for case in [
            "/",
            "/a",
            "/a/b/c.lean",
            "/a/.hidden/..dots/file.lean",
            "/a/b/",
            "/a//b/c.lean",
            "/a/./b.lean",
            "/a/.",
            "/a/../b.lean",
            "relative/path.lean",
            "./relative.lean",
        ] {
            let p = Path::new(case);
            assert_eq!(super::normalize_source(p), reference(p), "case {case:?}");
        }
    }

    /// A symbolic link at an artifact's place in a store gives way to the artifact.
    #[test]
    fn an_artifact_replaces_a_link_at_its_place() {
        let root = std::env::temp_dir().join(format!("leap-link-replaced-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let (made, elsewhere) = (root.join("made"), root.join("elsewhere"));
        std::fs::write(&made, b"artifact").unwrap();
        std::fs::write(&elsewhere, b"artifact").unwrap();
        for (name, target) in [("link", &elsewhere), ("dangling", &root.join("none"))] {
            let place = root.join(name);
            std::os::unix::fs::symlink(target, &place).unwrap();
            super::link(&made, &place).unwrap();
            assert!(super::regular_file(&place).is_some() && std::fs::read(&place).unwrap() == b"artifact", "{name}");
        }
        assert!(super::regular_file(&elsewhere).is_some(), "what the link named stays");
        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn fetch_keeps_an_existing_artifact_when_the_cache_copy_is_gone() {
        let root = std::env::temp_dir().join(format!("leap-pruned-link-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(&root).unwrap();
        let target = root.join("artifact");
        std::fs::write(&target, b"present").unwrap();
        super::link(&root.join("pruned"), &target).unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"present");

        // Fresh link into a missing parent directory creates the parent and links.
        let src = root.join("src.oleap");
        std::fs::write(&src, b"small").unwrap();
        let nested = root.join("nested/dir/dst.oleap");
        super::link(&src, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"small");

        // A whole (larger) artifact atomically replaces a partial (smaller) one at `nested`.
        let whole = root.join("whole.oleap");
        std::fs::write(&whole, b"larger-whole-artifact").unwrap();
        super::link(&whole, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"larger-whole-artifact");

        // A smaller/equal source does not overwrite an existing whole artifact.
        super::link(&src, &nested).unwrap();
        assert_eq!(std::fs::read(&nested).unwrap(), b"larger-whole-artifact");

        // Missing source with missing target still errors.
        assert!(super::link(&root.join("missing"), &root.join("also-missing")).is_err());

        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn no_interface_entry_skips_iface_key() {
        let root = std::env::temp_dir().join(format!("leap-no-interface-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = super::UserCache::open_in(root.join("cache"), None);
        let build = root.join("build");
        let ws1 = root.join("ws1");
        let ws2 = root.join("ws22");
        let src1 = ws1.join("Proj/Read.lean");
        let src2 = ws2.join("Proj/Read.lean");
        std::fs::create_dir_all(&build).unwrap();
        std::fs::create_dir_all(src1.parent().unwrap()).unwrap();
        std::fs::create_dir_all(src2.parent().unwrap()).unwrap();
        std::fs::write(&src1, b"module\n").unwrap();
        std::fs::write(&src2, b"module\n").unwrap();

        let art = *blake3::hash(b"art-no-iface").as_bytes();
        let art_path = crate::artifact::path(&build, &art);
        std::fs::create_dir_all(art_path.parent().unwrap()).unwrap();
        std::fs::write(&art_path, b"art-no-iface").unwrap();

        let mod_key = [11u8; 32];
        let exact_key = [22u8; 32];
        let iface_key = super::UserCache::interface_key(&mod_key, true, &[33u8; 32]);

        assert!(cache.record_module(
            &mod_key,
            &exact_key,
            Some(&iface_key),
            None,
            &art,
            "",
            &Observed { files: &FileReads::default(), inputs: None, imported: Some(&[("Dep.Foo".to_owned(), [55u8; 32])]), path_dependent: false },
            &src1,
            &ws1,
            Some("Proj.Read"),
            &build,
        ));
        // The entry is found only over a set with the artifact of the dependency module that was imported.
        assert!(cache.lookup_in(&exact_key, &src1, &ws1, false).is_none(), "no set");
        let set = |name: &str, rows: &str| {
            let dir = root.join(name);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("modules.txt"), rows).unwrap();
            dir
        };
        let foo = |hash: [u8; 32]| format!("Init {}\nDep.Foo {}\n", crate::artifact::hex(&[1u8; 32]), crate::artifact::hex(&hash));
        for (name, rows) in [("changed", foo([56u8; 32])), ("without", format!("Init {}\n", crate::artifact::hex(&[1u8; 32])))] {
            cache.over(&set(name, &rows));
            assert!(cache.lookup_in(&exact_key, &src1, &ws1, false).is_none(), "{name}");
        }
        cache.over(&set("same", &foo([55u8; 32])));
        let hit1 = cache.lookup_in(&exact_key, &src1, &ws1, false).expect("exact key hits");
        assert!(hit1.no_interface, "exact entry carries no_interface");
        assert!(cache.lookup_in(&iface_key, &src1, &ws1, false).is_none(), "iface key must not be written");

        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn check_only_cache_isolates_from_builds_and_validates_all_strict_inputs() {
        let temp = crate::cli::TempDir::new("leap-check-only-cache");
        let root = temp.path();
        let cache_dir = root.join("cache");
        let build = root.join("build");
        let ws = root.join("ws");
        std::fs::create_dir_all(&build).unwrap();
        std::fs::create_dir_all(&ws).unwrap();

        let target_a = ws.join("TargetA.lean");
        let target_b = ws.join("TargetB.lean");
        let link_src = ws.join("Link.lean");
        let inc_file = ws.join("data.txt");
        let linter_file = ws.join("lint.cfg");
        std::fs::write(&target_a, b"def x := 1\n").unwrap();
        std::fs::write(&target_b, b"def x := 1\n").unwrap();
        std::os::unix::fs::symlink(&target_a, &link_src).unwrap();
        std::fs::write(&inc_file, b"v1").unwrap();
        std::fs::write(&linter_file, b"l1").unwrap();

        let set_dir = |name: &str, dep_hash: [u8; 32]| {
            let dir = root.join(name);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(
                dir.join("modules.txt"),
                format!("Init {}\nDep.Dyn {}\n", crate::artifact::hex(&[1u8; 32]), crate::artifact::hex(&dep_hash)),
            ).unwrap();
            dir
        };

        let cache = super::UserCache::open_in(cache_dir.clone(), None).for_lean_file(Some(&link_src));
        cache.over(&set_dir("set1", [55u8; 32]));

        let mod_key = [10u8; 32];
        let key = [20u8; 32];
        let key_changed_import = [21u8; 32];
        let reads = FileReads {
            files: vec![abs_read(inc_file.clone())],
            linter_files: vec![abs_read(linter_file.clone())],
            untracked: false,
            path_observed: true,
            dynamic_imports: Some(vec!["Dep.Dyn".to_owned()]),
        };
        let obs = Observed {
            files: &reads,
            inputs: Some("nat-in-1"),
            imported: Some(&[("Dep.Dyn".to_owned(), [55u8; 32])]),
            path_dependent: true,
        };
        assert!(cache.record_check_only(&key, "warning: hello\n", &obs, &link_src, &ws, Some("_standalone")));

        // 1. Repeat hit returns diagnostics and wrote zero files to the artifact store.
        assert_eq!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).as_deref(), Some("warning: hello\n"));
        let store_files = std::fs::read_dir(cache_dir.join("artifacts")).unwrap().count();
        assert_eq!(store_files, 0, "check-only must not write any .oleap artifact");

        // 2. Normal `leap build` lookup and `has_module` ignore check-only entries.
        let build_cache = super::UserCache::open_in(cache_dir.clone(), None);
        build_cache.over(&set_dir("set1", [55u8; 32]));
        assert!(!build_cache.has_module(&mod_key));
        assert!(build_cache.lookup_in(&key, &link_src, &ws, false).is_none());

        // 3. Altering direct import (key) misses.
        assert!(cache.lookup_check_only(&key_changed_import, &link_src, &ws, Some("nat-in-1")).is_none());

        // 4. Altering dynamic dependency misses.
        cache.over(&set_dir("set2", [56u8; 32]));
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_none());
        cache.over(&set_dir("set1", [55u8; 32]));
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_some());

        // 5. Altering include_str file misses.
        std::fs::write(&inc_file, b"v2").unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_none());
        std::fs::write(&inc_file, b"v1").unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_some());

        // 6. Altering linter read misses.
        std::fs::write(&linter_file, b"l2").unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_none());
        std::fs::write(&linter_file, b"l1").unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_some());

        // 7. Retargeting symlink (identical bytes) misses.
        std::fs::remove_file(&link_src).unwrap();
        std::os::unix::fs::symlink(&target_b, &link_src).unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_none());
        std::fs::remove_file(&link_src).unwrap();
        std::os::unix::fs::symlink(&target_a, &link_src).unwrap();
        assert!(cache.lookup_check_only(&key, &link_src, &ws, Some("nat-in-1")).is_some());

        // 8. Prior build -> strict lean miss -> check-only record -> subsequent build keeps original artifact intact.
        let art = *blake3::hash(b"normal-build-art").as_bytes();
        let art_path = crate::artifact::path(&build, &art);
        std::fs::create_dir_all(art_path.parent().unwrap()).unwrap();
        std::fs::write(&art_path, b"normal-build-art").unwrap();
        let untracked_reads = FileReads { untracked: true, ..Default::default() };
        assert!(build_cache.record_module(
            &mod_key,
            &key,
            None,
            None,
            &art,
            "build-msg\n",
            &Observed { files: &untracked_reads, inputs: Some("nat-in-1"), imported: None, path_dependent: false },
            &link_src,
            &ws,
            Some("Link"),
            &build,
        ));
        // Strict `lean` misses normal entry because `untracked == true`.
        assert!(cache.lookup_in(&key, &link_src, &ws, false).is_none());
        // Recording check-only leaves the normal build entry untouched.
        assert!(cache.record_check_only(&key, "lean-msg\n", &obs, &link_src, &ws, Some("Link")));
        let still_there = build_cache.lookup_in(&key, &link_src, &ws, false).expect("prior build entry preserved");
        assert_eq!(still_there.artifact, art);
        assert_eq!(still_there.messages, "build-msg\n");
    }
}
