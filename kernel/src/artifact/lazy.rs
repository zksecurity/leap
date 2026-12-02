//! Verified lazy dependency index for kernel artifacts.
//!
//! Building a monolithic `kernel.image` replays every module of a dependency set (e.g., all 9,031 Mathlib modules)
//! eagerly into memory and writes a ~1.8 GiB image to disk even when a workspace module checks only a handful of
//! declarations. Instead, [`build_index`] verifies every dependency's `Section::Kernel` BLAKE3 digest, manifest,
//! direct/referenced import chain, and declared display names in parallel (skipping term and body decoding) and
//! persists a compact ~15 MiB `kernel.index`. [`Input::load_lazy_bootstrap`] registers every dependency as
//! [`InstalledRows::Deferred`], and individual dependency modules replay through the exact same artifact replay path
//! ([`Input::replay_deferred_artifact`]) on demand.

use super::arena::read_nat;
use super::manifest::{Digest, Provenance};
use super::wire::{MAGIC, Reader, Row, SELF_SLOT, VERSION};
use super::{Input, Installed, InstalledRows};
use crate::check::Result as KernelResult;
use crate::env::Environment;
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::num::NonZeroUsize;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const INDEX_MAGIC: &[u8; 8] = b"LEAPKIDX";
const INDEX_VERSION: u32 = 1;
const KERNEL_ABI: &str = env!("KERNEL_BASE_ABI");

/// One dependency module's `Section::Kernel` location and expected direct imports, in topological order.
pub struct LazySectionSpec<'a> {
    pub index: u32,
    pub name: &'a str,
    pub direct: &'a [(u32, Digest)],
    pub hash: Digest,
    pub path: &'a Path,
    pub offset: u64,
    pub len: u64,
}

/// Metadata for one dependency module in a loaded [`LazyIndex`].
pub struct LazyModule {
    pub index: u32,
    pub name: Arc<str>,
    pub hash: Digest,
    pub provenance: Provenance,
    pub direct: Vec<u32>,
    pub referenced: Vec<u32>,
    pub decl_names: Vec<Arc<str>>,
}

/// Verified dependency directory loaded from `kernel.index`.
pub struct LazyIndex {
    pub modules: Vec<LazyModule>,
    by_index: FxHashMap<u32, usize>,
    owners: FxHashMap<Arc<str>, SmallVec<[u32; 1]>>,
    repeated: Vec<(Arc<str>, Vec<u32>)>,
    builtin_owners: Vec<u32>,
}

impl LazyIndex {
    /// Caller module indices referenced by `module`'s `Section::Kernel` manifest.
    pub fn referenced(&self, module: u32) -> &[u32] {
        self.by_index
            .get(&module)
            .map_or(&[], |&pos| self.modules[pos].referenced.as_slice())
    }

    /// Declared display names of `module`.
    pub fn decl_names(&self, module: u32) -> &[Arc<str>] {
        self.by_index
            .get(&module)
            .map_or(&[], |&pos| self.modules[pos].decl_names.as_slice())
    }

    /// Caller module indices declaring display name `name`, in topological order.
    pub fn owners(&self, name: &str) -> &[u32] {
        self.owners.get(name).map_or(&[], SmallVec::as_slice)
    }

    /// Display names declared by more than one module in this dependency set.
    pub fn repeated_owners(&self) -> &[(Arc<str>, Vec<u32>)] {
        &self.repeated
    }

    /// Caller module indices that declare any reserved/builtin/literal/NbE kernel name.
    pub fn builtin_owners(&self) -> &[u32] {
        &self.builtin_owners
    }
}

enum RawName {
    Root,
    Str(Row, String),
    Num(Row, BigUint),
}

struct ScannedModule {
    provenance: Provenance,
    referenced: Vec<(String, Digest)>,
    names: Vec<RawName>,
    decl_rows: Vec<Row>,
}

fn scan_section(
    spec: &LazySectionSpec<'_>,
    mod_info: &FxHashMap<u32, (&str, Digest)>,
    toolchain: Digest,
) -> KernelResult<ScannedModule> {
    let len = usize::try_from(spec.len).map_err(|_| "kernel section length overflow")?;
    let mut bytes = vec![0u8; len];
    let file = File::open(spec.path)
        .map_err(|e| format!("{}: {e}", spec.path.display()))?;
    file.read_exact_at(&mut bytes, spec.offset)
        .map_err(|e| format!("{}: {e}", spec.path.display()))?;
    if *blake3::hash(&bytes).as_bytes() != spec.hash {
        return Err(format!("{}: kernel artifact section hash mismatch", spec.name).into());
    }
    let mut reader = Reader::new(&bytes);
    if reader.bytes(MAGIC.len())? != MAGIC || reader.u32()? != VERSION {
        return Err(format!("{}: unrecognized kernel artifact version", spec.name).into());
    }
    if reader.bytes(32)? != toolchain.as_slice() {
        return Err(format!("{}: kernel artifact toolchain mismatch", spec.name).into());
    }
    let provenance = match reader.byte()? {
        0 => Provenance::Source,
        1 => Provenance::StandIn,
        2 => Provenance::StockBootstrap,
        _ => return Err(format!("{}: invalid kernel artifact provenance", spec.name).into()),
    };
    if reader.text()? != spec.name {
        return Err(format!("{}: kernel artifact module name mismatch", spec.name).into());
    }
    let direct_count = reader.count(36)?;
    if direct_count != spec.direct.len() {
        return Err(format!("{}: kernel artifact direct import count mismatch", spec.name).into());
    }
    for &(dep_idx, dep_hash) in spec.direct {
        let &(expected_name, expected_hash) = mod_info
            .get(&dep_idx)
            .ok_or("kernel artifact direct import is not registered")?;
        if dep_hash != expected_hash {
            return Err(format!("{}: kernel artifact direct import hash mismatch", spec.name).into());
        }
        if reader.text()? != expected_name || reader.bytes(32)? != dep_hash.as_slice() {
            return Err(format!("{}: kernel artifact direct import identity or order mismatch", spec.name).into());
        }
    }
    let ref_count = reader.count(36)?;
    let mut referenced = Vec::with_capacity(ref_count);
    for _ in 0..ref_count {
        let rname = reader.text()?.to_owned();
        let rhash: Digest = reader
            .bytes(32)?
            .try_into()
            .map_err(|_| "invalid reference hash")?;
        referenced.push((rname, rhash));
    }
    // Name table.
    let name_count = reader.count(1)?;
    let mut names = Vec::with_capacity(name_count);
    for _ in 0..name_count {
        match reader.byte()? {
            0 => names.push(RawName::Root),
            1 => {
                let prefix = reader.row()?;
                let s = reader.text()?.to_owned();
                names.push(RawName::Str(prefix, s));
            }
            2 => {
                let prefix = reader.row()?;
                let n = read_nat(&mut reader)?;
                names.push(RawName::Num(prefix, n));
            }
            _ => return Err(format!("{}: invalid kernel artifact name tag", spec.name).into()),
        }
    }
    // Skip levels table (validate tags & row bounds).
    let level_count = reader.count(1)?;
    for _ in 0..level_count {
        match reader.byte()? {
            0 => {}
            1 | 2 => {
                reader.row()?;
            }
            3 | 4 => {
                reader.row()?;
                reader.row()?;
            }
            _ => return Err(format!("{}: invalid kernel artifact universe tag", spec.name).into()),
        }
    }
    // Declaration directory: collect every declared display name row.
    let block_count = reader.count(1)?;
    let mut decl_rows = Vec::new();
    for _ in 0..block_count {
        let group = reader.byte()?;
        if group > 4 || (group == 4 && provenance != Provenance::StockBootstrap) {
            return Err(format!("{}: invalid kernel artifact declaration block", spec.name).into());
        }
        let size = reader.count(13)?;
        if size == 0 || (group == 0 && size != 1) {
            return Err(format!("{}: incorrect kernel artifact block size", spec.name).into());
        }
        let _address = reader.bytes(32)?;
        for _ in 0..size {
            let display = reader.row()?;
            let generated = reader.flag()?;
            if generated {
                let _parent = reader.u32()?;
            }
            let _arity = reader.u32()?;
            decl_rows.push(display);
        }
    }
    Ok(ScannedModule {
        provenance,
        referenced,
        names,
        decl_rows,
    })
}

/// Extract the referenced module names from a `Section::Kernel` manifest without replaying the section.
pub fn section_references(bytes: &[u8]) -> KernelResult<Vec<String>> {
    let mut reader = Reader::new(bytes);
    if reader.bytes(MAGIC.len())? != MAGIC || reader.u32()? != VERSION {
        return Err("unrecognized kernel artifact version".into());
    }
    let _toolchain = reader.bytes(32)?;
    let _provenance = reader.byte()?;
    let _module_name = reader.text()?;
    let direct_count = reader.count(36)?;
    for _ in 0..direct_count {
        let _name = reader.text()?;
        let _hash = reader.bytes(32)?;
    }
    let ref_count = reader.count(36)?;
    let mut out = Vec::with_capacity(ref_count);
    for _ in 0..ref_count {
        out.push(reader.text()?.to_owned());
        let _hash = reader.bytes(32)?;
    }
    Ok(out)
}

/// Verify all dependency `Section::Kernel` sections in parallel and write a compact `kernel.index` to `destination`.
pub fn build_index(
    destination: &Path,
    specs: &[LazySectionSpec<'_>],
    toolchain: Digest,
) -> io::Result<()> {
    let mut mod_info: FxHashMap<u32, (&str, Digest)> = FxHashMap::default();
    let mut pos_by_index: FxHashMap<u32, usize> = FxHashMap::default();
    let mut pos_by_name: FxHashMap<&str, usize> = FxHashMap::default();
    for (pos, spec) in specs.iter().enumerate() {
        if pos_by_index.insert(spec.index, pos).is_some()
            || pos_by_name.insert(spec.name, pos).is_some()
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("duplicate module {} in lazy kernel index", spec.name),
            ));
        }
        mod_info.insert(spec.index, (spec.name, spec.hash));
    }

    // Parallel verification & prefix scan.
    let threads = std::thread::available_parallelism()
        .map(NonZeroUsize::get)
        .unwrap_or(1)
        .min(8)
        .max(1);
    let chunk_size = specs.len().div_ceil(threads).max(1);
    let mut scanned: Vec<Option<ScannedModule>> = (0..specs.len()).map(|_| None).collect();
    let scan_result: std::result::Result<(), String> = std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for (chunk_idx, (spec_chunk, out_chunk)) in specs
            .chunks(chunk_size)
            .zip(scanned.chunks_mut(chunk_size))
            .enumerate()
        {
            let mod_info = &mod_info;
            let _ = chunk_idx;
            handles.push(scope.spawn(move || -> std::result::Result<(), String> {
                for (spec, slot) in spec_chunk.iter().zip(out_chunk.iter_mut()) {
                    let s = scan_section(spec, mod_info, toolchain).map_err(|e| e.to_string())?;
                    *slot = Some(s);
                }
                Ok(())
            }));
        }
        for h in handles {
            h.join().map_err(|_| "lazy kernel index worker panicked".to_string())??;
        }
        Ok(())
    });
    scan_result.map_err(io::Error::other)?;

    // Sequential topological verification of closures and resolution of display names.
    let mut closures: Vec<Vec<u64>> = Vec::with_capacity(specs.len());
    let mut strings: Vec<String> = vec![String::new()]; // 0 = anonymous root
    let mut string_ids: FxHashMap<String, u32> = FxHashMap::default();
    string_ids.insert(String::new(), 0);
    let mut resolved_names: Vec<Vec<u32>> = Vec::with_capacity(specs.len());
    let mut resolved_refs: Vec<Vec<u32>> = Vec::with_capacity(specs.len());
    let mut resolved_decls: Vec<Vec<u32>> = Vec::with_capacity(specs.len());
    let mut provenances: Vec<Provenance> = Vec::with_capacity(specs.len());

    for (pos, (spec, sm_opt)) in specs.iter().zip(scanned.into_iter()).enumerate() {
        let sm = sm_opt.expect("scanned module");
        // Compute transitive closure bitset.
        let mut closure = vec![0u64; pos / 64 + 1];
        closure[pos / 64] |= 1u64 << (pos % 64);
        for &(dep_idx, _) in spec.direct {
            let Some(&dep_pos) = pos_by_index.get(&dep_idx) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: unknown direct import {dep_idx}", spec.name),
                ));
            };
            if dep_pos >= pos {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: direct import {dep_idx} not in topological order", spec.name),
                ));
            }
            for (dst, &src) in closure.iter_mut().zip(&closures[dep_pos]) {
                *dst |= src;
            }
        }

        // Verify referenced imports lie in closure with matching hashes.
        let mut ref_positions = Vec::with_capacity(sm.referenced.len());
        let mut ref_indices = Vec::with_capacity(sm.referenced.len());
        let mut seen_refs = FxHashSet::default();
        for (rname, rhash) in &sm.referenced {
            let Some(&rpos) = pos_by_name.get(rname.as_str()) else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: referenced module {rname} is not registered", spec.name),
                ));
            };
            if rpos >= pos || (closure[rpos / 64] & (1u64 << (rpos % 64))) == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: referenced module {rname} is outside its imports", spec.name),
                ));
            }
            if !seen_refs.insert(rpos) {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: referenced module {rname} is repeated", spec.name),
                ));
            }
            if specs[rpos].hash != *rhash {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: referenced module {rname} hash mismatch", spec.name),
                ));
            }
            ref_positions.push(rpos);
            ref_indices.push(specs[rpos].index);
        }

        // Resolve name table rows to global display-string IDs.
        let mut local_names = Vec::with_capacity(sm.names.len());
        let resolve_row = |row: Row, local: &[u32], ref_positions: &[usize], resolved_names: &[Vec<u32>]| -> io::Result<u32> {
            let id = if row.slot == SELF_SLOT {
                local.get(row.index as usize).copied()
            } else {
                ref_positions
                    .get(row.slot as usize)
                    .and_then(|&rp| resolved_names[rp].get(row.index as usize).copied())
            };
            id.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, format!("{}: name row out of bounds", spec.name)))
        };
        for raw in &sm.names {
            let id = match raw {
                RawName::Root => 0,
                RawName::Str(prefix_row, part) => {
                    let pre_id = resolve_row(*prefix_row, &local_names, &ref_positions, &resolved_names)?;
                    let pre = if pre_id == 0 { None } else { Some(strings[pre_id as usize].as_str()) };
                    let disp = Environment::format_str_part(pre, part);
                    if let Some(&existing) = string_ids.get(&disp) {
                        existing
                    } else {
                        let new_id = u32::try_from(strings.len())
                            .map_err(|_| io::Error::other("lazy kernel index string count overflow"))?;
                        strings.push(disp.clone());
                        string_ids.insert(disp, new_id);
                        new_id
                    }
                }
                RawName::Num(prefix_row, num) => {
                    let pre_id = resolve_row(*prefix_row, &local_names, &ref_positions, &resolved_names)?;
                    let pre = if pre_id == 0 { None } else { Some(strings[pre_id as usize].as_str()) };
                    let disp = Environment::format_num_part(pre, num);
                    if let Some(&existing) = string_ids.get(&disp) {
                        existing
                    } else {
                        let new_id = u32::try_from(strings.len())
                            .map_err(|_| io::Error::other("lazy kernel index string count overflow"))?;
                        strings.push(disp.clone());
                        string_ids.insert(disp, new_id);
                        new_id
                    }
                }
            };
            local_names.push(id);
        }

        let mut decl_ids = Vec::with_capacity(sm.decl_rows.len());
        for &drow in &sm.decl_rows {
            let id = resolve_row(drow, &local_names, &ref_positions, &resolved_names)?;
            if id == 0 {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("{}: anonymous declaration display name", spec.name),
                ));
            }
            decl_ids.push(id);
        }

        closures.push(closure);
        provenances.push(sm.provenance);
        resolved_names.push(local_names);
        resolved_refs.push(ref_indices);
        resolved_decls.push(decl_ids);
    }

    // Compact `strings` down to only the display names actually declared by at least one module.
    let mut decl_strings: Vec<String> = Vec::new();
    let mut remap: FxHashMap<u32, u32> = FxHashMap::default();
    for decls in &mut resolved_decls {
        for id in decls.iter_mut() {
            let next_id = *remap.entry(*id).or_insert_with(|| {
                let idx = decl_strings.len() as u32;
                decl_strings.push(strings[*id as usize].clone());
                idx
            });
            *id = next_id;
        }
    }
    drop((strings, string_ids, resolved_names, closures));

    // Write `kernel.index` atomically.
    let mut temp = destination.as_os_str().to_os_string();
    temp.push(format!(".{}.tmp", std::process::id()));
    let temp = PathBuf::from(temp);
    let file = OpenOptions::new().write(true).create_new(true).open(&temp)?;
    let write_res = (|| -> io::Result<()> {
        let mut w = BufWriter::with_capacity(1 << 20, file);
        let write_u32 = |w: &mut BufWriter<File>, v: u32| w.write_all(&v.to_le_bytes());
        let write_str = |w: &mut BufWriter<File>, s: &str| -> io::Result<()> {
            write_u32(w, u32::try_from(s.len()).map_err(|_| io::Error::other("string length overflow"))?)?;
            w.write_all(s.as_bytes())
        };
        w.write_all(INDEX_MAGIC)?;
        write_u32(&mut w, INDEX_VERSION)?;
        write_str(&mut w, KERNEL_ABI)?;
        w.write_all(&toolchain)?;
        write_u32(&mut w, u32::try_from(decl_strings.len()).map_err(|_| io::Error::other("string count overflow"))?)?;
        for s in &decl_strings {
            write_str(&mut w, s)?;
        }
        write_u32(&mut w, u32::try_from(specs.len()).map_err(|_| io::Error::other("module count overflow"))?)?;
        for (pos, spec) in specs.iter().enumerate() {
            write_u32(&mut w, spec.index)?;
            w.write_all(&spec.hash)?;
            w.write_all(&[match provenances[pos] {
                Provenance::Source => 0,
                Provenance::StandIn => 1,
                Provenance::StockBootstrap => 2,
            }])?;
            write_str(&mut w, spec.name)?;
            write_u32(&mut w, u32::try_from(spec.direct.len()).map_err(|_| io::Error::other("direct count overflow"))?)?;
            for &(d, _) in spec.direct {
                write_u32(&mut w, d)?;
            }
            write_u32(&mut w, u32::try_from(resolved_refs[pos].len()).map_err(|_| io::Error::other("ref count overflow"))?)?;
            for &r in &resolved_refs[pos] {
                write_u32(&mut w, r)?;
            }
            write_u32(&mut w, u32::try_from(resolved_decls[pos].len()).map_err(|_| io::Error::other("decl count overflow"))?)?;
            for &d in &resolved_decls[pos] {
                write_u32(&mut w, d)?;
            }
        }
        w.into_inner().map_err(|e| e.into_error())?.sync_all()?;
        fs::rename(&temp, destination)
    })();
    if write_res.is_err() {
        let _ = fs::remove_file(&temp);
    }
    write_res
}

/// Load a verified [`LazyIndex`] from `path` and check that its modules and hashes match `expected`.
pub fn load_index(
    path: &Path,
    expected: &[(u32, Digest)],
    toolchain: Digest,
) -> io::Result<LazyIndex> {
    let file = File::open(path)?;
    let mut r = BufReader::with_capacity(1 << 20, file);
    let read_u32 = |r: &mut BufReader<File>| -> io::Result<u32> {
        let mut b = [0u8; 4];
        r.read_exact(&mut b)?;
        Ok(u32::from_le_bytes(b))
    };
    let read_str = |r: &mut BufReader<File>| -> io::Result<String> {
        let len = read_u32(r)? as usize;
        let mut b = vec![0u8; len];
        r.read_exact(&mut b)?;
        String::from_utf8(b).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    };
    let mut magic = [0u8; 8];
    r.read_exact(&mut magic)?;
    if &magic != INDEX_MAGIC || read_u32(&mut r)? != INDEX_VERSION {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid kernel.index header"));
    }
    if read_str(&mut r)? != KERNEL_ABI {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "kernel.index ABI mismatch"));
    }
    let mut tc = [0u8; 32];
    r.read_exact(&mut tc)?;
    if tc != toolchain {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "kernel.index toolchain mismatch"));
    }
    let string_count = read_u32(&mut r)? as usize;
    let mut strings: Vec<Arc<str>> = Vec::with_capacity(string_count);
    for _ in 0..string_count {
        strings.push(Arc::from(read_str(&mut r)?));
    }
    let mod_count = read_u32(&mut r)? as usize;
    if mod_count != expected.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "kernel.index module count mismatch"));
    }
    let mut modules = Vec::with_capacity(mod_count);
    let mut by_index = FxHashMap::with_capacity_and_hasher(mod_count, Default::default());
    let mut owners: FxHashMap<Arc<str>, SmallVec<[u32; 1]>> = FxHashMap::default();
    let mut builtin_set = FxHashSet::default();

    for (pos, &(exp_index, exp_hash)) in expected.iter().enumerate() {
        let index = read_u32(&mut r)?;
        let mut hash = [0u8; 32];
        r.read_exact(&mut hash)?;
        if index != exp_index || hash != exp_hash {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "kernel.index section identity mismatch"));
        }
        let mut pb = [0u8; 1];
        r.read_exact(&mut pb)?;
        let provenance = match pb[0] {
            0 => Provenance::Source,
            1 => Provenance::StandIn,
            2 => Provenance::StockBootstrap,
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid provenance in kernel.index")),
        };
        let name: Arc<str> = Arc::from(read_str(&mut r)?);
        let direct_len = read_u32(&mut r)? as usize;
        let mut direct = Vec::with_capacity(direct_len);
        for _ in 0..direct_len {
            direct.push(read_u32(&mut r)?);
        }
        let ref_len = read_u32(&mut r)? as usize;
        let mut referenced = Vec::with_capacity(ref_len);
        for _ in 0..ref_len {
            referenced.push(read_u32(&mut r)?);
        }
        let decl_len = read_u32(&mut r)? as usize;
        let mut decl_names = Vec::with_capacity(decl_len);
        for _ in 0..decl_len {
            let sid = read_u32(&mut r)? as usize;
            let s = strings
                .get(sid)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "kernel.index string id out of bounds"))?
                .clone();
            if crate::synthetic::is_protected_name(&s) {
                builtin_set.insert(index);
            }
            let entry = owners.entry(s.clone()).or_default();
            if entry.last() != Some(&index) {
                entry.push(index);
            }
            decl_names.push(s);
        }
        by_index.insert(index, pos);
        modules.push(LazyModule {
            index,
            name,
            hash,
            provenance,
            direct,
            referenced,
            decl_names,
        });
    }

    let mut repeated = Vec::new();
    for (name, mods) in &owners {
        if mods.len() > 1 {
            repeated.push((name.clone(), mods.to_vec()));
        }
    }
    let mut builtin_owners: Vec<u32> = builtin_set.into_iter().collect();
    builtin_owners.sort_unstable_by_key(|idx| by_index[idx]);

    Ok(LazyIndex {
        modules,
        by_index,
        owners,
        repeated,
        builtin_owners,
    })
}

impl Input {
    /// Create a fresh kernel input over `index` with every dependency module registered as [`InstalledRows::Deferred`].
    pub fn load_lazy_bootstrap(
        index: &LazyIndex,
        toolchain: Digest,
        threads: NonZeroUsize,
    ) -> KernelResult<Input> {
        let mut input = Input::new(threads);
        for m in &index.modules {
            input.restore_bootstrap_module(m.index, &m.name, &m.direct)?;
            input.views.artifacts.insert(
                m.index,
                Arc::new(Installed {
                    name: m.name.clone(),
                    hash: m.hash,
                    toolchain,
                    provenance: m.provenance,
                    direct: m.direct.clone(),
                    rows: InstalledRows::Deferred,
                }),
            );
        }
        Ok(input)
    }

    /// Like [`Input::load_lazy_bootstrap`], as an import root's kernel (`into_root`).
    pub fn load_lazy_bootstrap_root(
        index: &LazyIndex,
        toolchain: Digest,
        threads: NonZeroUsize,
    ) -> KernelResult<Input> {
        Self::load_lazy_bootstrap(index, toolchain, threads).map(Input::into_root)
    }
}
