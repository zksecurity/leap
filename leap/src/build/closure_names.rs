//! Whether the kernel could refuse the imports of a root that waits for it ([`super::checkpoint::waiting_roots`]) because
//! of their names, answered without a kernel.
//!
//! The kernel takes several modules' declarations of one name if they can stand for each other. They can if each is a
//! theorem with the same universe parameters and the same statement, and no name in the statement is itself declared more
//! than once: such copies differ in nothing the kernel compares, whatever the importing module sees. A closure in which
//! every repeated name is of this kind lets its root wait. For any other, and wherever a file can't be read as expected,
//! the root goes to the kernel at once.
//!
//! Names, universe parameters and statements are compared by digests of 128 bits.
//!
//! Nothing is accepted on this answer. It decides when the kernel looks at the root, not whether: an answer that is wrong
//! delays a refusal to the first build that needs the root.
//!
//! Reading every section takes about half a second in a project of some thousand modules, so the names are kept in an index
//! beside the project's set. A build reads the sections that changed since, and only when those are many it writes the index
//! anew.
use crate::artifact::{Artifact, Hash, Section};
use rustc_hash::{FxHashMap, FxHashSet};
use std::path::Path;

/// What a reference to the section's own rows has in place of a slot.
const SELF: u32 = u32::MAX;
const SECTION_MAGIC: &[u8] = b"leap-kernel-section";
const SECTION_VERSION: u32 = 2;

type Read<T> = Result<T, String>;

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, n: usize) -> Read<&'a [u8]> {
        let (bytes, rest) = self.0.split_at_checked(n).ok_or("a kernel section ends early")?;
        self.0 = rest;
        Ok(bytes)
    }

    fn array<const N: usize>(&mut self) -> Read<[u8; N]> { Ok(self.bytes(N)?.try_into().expect("as many bytes")) }

    fn byte(&mut self) -> Read<u8> { Ok(self.array::<1>()?[0]) }

    fn u32(&mut self) -> Read<u32> { Ok(u32::from_le_bytes(self.array()?)) }

    /// The number of entries that follow, each of `width` bytes or more.
    fn count(&mut self, width: usize) -> Read<usize> {
        let n = self.u32()? as usize;
        if n > self.0.len() / width { return Err("a kernel section's table is longer than the section".into()); }
        Ok(n)
    }

    fn blob(&mut self) -> Read<&'a [u8]> { let n = self.count(1)?; self.bytes(n) }

    fn text(&mut self) -> Read<&'a str> { std::str::from_utf8(self.blob()?).map_err(|e| format!("a kernel section's name: {e}")) }

    /// A reference: a slot of the section's modules, or [`SELF`], and a row.
    fn row(&mut self) -> Read<(u32, u32)> { Ok((self.u32()?, self.u32()?)) }

    fn rows(&mut self) -> Read<Vec<(u32, u32)>> { (0..self.count(8)?).map(|_| self.row()).collect() }

    fn own(&mut self) -> Read<usize> {
        let (slot, index) = self.row()?;
        if slot != SELF { return Err("a kernel section's table refers to another module's".into()); }
        Ok(index as usize)
    }

    fn modules(&mut self) -> Read<Vec<(String, Hash)>> { (0..self.count(36)?).map(|_| Ok((self.text()?.to_owned(), self.array()?))).collect() }
}

fn at<T>(table: &[T], index: usize) -> Read<&T> { table.get(index).ok_or_else(|| "a kernel section's reference is out of range".into()) }

/// 128 bits of a structure's bytes, whose parts' lengths its first part determines.
fn digest(parts: &[&[u8]]) -> u128 {
    let mut hasher = blake3::Hasher::new();
    for part in parts { hasher.update(part); }
    u128::from_le_bytes(hasher.finalize().as_bytes()[..16].try_into().expect("16 bytes"))
}

/// The digest of a module's name.
fn module_name(name: &str) -> u128 { digest(&[b"m", name.as_bytes()]) }

/// What a kernel section says of its module: the sections it is over, and what it declares.
struct Summary {
    /// The digest of the section.
    section: Hash,
    imports: Vec<(String, Hash)>,
    slots: Vec<(String, Hash)>,
    declared: Vec<u128>,
}

/// What a kernel section has before its terms.
struct Head<'a> {
    imports: Vec<(String, Hash)>,
    /// The modules that the slots of the section's references are of.
    slots: Vec<(String, Hash)>,
    /// The names of the declarations, by row.
    declared: Vec<u128>,
    names: Vec<u128>,
    levels: Vec<u128>,
    terms: Reader<'a>,
}

fn head(section: &[u8]) -> Read<Head<'_>> {
    let mut r = Reader(section);
    if r.bytes(SECTION_MAGIC.len())? != SECTION_MAGIC || r.u32()? != SECTION_VERSION { return Err("a kernel section of another format".into()); }
    r.bytes(33)?;
    r.blob()?;
    let (imports, slots) = (r.modules()?, r.modules()?);
    let mut names: Vec<u128> = Vec::new();
    for _ in 0..r.count(1)? {
        let tag = r.byte()?;
        names.push(match tag {
            0 => digest(&[b"0"]),
            1 | 2 => {
                let parent = at(&names, r.own()?)?.to_le_bytes();
                let part = if tag == 1 { r.blob()? } else { let n = r.count(4)?; r.bytes(4 * n)? };
                digest(&[&[tag], &parent, part])
            }
            _ => return Err("a kernel section's name of an unknown kind".into()),
        });
    }
    let mut levels: Vec<u128> = Vec::new();
    for _ in 0..r.count(1)? {
        let tag = r.byte()?;
        levels.push(match tag {
            0 => digest(&[b"0"]),
            1 => digest(&[&[tag], &at(&names, r.own()?)?.to_le_bytes()]),
            2 => digest(&[&[tag], &at(&levels, r.own()?)?.to_le_bytes()]),
            3 | 4 => {
                let (a, b) = (r.own()?, r.own()?);
                digest(&[&[tag], &at(&levels, a)?.to_le_bytes(), &at(&levels, b)?.to_le_bytes()])
            }
            _ => return Err("a kernel section's level of an unknown kind".into()),
        });
    }
    let mut declared = Vec::new();
    for _ in 0..r.count(37)? {
        r.byte()?;
        let members = r.count(13)?;
        r.bytes(32)?;
        for _ in 0..members {
            declared.push(*at(&names, r.own()?)?);
            if r.byte()? == 1 { r.u32()?; }
            r.u32()?;
        }
    }
    Ok(Head { imports, slots, declared, names, levels, terms: r })
}

/// What two modules' declarations of one name are compared by.
struct Statement {
    theorem: bool,
    params: Vec<u128>,
    /// The type, with the names it has.
    ty: u128,
    /// The names in it.
    mentions: Vec<u128>,
}

/// A term of a section: its bytes but for the terms in it, the name in it, and those terms.
struct Term { bytes: Vec<u8>, name: Option<u128>, inner: [u32; 3] }

/// Past the next term of a section.
fn skip_term(r: &mut Reader<'_>) -> Read<()> {
    match r.byte()? {
        0 => { r.u32()?; }
        1 => { r.row()?; }
        2 => { r.row()?; let n = r.count(8)?; r.bytes(8 * n)?; }
        3..=5 => { r.bytes(16)?; }
        6 => { r.bytes(24)?; }
        7 => { r.bytes(20)?; }
        8 => { let n = r.count(4)?; r.bytes(4 * n)?; }
        9 => { r.blob()?; }
        _ => return Err("a kernel section's term of an unknown kind".into()),
    }
    Ok(())
}

/// The statements of the declarations `wanted` of a section, by row, whose references `name` tells the name of. Only the
/// terms of these statements are read.
fn statements(head: Head<'_>, name: impl Fn(u32, u32) -> Read<u128>, wanted: &FxHashSet<u32>) -> Read<Vec<(u32, Statement)>> {
    let Head { names, levels, declared, terms: mut r, .. } = head;
    let level = |index: usize| at(&levels, index).map(|l| l.to_le_bytes());
    let mut starts: Vec<&[u8]> = Vec::new();
    for _ in 0..r.count(1)? { starts.push(r.0); skip_term(&mut r)?; }
    // A term's parts come before it.
    let term = |index: u32| -> Read<Term> {
        let mut r = Reader(at(&starts, index as usize)?);
        let tag = r.byte()?;
        let (mut bytes, mut mention, mut inner) = (vec![tag], None, [u32::MAX; 3]);
        match tag {
            0 => bytes.extend(r.u32()?.to_le_bytes()),
            1 => bytes.extend(level(r.own()?)?),
            2 | 7 => {
                let (slot, row) = r.row()?;
                let named = if slot == SELF { *at(&declared, row as usize)? } else { name(slot, row)? };
                bytes.extend(named.to_le_bytes());
                mention = Some(named);
                if tag == 2 {
                    for (slot, index) in r.rows()? {
                        if slot != SELF { return Err("a kernel section's level of another module".into()); }
                        bytes.extend(level(index as usize)?);
                    }
                } else {
                    bytes.extend(r.u32()?.to_le_bytes());
                    inner[0] = r.own()? as u32;
                }
            }
            3..=6 => for child in &mut inner[..if tag == 6 { 3 } else { 2 }] { *child = r.own()? as u32; },
            8 => { let n = r.count(4)?; bytes.extend(r.bytes(4 * n)?); }
            9 => bytes.extend(r.blob()?),
            _ => return Err("a kernel section's term of an unknown kind".into()),
        }
        if inner.iter().any(|&child| child != u32::MAX && child >= index) { return Err("a kernel section's term has a later one in it".into()); }
        Ok(Term { bytes, name: mention, inner })
    };
    let mut out = Vec::new();
    for row in 0..declared.len() as u32 {
        r.bytes(2)?;
        let params = r.rows()?;
        let ty = r.own()?;
        let kind = r.byte()?;
        match kind {
            0 | 2 => {}
            1 => { r.row()?; if r.byte()? == 2 { r.u32()?; } }
            3 => { r.bytes(8)?; r.rows()?; r.bytes(2)?; r.u32()?; r.rows()?; r.row()?; r.row()?; }
            4 => { r.row()?; r.bytes(8)?; }
            5 => { r.bytes(16)?; r.byte()?; r.row()?; for _ in 0..r.count(20)? { r.row()?; r.u32()?; r.row()?; } }
            6 => { r.blob()?; }
            _ => return Err("a kernel section's declaration of an unknown kind".into()),
        }
        let identity = r.byte()?;
        match identity {
            0 => {}
            1 => { r.row()?; }
            2 => { r.bytes(16)?; }
            3 => { r.bytes(8)?; r.rows()?; r.rows()?; r.u32()?; r.bytes(3)?; }
            4 => { r.row()?; r.bytes(9)?; }
            _ => return Err("a kernel section's identity of an unknown kind".into()),
        }
        if !wanted.contains(&row) { continue; }
        let params = params.into_iter().map(|(_, index)| at(&names, index as usize).copied()).collect::<Read<Vec<_>>>()?;
        let (mut left, mut parts, mut mentions) = (vec![ty as u32], std::collections::BTreeMap::new(), Vec::new());
        while let Some(index) = left.pop() {
            if parts.contains_key(&index) { continue; }
            let term = term(index)?;
            mentions.extend(term.name);
            left.extend(term.inner.iter().filter(|&&child| child != u32::MAX));
            parts.insert(index, term);
        }
        let mut digests: FxHashMap<u32, u128> = Default::default();
        for (index, Term { mut bytes, inner, .. }) in parts {
            for child in inner.iter().filter(|&&child| child != u32::MAX) { bytes.extend(digests[child].to_le_bytes()); }
            digests.insert(index, digest(&[&bytes]));
        }
        mentions.sort_unstable();
        mentions.dedup();
        out.push((row, Statement { theorem: kind == 2 && identity == 2, params, ty: digests[&(ty as u32)], mentions }));
    }
    if !r.0.is_empty() { return Err("a kernel section goes on after its declarations".into()); }
    Ok(out)
}

/// The names of an import closure whose root may wait: for each module its name, artifact, kernel section and imports, the
/// name of every declaration by module and row, the declarations by name, and for each repeated name the names in its
/// statement, none of which is repeated.
///
/// It is written only when the whole closure has passed the check. So a repeated name of modules that are all in it as they
/// were needs no comparing again, and a name in a statement can be repeated only by a module that isn't.
///
/// A build reads the head, the tables of modules, and of the two tables of declarations, nearly all of the file, the few
/// blocks it asks for. The head has a digest, and in it one of each of those blocks.
struct Index { file: std::fs::File, head: Vec<u8> }

/// The file's first bytes, with a digest of the rest of the head, and the length of each table.
const INDEX_MAGIC: &[u8; 16] = b"leap-names-0004\n";
const TABLES: usize = 16 + 32;
const FIRST: usize = TABLES + WIDTH.len() * 4;
/// A module's: its name, its artifact, its kernel section, where its imports begin, where its declarations begin.
const MODULE: usize = 16 + 32 + 32 + 4 + 4;
const WIDTH: [usize; 7] = [MODULE, 4, 32, 4, 16, 16, 24];
const MODULES: usize = 0;
const IMPORTS: usize = 1;
const MENTIONED: usize = 2;
/// Where the names with the same first [`BUCKET_BITS`] bits begin in the table by name, and where the last ones end.
const BUCKETS: usize = 3;
/// The digests of the blocks of the tables after it.
const BLOCKS: usize = 4;
const DECLARED: usize = 5;
const BY_NAME: usize = 6;
const BLOCK: usize = 4096;
const BUCKET_BITS: u32 = 14;

fn bucket(name: u128) -> usize { (name >> (u128::BITS - BUCKET_BITS)) as usize }

/// A closure's module, in the order of the index.
struct Module { name: u128, artifact: Hash, section: Hash, imports: Vec<u32>, declared: Vec<u128> }

impl Index {
    fn read(path: &Path) -> Read<Self> {
        use std::os::unix::fs::FileExt;
        let fail = |e: std::io::Error| format!("{}: {e}", path.display());
        let damaged = || format!("{}: a damaged index of names", path.display());
        let file = std::fs::File::open(path).map_err(fail)?;
        let mut first = [0; FIRST];
        file.read_exact_at(&mut first, 0).map_err(fail)?;
        if &first[..16] != INDEX_MAGIC { return Err(damaged()); }
        let mut index = Self { file, head: first.into() };
        let len = index.file.metadata().map_err(fail)?.len();
        let blocks = (index.table(WIDTH.len()) - index.table(DECLARED)).div_ceil(BLOCK);
        if index.table(WIDTH.len()) as u64 != len || index.count(BLOCKS) != blocks || index.count(BUCKETS) != (1 << BUCKET_BITS) + 1 { return Err(damaged()); }
        index.head.resize(index.table(DECLARED), 0);
        index.file.read_exact_at(&mut index.head[FIRST..], FIRST as u64).map_err(fail)?;
        if blake3::hash(&index.head[TABLES..]).as_bytes() != &index.head[16..TABLES] { return Err(damaged()); }
        Ok(index)
    }

    fn u32(&self, at: usize) -> u32 { u32::from_le_bytes(self.head[at..at + 4].try_into().expect("4 bytes")) }

    fn u128(&self, at: usize) -> u128 { u128::from_le_bytes(self.head[at..at + 16].try_into().expect("16 bytes")) }

    fn hash(&self, at: usize) -> Hash { self.head[at..at + 32].try_into().expect("32 bytes") }

    fn count(&self, table: usize) -> usize { self.u32(TABLES + 4 * table) as usize }

    fn table(&self, table: usize) -> usize { FIRST + (0..table).map(|t| self.count(t) * WIDTH[t]).sum::<usize>() }

    fn module(&self, module: usize) -> usize { self.table(MODULES) + module * MODULE }

    /// The entries `entries` of a table of declarations.
    fn entries(&self, table: usize, entries: std::ops::Range<usize>) -> Read<Vec<u8>> {
        use std::os::unix::fs::FileExt;
        if entries.start > entries.end || entries.end > self.count(table) { return Err("a damaged index of names".into()); }
        if entries.is_empty() { return Ok(Vec::new()); }
        let first = self.table(DECLARED);
        let [from, to] = [entries.start, entries.end].map(|entry| self.table(table) - first + entry * WIDTH[table]);
        let block = from / BLOCK;
        let mut bytes = vec![0; (to.div_ceil(BLOCK) * BLOCK).min(self.table(WIDTH.len()) - first) - block * BLOCK];
        self.file.read_exact_at(&mut bytes, (first + block * BLOCK) as u64).map_err(|e| format!("the index of names: {e}"))?;
        for (bytes, block) in bytes.chunks(BLOCK).zip(block..) {
            if digest(&[bytes]) != self.u128(self.table(BLOCKS) + 16 * block) { return Err("a damaged index of names".into()); }
        }
        Ok(bytes[from - block * BLOCK..to - block * BLOCK].to_vec())
    }

    /// Where the entries of `module` are in the table that has the field `field` of a module for their beginning.
    fn range(&self, module: usize, field: usize, table: usize) -> std::ops::Range<usize> {
        let end = if module + 1 == self.count(MODULES) { self.count(table) } else { self.u32(self.module(module + 1) + field) as usize };
        self.u32(self.module(module) + field) as usize..end
    }

    fn imports(&self, module: usize) -> impl Iterator<Item = u32> + '_ {
        let first = self.table(IMPORTS);
        self.range(module, 80, IMPORTS).map(move |i| self.u32(first + 4 * i))
    }

    /// The names that `module` declares, by row.
    fn declared(&self, module: usize) -> Read<Vec<u128>> {
        let bytes = self.entries(DECLARED, self.range(module, 84, DECLARED))?;
        Ok(bytes.chunks_exact(16).map(|name| u128::from_le_bytes(name.try_into().expect("16 bytes"))).collect())
    }

    /// The name of the declaration `row` of `module`.
    fn name(&self, module: usize, row: usize) -> Read<u128> {
        let at = self.range(module, 84, DECLARED).nth(row).ok_or("a kernel section's reference is out of range")?;
        Reader(&self.entries(DECLARED, at..at + 1)?).array().map(u128::from_le_bytes)
    }

    /// The declarations of `name`: module and row.
    fn declarations(&self, name: u128) -> Read<Vec<(u32, u32)>> {
        let first = self.table(BUCKETS) + 4 * bucket(name);
        let mut entries = Reader(&self.entries(BY_NAME, self.u32(first) as usize..self.u32(first + 4) as usize)?);
        let mut found = Vec::new();
        while !entries.0.is_empty() {
            let (declared, module, row) = (u128::from_le_bytes(entries.array()?), entries.u32()?, entries.u32()?);
            if module as usize >= self.count(MODULES) { return Err("a damaged index of names".into()); }
            if declared == name { found.push((module, row)); }
        }
        Ok(found)
    }

    /// The names in statements of repeated names: each with the repeated name.
    fn mentions(&self) -> impl Iterator<Item = (u128, u128)> + '_ {
        let first = self.table(MENTIONED);
        (0..self.count(MENTIONED)).map(move |i| (self.u128(first + 32 * i), self.u128(first + 32 * i + 16)))
    }

    /// The index of `modules`, with the names `mentioned` in the statements of repeated names.
    fn write(path: &Path, modules: &[Module], mentioned: &[(u128, u128)]) -> Read<()> {
        let mut by_name: Vec<(u128, u32, u32)> = modules.iter().zip(0..)
            .flat_map(|(module, m)| module.declared.iter().zip(0..).map(move |(&name, row)| (name, m, row))).collect();
        by_name.sort_unstable();
        let mut buckets = vec![0u32; (1 << BUCKET_BITS) + 1];
        for &(name, _, _) in &by_name { buckets[bucket(name) + 1] += 1; }
        for i in 1..buckets.len() { buckets[i] += buckets[i - 1]; }
        let mut declarations = Vec::with_capacity(by_name.len() * (WIDTH[DECLARED] + WIDTH[BY_NAME]));
        for module in modules { for name in &module.declared { declarations.extend(name.to_le_bytes()); } }
        for (name, module, row) in &by_name { declarations.extend(name.to_le_bytes()); declarations.extend(module.to_le_bytes()); declarations.extend(row.to_le_bytes()); }
        let counts = [modules.len(), modules.iter().map(|m| m.imports.len()).sum(), mentioned.len(), buckets.len(), declarations.len().div_ceil(BLOCK), by_name.len(), by_name.len()];
        let mut bytes = Vec::with_capacity(FIRST + counts.iter().zip(WIDTH).map(|(n, width)| n * width).sum::<usize>());
        bytes.extend(INDEX_MAGIC);
        bytes.extend([0; 32]);
        for count in counts { bytes.extend(u32::try_from(count).map_err(|_| "a closure with too many names to index")?.to_le_bytes()); }
        let (mut import, mut row) = (0u32, 0u32);
        for module in modules {
            bytes.extend(module.name.to_le_bytes());
            bytes.extend(module.artifact);
            bytes.extend(module.section);
            bytes.extend(import.to_le_bytes());
            bytes.extend(row.to_le_bytes());
            import += module.imports.len() as u32;
            row += module.declared.len() as u32;
        }
        for module in modules { for import in &module.imports { bytes.extend(import.to_le_bytes()); } }
        for (repeated, name) in mentioned { bytes.extend(repeated.to_le_bytes()); bytes.extend(name.to_le_bytes()); }
        for first in buckets { bytes.extend(first.to_le_bytes()); }
        for block in declarations.chunks(BLOCK) { bytes.extend(digest(&[block]).to_le_bytes()); }
        let digest = *blake3::hash(&bytes[TABLES..]).as_bytes();
        bytes[16..TABLES].copy_from_slice(&digest);
        bytes.extend(declarations);
        let new = path.with_extension(format!("new-{}", leap_sys::fs::unique_name()));
        std::fs::write(&new, &bytes).and_then(|()| std::fs::rename(&new, path)).map_err(|e| format!("{}: {e}", path.display()))
    }
}

/// A build with more modules than these to read, that the index lacks or has another artifact of, writes the index anew.
/// Writing it takes longer than reading so many sections.
const READ_AGAIN: usize = 32;

/// Whether the names of a root's import closure let it wait for the kernel. `closure` has every module of it with its
/// artifact, which `open` opens. The index at `path` spares reading the modules it has. One that may be damaged goes.
pub(super) fn may_wait(path: &Path, closure: &[(&str, Hash)], open: impl Fn(&Hash) -> Read<Artifact> + Sync) -> Read<bool> {
    let answer = ask(path, closure, open);
    if answer.is_err() { let _ = std::fs::remove_file(path); }
    answer
}

fn ask(path: &Path, closure: &[(&str, Hash)], open: impl Fn(&Hash) -> Read<Artifact> + Sync) -> Read<bool> {
    let index = Index::read(path).ok();
    let indexed: FxHashMap<u128, usize> = index.iter().flat_map(|index| (0..index.count(MODULES)).map(|m| (index.u128(index.module(m)), m))).collect();
    // The closure's modules by their place in it, each with its place in the index if that has this very artifact.
    let place: FxHashMap<u128, u32> = closure.iter().zip(0..).map(|(&(name, _), place)| (module_name(name), place)).collect();
    let mut kept: Vec<Option<usize>> = vec![None; closure.len()];
    let mut to_closure = vec![u32::MAX; indexed.len()];
    if let Some(index) = &index {
        for (&name, &m) in &indexed {
            let Some(&place) = place.get(&name) else { continue };
            if index.hash(index.module(m) + 16) == closure[place as usize].1 { kept[place as usize] = Some(m); to_closure[m] = place; }
        }
    }
    let fresh: Vec<usize> = (0..closure.len()).filter(|&m| kept[m].is_none()).collect();
    if fresh.is_empty() && indexed.len() == closure.len() { return Ok(true); }

    let of = |module: &str| place.get(&module_name(module)).copied().ok_or_else(|| format!("{module} is not in the root's import closure"));
    let summaries = super::par::map(&fresh, |&m| -> Read<Summary> {
        let artifact = open(&closure[m].1)?;
        let (_, _, section) = artifact.place(Section::Kernel).map_err(|e| e.to_string())?;
        let Head { imports, slots, declared, .. } = head(artifact.section(Section::Kernel).map_err(|e| e.to_string())?)?;
        Ok(Summary { section, imports, slots, declared })
    }).into_iter().collect::<Read<Vec<_>>>()?;
    let read: FxHashMap<usize, usize> = fresh.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    let section = |m: usize| match (kept[m], &index) {
        (Some(kept), Some(index)) => index.hash(index.module(kept) + 48),
        _ => summaries[read[&m]].section,
    };
    // An import of a module of the index, whose artifact may be another one now, by its name.
    let import = |index: &Index, j: u32| match to_closure[j as usize] {
        u32::MAX => place.get(&index.u128(index.module(j as usize))).copied().ok_or_else(|| "a module's import is not in the root's import closure".to_owned()),
        place => Ok(place),
    };
    // The kernel takes a section only over the very sections it was made over.
    for summary in &summaries {
        for (module, hash) in summary.imports.iter().chain(&summary.slots) {
            if section(of(module)? as usize) != *hash { return Ok(false); }
        }
    }
    if let Some(index) = &index {
        for &kept in kept.iter().flatten() {
            for j in index.imports(kept).filter(|&j| to_closure[j as usize] == u32::MAX) {
                if index.hash(index.module(j as usize) + 48) != section(import(index, j)? as usize) { return Ok(false); }
            }
        }
    }

    let mut fresh_names: FxHashMap<u128, Vec<(u32, u32)>> = Default::default();
    for (&m, summary) in fresh.iter().zip(&summaries) { for (&name, row) in summary.declared.iter().zip(0..) { fresh_names.entry(name).or_default().push((m as u32, row)); } }
    let declarations = |name: u128| -> Read<Vec<(u32, u32)>> {
        let mut copies = fresh_names.get(&name).cloned().unwrap_or_default();
        if let Some(index) = &index {
            copies.extend(index.declarations(name)?.into_iter().map(|(m, row)| (to_closure[m as usize], row)).filter(|&(m, _)| m != u32::MAX));
        }
        Ok(copies)
    };
    let is_repeated = |copies: &[(u32, u32)]| copies.iter().any(|copy| copy.0 != copies[0].0);
    // The repeated names that a module read now has a declaration of. The others were compared when they were indexed.
    let mut copies: FxHashMap<u128, Vec<(u32, u32)>> = Default::default();
    for &name in fresh_names.keys() {
        let found = declarations(name)?;
        if is_repeated(&found) { copies.insert(name, found); }
    }
    let mut wanted: std::collections::BTreeMap<u32, FxHashSet<u32>> = Default::default();
    for &(m, row) in copies.values().flatten() { wanted.entry(m).or_default().insert(row); }
    let wanted: Vec<(u32, FxHashSet<u32>)> = wanted.into_iter().collect();
    let declared = |m: usize, row: usize| -> Read<u128> {
        match (kept[m], &index) {
            (Some(kept), Some(index)) => index.name(kept, row),
            _ => at(&summaries[read[&m]].declared, row).copied(),
        }
    };
    let compared = super::par::map(&wanted, |(m, rows)| -> Read<Vec<((u32, u32), Statement)>> {
        let artifact = open(&closure[*m as usize].1)?;
        let head = head(artifact.section(Section::Kernel).map_err(|e| e.to_string())?)?;
        let slots = head.slots.iter().map(|(module, _)| of(module)).collect::<Read<Vec<u32>>>()?;
        let name = |slot: u32, row: u32| declared(*at(&slots, slot as usize)? as usize, row as usize);
        Ok(statements(head, name, rows)?.into_iter().map(|(row, statement)| ((*m, row), statement)).collect())
    }).into_iter().collect::<Read<Vec<_>>>()?;
    let statement: FxHashMap<(u32, u32), Statement> = compared.into_iter().flatten().collect();
    let mut mentioned: Vec<(u128, u128)> = Vec::new();
    for (&name, copies) in &copies {
        let statement = |copy: &(u32, u32)| statement.get(copy).ok_or("a declaration that its kernel section lacks");
        let first = statement(&copies[0])?;
        for copy in copies {
            let copy = statement(copy)?;
            if !copy.theorem || copy.params != first.params || copy.ty != first.ty { return Ok(false); }
        }
        mentioned.extend(first.mentions.iter().map(|&mention| (name, mention)));
    }
    let mut looked_up = FxHashSet::default();
    for &(_, mention) in &mentioned {
        if looked_up.insert(mention) && is_repeated(&declarations(mention)?) { return Ok(false); }
    }
    // Nothing in a statement of the index was repeated when it was made: only a module read now can have repeated it since.
    // That matters if the statement's own name is still repeated, by the copies that were compared then.
    for (name, mention) in index.iter().flat_map(Index::mentions).filter(|(name, mention)| fresh_names.contains_key(mention) && !copies.contains_key(name)) {
        if is_repeated(&declarations(mention)?) && is_repeated(&declarations(name)?) { return Ok(false); }
    }
    if index.is_some() && fresh.len() <= READ_AGAIN { return Ok(true); }
    for (name, mention) in index.iter().flat_map(Index::mentions).filter(|(name, _)| !copies.contains_key(name)) {
        if is_repeated(&declarations(name)?) { mentioned.push((name, mention)); }
    }
    mentioned.sort_unstable();
    let modules = closure.iter().enumerate().map(|(m, &(name, artifact))| Ok(match (kept[m], &index) {
        (Some(kept), Some(index)) => Module {
            name: module_name(name), artifact, section: section(m), declared: index.declared(kept)?,
            imports: index.imports(kept).map(|j| import(index, j)).collect::<Read<_>>()?,
        },
        _ => {
            let summary = &summaries[read[&m]];
            Module { name: module_name(name), artifact, section: summary.section, declared: summary.declared.clone(), imports: summary.imports.iter().map(|(module, _)| of(module)).collect::<Read<_>>()? }
        }
    })).collect::<Read<Vec<_>>>()?;
    Index::write(path, &modules, &mentioned)?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use leap_kernel::declaration::{Declaration, Signature};
    use leap_kernel::parse::{artifact as native, Input};
    use leap_kernel::term::{universe_args, Expr, Node, Univ};

    /// A module's name, the modules it imports and its declarations.
    type Source = (&'static str, &'static [&'static str], fn(&mut Input));

    fn constant(k: &mut Input, name: &str) -> Expr {
        let name = k.str_name(0, name);
        let name = k.visible_constant(name);
        k.node(Node::Const(name, universe_args(&[])))
    }

    fn signature(k: &mut Input, name: &str, ty: Expr) -> Signature {
        let name = k.str_name(0, name);
        Signature { name: k.declaration_name(name), params: Vec::new(), ty }
    }

    fn axiom(k: &mut Input, name: &str, ty: Expr) {
        let signature = signature(k, name, ty);
        k.declare(Declaration::Axiom { signature, unsafe_: false }).unwrap();
    }

    fn theorem(k: &mut Input, name: &str, ty: Expr, value: Expr) {
        let signature = signature(k, name, ty);
        k.declare(Declaration::Theorem { signature, value }).unwrap();
    }

    fn application(k: &mut Input, function: &str, argument: &str) -> Expr {
        let (function, argument) = (constant(k, function), constant(k, argument));
        k.node(Node::App(function, argument))
    }

    /// `P Q : Prop`, `h : P`, `F : P → Prop` and `f : ∀ x, F x`.
    fn base(k: &mut Input) {
        let zero = k.level(Univ::Zero);
        let prop = k.node(Node::Sort(zero));
        axiom(k, "P", prop);
        axiom(k, "Q", prop);
        let p = constant(k, "P");
        axiom(k, "h", p);
        let family = k.node(Node::Pi(p, prop));
        axiom(k, "F", family);
        let (family, x) = (constant(k, "F"), k.node(Node::Bound(0)));
        let at_x = k.node(Node::App(family, x));
        let all = k.node(Node::Pi(p, at_x));
        axiom(k, "f", all);
    }

    fn same(k: &mut Input) { let (p, h) = (constant(k, "P"), constant(k, "h")); theorem(k, "same", p, h); }

    /// `same : P` and `other : F same`.
    fn same_and_of_it(k: &mut Input) {
        same(k);
        let (ty, value) = (application(k, "F", "same"), application(k, "f", "same"));
        theorem(k, "other", ty, value);
    }

    /// The artifacts of `sources` in `dir`, by the kernel, and whether it takes a module that imports them all.
    fn build(dir: &Path, sources: &[Source]) -> (Vec<(&'static str, Hash)>, bool) {
        let mut k = Input::new(std::num::NonZeroUsize::MIN);
        let index: FxHashMap<&str, u32> = sources.iter().zip(0..).map(|(source, index)| (source.0, index)).collect();
        for (name, &index) in &index { k.name_native_module(index, name).unwrap(); }
        k.name_native_module(sources.len() as u32, "Root").unwrap();
        let (mut sections, mut artifacts): (Vec<Hash>, Vec<(&str, Hash)>) = Default::default();
        let imports_of = |modules: &mut dyn Iterator<Item = u32>, sections: &[Hash]| -> Vec<native::Import> {
            modules.map(|module| native::Import { module, hash: sections[module as usize] }).collect()
        };
        fn module<'a>(index: u32, name: &'a str, imports: &'a [native::Import]) -> native::Module<'a> {
            native::Module { index, name, toolchain: [0; 32], imports, partial_axioms: &[], expose_all: true, expose_private_of: &[] }
        }
        for &(name, imports, declare) in sources {
            let imports = imports_of(&mut imports.iter().map(|import| index[import]), &sections);
            let module = module(index[name], name, &imports);
            let checkpoint = k.begin_module_artifact(&module).unwrap();
            declare(&mut k);
            let section = k.commit_module_artifact(checkpoint, &module, native::Provenance::Source).unwrap();
            let header = crate::artifact::Header { module: name.into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: Vec::new() };
            artifacts.push((name, crate::kernel::recorded::store_for_test(dir, &header, &[], &[(Section::Kernel, &section.bytes)]).unwrap()));
            sections.push(section.hash);
        }
        let imports = imports_of(&mut (0..sources.len() as u32), &sections);
        (artifacts, k.begin_module_artifact(&module(sources.len() as u32, "Root", &imports)).is_ok())
    }

    struct Closure { dir: std::path::PathBuf }

    impl Closure {
        fn new(test: &str) -> Self {
            let dir = std::env::temp_dir().join(format!("leap-closure-names-{test}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            Self { dir }
        }

        /// What [`may_wait`] says of a root over `sources`, and how many artifacts it opened. The kernel takes every root
        /// that may wait.
        fn ask(&self, sources: &[Source]) -> (Read<bool>, usize) {
            let (artifacts, accepted) = build(&self.dir, sources);
            let opened = std::sync::atomic::AtomicUsize::new(0);
            let answer = may_wait(&self.dir.join("index"), &artifacts, |hash| {
                opened.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                Artifact::open(&self.dir, hash)
            });
            assert!(answer != Ok(true) || accepted, "the kernel refuses a root that may wait");
            (answer, opened.into_inner())
        }
    }

    impl Drop for Closure { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.dir); } }

    const BASE: Source = ("Base", &[], base);

    #[test]
    fn a_name_twice_lets_the_root_wait_only_as_one_theorem() {
        let ask = |test: &str, a: fn(&mut Input), b: fn(&mut Input)| Closure::new(test).ask(&[BASE, ("A", &["Base"], a), ("B", &["Base"], b)]).0;
        assert_eq!(ask("none", same, |_| {}), Ok(true));
        assert_eq!(ask("same", same, same), Ok(true));
        assert_eq!(ask("kind", same, |k| { let p = constant(k, "P"); axiom(k, "same", p); }), Ok(false));
        assert_eq!(ask("type", |k| { let p = constant(k, "P"); axiom(k, "clash", p); }, |k| { let q = constant(k, "Q"); axiom(k, "clash", q); }), Ok(false));
        assert_eq!(ask("statement", same, |k| { let (ty, value) = (application(k, "F", "h"), application(k, "f", "h")); theorem(k, "same", ty, value); }), Ok(false));
        // Each `other` is of its own module's `same`.
        assert_eq!(ask("mention", same_and_of_it, same_and_of_it), Ok(false));
    }

    #[test]
    fn the_index_spares_reading_what_did_not_change() {
        let closure = Closure::new("index");
        let ask = |a: fn(&mut Input), b: fn(&mut Input)| closure.ask(&[BASE, ("A", &["Base"], a), ("B", &["Base"], b)]);
        assert_eq!(ask(same, |_| {}), (Ok(true), 3));
        assert_eq!(ask(same, |_| {}), (Ok(true), 0));
        // `B` changed, and is opened again, like `A`, which has the name too, for its statement.
        assert_eq!(ask(same, same), (Ok(true), 3));
        // The index stays as it is for so few, and with a root that is refused.
        let clash: fn(&mut Input) = |k| { let p = constant(k, "P"); axiom(k, "same", p); };
        assert_eq!(ask(same, clash).0, Ok(false));
        assert_eq!(ask(same, same), (Ok(true), 3));
        assert_eq!(ask(same, |_| {}), (Ok(true), 0));
        // A module fewer, one more, and a damaged index.
        assert_eq!(closure.ask(&[BASE, ("A", &["Base"], same)]), (Ok(true), 0));
        assert_eq!(closure.ask(&[BASE, ("A", &["Base"], same), ("C", &["Base", "A"], |_| {})]), (Ok(true), 1));
        let index = closure.dir.join("index");
        let whole = std::fs::read(&index).unwrap();
        let mut changed = whole.clone();
        changed[FIRST] ^= 1;
        for damaged in [changed, whole[..whole.len() - 1].to_vec(), whole[..FIRST - 1].to_vec(), Vec::new()] {
            std::fs::write(&index, damaged).unwrap();
            assert_eq!(closure.ask(&[BASE, ("A", &["Base"], same)]), (Ok(true), 2));
        }
    }

    #[test]
    fn many_changed_modules_are_indexed_anew() {
        let closure = Closure::new("many");
        let names: Vec<&'static str> = (0..=READ_AGAIN).map(|i| &*format!("M{i}").leak()).collect();
        let ask = |declare: fn(&mut Input), changed: usize| {
            let sources: Vec<Source> = [BASE].into_iter().chain(names.iter().enumerate().map(|(i, &name)| (name, &["Base"][..], if i < changed { declare } else { |_: &mut Input| {} }))).collect();
            closure.ask(&sources)
        };
        assert_eq!(ask(same, 0), (Ok(true), READ_AGAIN + 2));
        // The copies are opened again, each for its statement.
        assert_eq!(ask(same, READ_AGAIN), (Ok(true), 2 * READ_AGAIN));
        assert_eq!(ask(same, READ_AGAIN), (Ok(true), 2 * READ_AGAIN));
        assert_eq!(ask(same, READ_AGAIN + 1), (Ok(true), 2 * (READ_AGAIN + 1)));
        assert_eq!(ask(same, READ_AGAIN + 1), (Ok(true), 0));
    }

    #[test]
    fn a_damaged_index_lets_no_root_wait_that_the_kernel_refuses() {
        let closure = Closure::new("damaged");
        let sources = |b: fn(&mut Input)| [BASE, ("A", &["Base"], same as fn(&mut Input)), ("B", &["Base"], b)];
        let another: fn(&mut Input) = |k| { let q = constant(k, "Q"); axiom(k, "same", q); };
        assert_eq!(closure.ask(&sources(|_| {})).0, Ok(true));
        let path = closure.dir.join("index");
        let whole = std::fs::read(&path).unwrap();
        let declarations = { let index = Index::read(&path).unwrap(); index.table(DECLARED) };
        assert!(declarations < whole.len());
        for at in (0..declarations).step_by(991).chain(declarations..whole.len()) {
            let mut damaged = whole.clone();
            damaged[at] ^= 1;
            std::fs::write(&path, damaged).unwrap();
            assert_ne!(closure.ask(&sources(another)).0, Ok(true), "a damaged byte {at}");
        }
        // The root waits again with an index of its own.
        let mut damaged = whole.clone();
        *damaged.last_mut().unwrap() ^= 1;
        std::fs::write(&path, damaged).unwrap();
        assert!(closure.ask(&sources(same)).0.is_err() && !path.exists());
        assert_eq!(closure.ask(&sources(same)).0, Ok(true));
    }

    #[test]
    fn a_name_in_a_statement_that_is_repeated_later_is_found_by_the_index() {
        let closure = Closure::new("later");
        // Both have `other` of one `same`, `A`'s.
        let of_it: fn(&mut Input) = |k| { let (ty, value) = (application(k, "F", "same"), application(k, "f", "same")); theorem(k, "other", ty, value); };
        let sources: [Source; 5] = [BASE, ("A", &["Base"], same), ("B", &["Base", "A"], of_it), ("C", &["Base", "A"], of_it), ("D", &["Base"], |_| {})];
        assert_eq!(closure.ask(&sources).0, Ok(true));
        let mut later = sources;
        later[4].2 = same;
        assert_eq!(closure.ask(&later).0, Ok(false));
        // Without `C`, `other` is not repeated, and its statement does not matter.
        assert_eq!(closure.ask(&[later[0], later[1], later[2], later[4]]).0, Ok(true));
    }

    #[test]
    fn a_name_that_is_repeated_no_more_may_be_in_a_repeated_statement() {
        let closure = Closure::new("fewer");
        assert_eq!(closure.ask(&[BASE, ("A", &["Base"], same), ("B", &["Base"], same)]).0, Ok(true));
        let of_it: fn(&mut Input) = |k| { let (ty, value) = (application(k, "F", "same"), application(k, "f", "same")); theorem(k, "other", ty, value); };
        let sources: [Source; 5] = [BASE, ("A", &["Base"], same), ("B", &["Base"], |_| {}), ("C", &["Base", "A"], of_it), ("D", &["Base", "A"], of_it)];
        assert_eq!(closure.ask(&sources).0, Ok(true));
    }

    #[test]
    fn modules_over_different_builds_of_one_import_do_not_wait() {
        let closure = Closure::new("builds");
        let old = build(&closure.dir, &[BASE, ("A", &["Base"], same), ("B", &["Base", "A"], |_| {})]).0;
        let new = build(&closure.dir, &[BASE, ("A", &["Base"], |_| {}), ("B", &["Base", "A"], |_| {})]).0;
        let ask = |modules: [(&'static str, Hash); 3]| may_wait(&closure.dir.join("index"), &modules, |hash| Artifact::open(&closure.dir, hash));
        assert_eq!(ask([new[0], new[1], old[2]]), Ok(false));
        assert_eq!(ask([old[0], old[1], old[2]]), Ok(true));
        // Also where the index has the module that is over the other build.
        assert_eq!(ask([old[0], new[1], old[2]]), Ok(false));
        assert!(ask([old[0], old[1], ("X", old[2].1)]).is_ok());
        assert!(may_wait(&closure.dir.join("none"), &[old[1], old[2]], |hash| Artifact::open(&closure.dir, hash)).is_err(), "an import outside the closure");
    }

    #[test]
    fn a_section_cut_short_anywhere_is_an_error() {
        let closure = Closure::new("short");
        let (artifacts, _) = build(&closure.dir, &[BASE, ("A", &["Base"], same_and_of_it)]);
        let artifact = Artifact::open(&closure.dir, &artifacts[1].1).unwrap();
        let section = artifact.section(Section::Kernel).unwrap();
        let read = |bytes: &[u8]| statements(head(bytes)?, |_, _| Ok(0), &FxHashSet::from_iter([0, 1]));
        assert_eq!(read(section).unwrap().len(), 2);
        for end in 0..section.len() { assert!(read(&section[..end]).is_err(), "{end}"); }
        assert!(read(&[section, &[0]].concat()).is_err());
    }
}
