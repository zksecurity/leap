//! A kernel image as a pack carries it (`kernel.slim`): each section without the prefix it shares with the same section
//! of a base image, the toolchain set's kernel image, which a consumer of the same binary has, and the rest of each
//! section byte-transposed by its records where that compresses better, the registry without the modules that the base's has, by its columns
//! ([`super::columns::encode_registry`]), and the terms by theirs ([`super::columns::encode_terms`]); the hash tables of the names not at all, as
//! they are made again of the names ([`name_tables`]), and of the index of the terms the ranges of terms that it lacks, as it is made again of
//! the others ([`Indexed::index`]); the bytes outside the sections (the header and
//! the sections' padding) as they are. [`rebuild`] makes the image again over the same base, which its BLAKE3 names, and
//! checks the image's BLAKE3.
//!
//! The file, little-endian: `MAGIC`, the base's and the image's BLAKE3, the image's length, the number of sections,
//! then per section its offset in the image, its length, its record width, its offset in the base, the length of the
//! prefix taken from there, the form of the rest and its length in the file; then the bytes outside the sections in order, then each
//! section's rest in order.

use std::io::{Read, Write};
use std::path::Path;

const MAGIC: &[u8; 16] = b"leap-slim-image4";
/// A flat kernel image's envelope (`kernel/src/flat.rs`): its magic, then its version, hash name, fingerprint, length,
/// stamp, declaration count, section count and file length, then a directory of `(id, width, count, offset)` words.
const IMAGE_MAGIC: &[u8; 8] = b"leapbase";
const DIRECTORY: usize = 88;
const SECTION_COUNT: usize = 72;
/// The forms of a section's rest: as it is, byte-transposed, the registry's or the terms' columns, nothing for a table of the names; the ranges of
/// terms that their index lacks (the first and the one past the last, for each), and nothing for where its keys begin.
const PLAIN: usize = 0;
const TRANSPOSED: usize = 1;
const REGISTRY: usize = 2;
const TERMS: usize = 3;
const TABLE: usize = 4;
const INDEX: usize = 5;
const INDEX_TABLE: usize = 6;
/// The places in the directory of the registry and the terms (`BOOTSTRAP` and `PACKED_NODES` in `kernel/src/flat.rs`,
/// counted from 0), and the size of a term's row; of the names and the bytes that theirs are among (`NAMES`, `BYTES`), and of the names' tables, by
/// their keys and as they are shown (`NAME_TABLE`, `DISPLAY_TABLE`).
const REGISTRY_SECTION: usize = 19;
const TERMS_SECTION: usize = 0;
const TERM: usize = 16;
const NAMES_SECTION: usize = 7;
const BYTES_SECTION: usize = 10;
const TABLE_SECTIONS: [usize; 2] = [14, 15];
/// The places of what terms are made of besides (`EXTRA`, `LEVEL_ARGS`, `NATS`, `STRS`), and of their index (`HINTS`, `HINT_TABLE`).
const EXTRA_SECTION: usize = 1;
const LEVELS_SECTION: usize = 2;
const NATS_SECTION: usize = 4;
const STRS_SECTION: usize = 5;
const INDEX_SECTION: usize = 11;
const INDEX_TABLE_SECTION: usize = 12;
/// The size of a name's row, and the most names of an image whose tables are made here: Mathlib's has a million.
const NAME: usize = 32;
const MOST_NAMES: usize = 1 << 24;
/// The most terms of an image whose index is made here: Mathlib's has 42 million. A small slim form can name many more.
const MOST_TERMS: usize = 1 << 27;
/// The most sections and the most bytes of an image that a pack has, which are fewer than the kernel's format allows: a small slim form can name a
/// large image.
const MOST_SECTIONS: usize = 64;
const MOST_BYTES: usize = 4 << 30;
/// The bytes a section's rest is written out in.
const CHUNK: usize = 1 << 20;

/// A section of an image: its offset, length and record width.
#[derive(Clone, Copy)]
struct Section {
    offset: usize,
    len: usize,
    width: usize,
}

/// The sections of the flat kernel image `image`, in the order of its directory, each inside it after its directory.
fn sections(image: &[u8]) -> Result<Vec<Section>, String> {
    let word = |at: usize| -> Result<u64, String> {
        image.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).ok_or_else(|| "a truncated header".to_string())
    };
    if image.get(..8) != Some(IMAGE_MAGIC.as_slice()) { return Err("not a flat kernel image".into()); }
    let count = usize::try_from(word(SECTION_COUNT)?).map_err(|_| "a section count out of range".to_string())?;
    let directory_end = count.checked_mul(32).and_then(|n| n.checked_add(DIRECTORY)).filter(|&end| end <= image.len()).ok_or("a section count out of range")?;
    let mut out = Vec::with_capacity(count);
    for k in 0..count {
        let at = DIRECTORY + 32 * k;
        let (width, n, offset) = (word(at + 8)?, word(at + 16)?, word(at + 24)?);
        let len = width.checked_mul(n).ok_or("a section size out of range")?;
        let (offset, len, width) = (usize::try_from(offset), usize::try_from(len), usize::try_from(width));
        let (Ok(offset), Ok(len), Ok(width)) = (offset, len, width) else { return Err("a section out of range".into()) };
        if width == 0 || offset < directory_end || offset.checked_add(len).is_none_or(|end| end > image.len()) {
            return Err(format!("section {}: out of the image", k + 1));
        }
        out.push(Section { offset, len, width });
    }
    let mut sorted = out.clone();
    sorted.sort_by_key(|s| s.offset);
    if sorted.windows(2).any(|w| w[0].offset + w[0].len > w[1].offset) { return Err("overlapping sections".into()); }
    Ok(out)
}

/// The records of `bytes` (of `width` bytes each) byte-transposed: every record's first byte, then every second byte, ...
fn transpose(bytes: &[u8], width: usize) -> Vec<u8> {
    let n = bytes.len() / width;
    let mut out = Vec::with_capacity(bytes.len());
    for j in 0..width {
        out.extend((0..n).map(|r| bytes[r * width + j]));
    }
    out
}

/// The size of `bytes` compressed as a pack's zstd would at a fast level: what decides whether a section's rest is
/// transposed.
fn compressed_size(bytes: &[u8]) -> Result<u64, String> {
    struct Count(u64);
    impl Write for Count {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> { self.0 += b.len() as u64; Ok(b.len()) }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }
    let mut encoder = zstd::stream::write::Encoder::new(Count(0), 3).map_err(|e| e.to_string())?;
    encoder.window_log(super::dependency_cache::WINDOW_LOG).map_err(|e| e.to_string())?;
    encoder.write_all(bytes).map_err(|e| e.to_string())?;
    Ok(encoder.finish().map_err(|e| e.to_string())?.0)
}

/// The records of `width` bytes whose transposed bytes are `rest` ([`transpose`]), given to `put` piece after piece.
fn transposed_back(rest: &[u8], width: usize, mut put: impl FnMut(&[u8]) -> Result<(), String>) -> Result<(), String> {
    if width == 0 || rest.len() % width != 0 { return Err("a transposed section of partial records".into()); }
    let n = rest.len() / width;
    let mut buf = Vec::with_capacity(CHUNK);
    for r in 0..n {
        buf.extend((0..width).map(|j| rest[j * n + r]));
        if buf.len() >= CHUNK { put(&buf)?; buf.clear(); }
    }
    put(&buf)
}

fn le_bytes(words: &[u64]) -> Vec<u8> { words.iter().flat_map(|w| w.to_le_bytes()).collect() }

/// One step of the hash of a name (the kernel's `storage::mix`).
fn mix(mut h: u64, word: u64) -> u64 {
    h ^= word;
    h = h.wrapping_mul(0x9e3779b97f4a7c15);
    h ^= h >> 31;
    h = h.wrapping_mul(0xbf58476d1ce4e5b9);
    h ^= h >> 29;
    h.wrapping_mul(0x94d049bb133111eb)
}

/// A hash table as an image has it (the kernel's `storage::table`): at the place of a hash its entry's hash and its number from 1, past the
/// taken places, half of all being free. None when it takes more than `steps` steps past taken places, which one of real names does not.
fn hash_table(hashes: &[u32], mut steps: usize) -> Option<Vec<u64>> {
    let places = hashes.len().checked_mul(2)?.checked_next_power_of_two()?.max(16);
    let mut table = vec![0; places];
    for (i, &hash) in hashes.iter().enumerate() {
        let mut at = (u64::from(hash).wrapping_mul(0x9e3779b97f4a7c15) >> 32) as usize & (places - 1);
        while table[at] != 0 {
            steps = steps.checked_sub(1)?;
            at = (at + 1) & (places - 1);
        }
        table[at] = u64::from(hash) << 32 | u64::from(u32::try_from(i).ok()?.checked_add(1)?);
    }
    Some(table)
}

/// A section's bytes in two parts that follow each other: what it shares with the base's and the rest.
type Parts<'a> = [&'a [u8]; 2];

/// The `len` bytes of a section from `at`, which can be in both parts: an image shares as many bytes of its strings with the base's as are the same.
fn bytes_at(section: Parts<'_>, at: usize, len: usize) -> Option<impl Iterator<Item = u8> + '_> {
    let (end, first) = (at.checked_add(len)?, section[0].len());
    let of_first = section[0].get(at.min(first)..end.min(first))?;
    let of_rest = section[1].get(at.saturating_sub(first)..end.saturating_sub(first))?;
    Some(of_first.iter().chain(of_rest).copied())
}

/// `hash` with a `step` for each digit of 32 bits of the number whose bytes are `bytes`, from the lowest to its highest.
fn of_digits(bytes: impl Iterator<Item = u8>, hash: u64, step: impl Fn(u64, u32) -> u64) -> u64 {
    // Zeros count once a digit above them does.
    let digit = |(hash, zeros): (u64, usize), digit: u32| if digit == 0 { (hash, zeros + 1) } else { (step((0..zeros).fold(hash, |h, _| step(h, 0)), digit), 0) };
    let (so_far, last, _) = bytes.fold(((hash, 0), 0u32, 0u32), |(so_far, d, shift), b| {
        let d = d | u32::from(b) << shift;
        if shift == 24 { (digit(so_far, d), 0, 0) } else { (so_far, d, shift + 8) }
    });
    digit(so_far, last).0
}

/// An image's hash tables of its names, by their keys and by how they are shown, made of its sections of names and of bytes, each given in two
/// parts that follow each other, as the kernel writes them. None for sections of no image, or with a name in both parts. They
/// are not trusted to be the kernel's: [`write`] leaves out a table that is the same alone, and [`rebuild`] checks the whole image.
fn name_tables(names: [&[u8]; 2], bytes: [&[u8]; 2]) -> Option<[Vec<u64>; 2]> {
    let count: usize = names.iter().map(|part| part.len() / NAME).sum();
    if count > MOST_NAMES { return None; }
    // An image has each string once, for the record that has it.
    let mut left = bytes[0].len().checked_add(bytes[1].len())?;
    let mut part = |at: &[u32]| {
        let (at, len) = (usize::try_from(u64::from(at[0]) | u64::from(at[1]) << 32).ok()?, at[2] as usize);
        left = left.checked_sub(len)?;
        bytes_at(bytes, at, len)
    };
    let (mut keys, mut shown) = (Vec::with_capacity(count), Vec::with_capacity(count));
    for part_of in names {
        if part_of.len() % NAME != 0 { return None; }
        for record in part_of.chunks_exact(NAME) {
            let words: [u32; 8] = std::array::from_fn(|i| u32::from_le_bytes(record[4 * i..4 * i + 4].try_into().expect("4 bytes")));
            let component = part(&words[2..5])?;
            keys.push(match words[0] {
                0 => 0,
                1 => (component.fold(mix(1, u64::from(words[1])), |h, b| mix(h, u64::from(b))) >> 32) as u32,
                2 => (of_digits(component, mix(2, u64::from(words[1])), |h, d| mix(h, u64::from(d))) >> 32) as u32,
                _ => return None,
            });
            shown.push((part(&words[5..8])?.fold(0, |h, b| mix(h, u64::from(b))) >> 32) as u32);
        }
    }
    // A name of a real image passes fewer than one taken place on average.
    let steps = count.checked_mul(16)?.checked_add(1024)?;
    Some([hash_table(&keys, steps)?, hash_table(&shown, steps)?])
}

/// The record `i` of N words of a section.
fn record<const N: usize>(section: Parts<'_>, i: usize) -> Option<[u32; N]> {
    let at = i.checked_mul(4 * N)?;
    let (part, at) = match at.checked_sub(section[0].len()) { None => (section[0], at), Some(at) => (section[1], at) };
    let bytes = part.get(at..at.checked_add(4 * N)?)?;
    Some(std::array::from_fn(|k| u32::from_le_bytes(bytes[4 * k..4 * k + 4].try_into().expect("4 bytes"))))
}

/// The sections of an image that the index of its terms is made of, and the number of its names.
struct Indexed<'a> {
    terms: Parts<'a>,
    extra: Parts<'a>,
    levels: Parts<'a>,
    nats: Parts<'a>,
    strs: Parts<'a>,
    bytes: Parts<'a>,
    names: usize,
}

/// The index of an image's terms: for each key, in order, the pairs of the low word of a term's hash and the term (`HINTS`), and where each key's
/// pairs begin, with where the last one's end (`HINT_TABLE`), each in parts that follow each other.
struct Index {
    pairs: Vec<Vec<u8>>,
    begins: Vec<Vec<u8>>,
}

/// How many threads make an index, each the part of as many keys.
const INDEXERS: usize = 4;

impl Indexed<'_> {
    fn count(&self) -> usize { self.terms.iter().map(|part| part.len() / TERM).sum() }

    /// Whether an index is made of them: of whole terms, and no more terms and names than [`rebuild`] takes.
    fn is_taken(&self) -> bool { self.count() <= MOST_TERMS && self.names <= MOST_NAMES && self.terms.iter().all(|part| part.len() % TERM == 0) }

    /// How many keys the index has: a term's first child, a constant's name past the terms, and one for all others (the kernel's `hint_index`).
    fn keys(&self) -> Option<usize> { self.count().checked_add(self.names)?.checked_add(1).filter(|&keys| u32::try_from(keys).is_ok()) }

    /// The key of the term `term`.
    fn key(&self, [a, _, _, meta]: [u32; 4]) -> Option<usize> {
        let (a, count) = (a as usize, self.count());
        match meta as u8 {
            4..=8 => (a < count).then_some(a),
            3 => (a < self.names).then_some(count + a),
            0..=2 | 9 | 10 => Some(count + self.names),
            _ => None,
        }
    }

    /// The hash of the term `term` (the kernel's `verified_node_eq::fingerprint`). It takes from `left` what it reads of lists and strings.
    fn hash(&self, [a, b, _, meta]: [u32; 4], left: &mut usize) -> Option<u64> {
        let kind = meta as u8;
        let step = |h: u64, word: u32| h.wrapping_mul(0xf1357aea2e62a9c5).wrapping_add(u64::from(word));
        let of = |words: &[u32]| words.iter().fold(u64::from(kind) + 1, |h, &w| step(h, w));
        Some(match kind {
            0..=2 => of(&[a]),
            3 if b == 0 => of(&[a]),
            3 if b >> 31 == 1 => of(&[a, b & !(1 << 31)]),
            3 => {
                let at = b as usize - 1;
                let [len] = record(self.levels, at)?;
                *left = left.checked_sub(len as usize)?;
                (1..=len as usize).try_fold(of(&[a]), |h, i| record(self.levels, at.checked_add(i)?).map(|[level]| step(h, level)))?
            }
            4..=6 => of(&[a, b]),
            7 => { let [value, body] = record(self.extra, b as usize)?; of(&[a, value, body]) }
            8 => { let [name, field] = record(self.extra, b as usize)?; of(&[name, field, a]) }
            9 | 10 => {
                let [low, high, len]: [u32; 3] = record(if kind == 9 { self.nats } else { self.strs }, a as usize)?;
                let (at, len) = (usize::try_from(u64::from(low) | u64::from(high) << 32).ok()?, len as usize);
                *left = left.checked_sub(len)?;
                let bytes = bytes_at(self.bytes, at, len)?;
                if kind == 9 { of_digits(bytes, of(&[]), step) } else { bytes.fold(of(&[]), |h, b| step(h, u32::from(b))) }
            }
            _ => return None,
        })
    }

    /// The index of the terms but those in the ranges `without`, which are in order. None for sections of no image. As [`name_tables`] it is not trusted to
    /// be the kernel's.
    fn index(&self, without: &[std::ops::Range<u32>]) -> Option<Index> {
        if !self.is_taken() { return None; }
        let keys = self.keys()?;
        let each = keys.div_ceil(INDEXERS);
        let ranges: Vec<_> = (0..INDEXERS).map(|i| (i * each).min(keys)..((i + 1) * each).min(keys)).collect();
        let parts = super::par::map(&ranges, |range| self.index_of(range.clone(), without)).into_iter().collect::<Option<Vec<_>>>()?;
        let mut index = Index { pairs: Vec::new(), begins: Vec::new() };
        let mut before = 0u32;
        for (pairs, mut begins) in parts {
            for begin in begins.chunks_exact_mut(4) {
                let own = u32::from_le_bytes((&*begin).try_into().expect("4 bytes"));
                begin.copy_from_slice(&before.checked_add(own)?.to_le_bytes());
            }
            before = before.checked_add(u32::try_from(pairs.len() / 8).ok()?)?;
            index.pairs.push(pairs);
            index.begins.push(begins);
        }
        index.begins.push(before.to_le_bytes().to_vec());
        Some(index)
    }

    /// The pairs of [`Indexed::index`] of the keys `keys`, and where each of these begins among them.
    fn index_of(&self, keys: std::ops::Range<usize>, without: &[std::ops::Range<u32>]) -> Option<(Vec<u8>, Vec<u8>)> {
        // The terms with a key among `keys`, each with its key's place there.
        let each = |found: &mut dyn FnMut(usize, u32, [u32; 4]) -> Option<()>| -> Option<()> {
            let mut without = without.iter().peekable();
            for (id, row) in self.terms.iter().flat_map(|part| part.chunks_exact(TERM)).enumerate() {
                let id = u32::try_from(id).ok()?;
                while without.next_if(|w| w.end <= id).is_some() {}
                if without.peek().is_some_and(|w| w.contains(&id)) { continue; }
                let term = std::array::from_fn(|k| u32::from_le_bytes(row[4 * k..4 * k + 4].try_into().expect("4 bytes")));
                let key = self.key(term)?;
                if keys.contains(&key) { found(key - keys.start, id, term)?; }
            }
            Some(())
        };
        let mut begins = vec![0u32; keys.len() + 1];
        each(&mut |key, _, _| { begins[key + 1] += 1; Some(()) })?;
        for k in 1..begins.len() { begins[k] += begins[k - 1]; }
        let mut pairs = vec![(0u32, 0u32); *begins.last().expect("an end") as usize];
        let mut next = begins.clone();
        // An image has each list and each string once, for the term that has it; a term of a hash's low word that others have is hashed twice.
        let once = self.levels.iter().map(|part| part.len() / 4).sum::<usize>().checked_add(self.bytes.iter().map(|part| part.len()).sum())?;
        let mut left = once.checked_mul(2)?;
        each(&mut |key, id, term| {
            pairs[next[key] as usize] = (self.hash(term, &mut left)? as u32, id);
            next[key] += 1;
            Some(())
        })?;
        for k in 0..keys.len() {
            let of_key = &mut pairs[begins[k] as usize..begins[k + 1] as usize];
            if of_key.len() < 2 { continue; }
            // By the low word, then the whole hash, then the newest first.
            of_key.sort_unstable_by_key(|&(low, id)| (low, !id));
            for same in of_key.chunk_by_mut(|x, y| x.0 == y.0).filter(|same| same.len() > 1) {
                let mut hashed = same.iter().map(|&(_, id)| Some((self.hash(record(self.terms, id as usize)?, &mut left)?, !id))).collect::<Option<Vec<_>>>()?;
                hashed.sort_unstable();
                for (pair, (_, id)) in same.iter_mut().zip(hashed) { pair.1 = !id; }
            }
        }
        begins.pop();
        Some((pairs.iter().flat_map(|&(low, id)| [low, id]).flat_map(u32::to_le_bytes).collect(), begins.into_iter().flat_map(u32::to_le_bytes).collect()))
    }
}

/// The terms that the index of the flat kernel image `image` with the sections `own` lacks, when it is as it is made here but for them.
fn not_indexed(image: &[u8], own: &[Section]) -> Option<Vec<std::ops::Range<u32>>> {
    let of = |k: usize| own.get(k).map(|s| &image[s.offset..s.offset + s.len]);
    let parts = |k: usize| Some([of(k)?, &[][..]]);
    let (pairs, begins) = (of(INDEX_SECTION)?, of(INDEX_TABLE_SECTION)?);
    let indexed = Indexed {
        terms: parts(TERMS_SECTION)?, extra: parts(EXTRA_SECTION)?, levels: parts(LEVELS_SECTION)?, nats: parts(NATS_SECTION)?, strs: parts(STRS_SECTION)?,
        bytes: parts(BYTES_SECTION)?, names: of(NAMES_SECTION)?.len() / NAME,
    };
    if !indexed.is_taken() { return None; }
    let mut has = vec![false; indexed.count()];
    for pair in pairs.chunks_exact(8) { *has.get_mut(u32::from_le_bytes(pair[4..].try_into().expect("4 bytes")) as usize)? = true; }
    let (mut without, mut at) = (Vec::new(), 0u32);
    for same in has.chunk_by(|x, y| x == y) {
        let end = at + u32::try_from(same.len()).ok()?;
        if !same[0] { without.push(at..end); }
        at = end;
    }
    let made = indexed.index(&without)?;
    (made.pairs.concat() == pairs && made.begins.concat() == begins).then_some(without)
}

/// Write the slim form of the flat kernel image `image` over the base image `base` to `out`.
pub(crate) fn write(image: &[u8], base: &[u8], out: &mut impl Write) -> Result<(), String> {
    let own = sections(image)?;
    let theirs = sections(base)?;
    if image.len() > MOST_BYTES || own.len() > MOST_SECTIONS { return Err(format!("an image of {} bytes in {} sections, more than a pack takes", image.len(), own.len())); }
    if own.len() != theirs.len() { return Err("the image and the toolchain image have different sections".into()); }
    let mut entries = Vec::with_capacity(own.len());
    let mut rests = Vec::with_capacity(own.len());
    let of = |k: usize| own.get(k).map(|s| [&image[s.offset..s.offset + s.len], &[]]);
    let tables = of(NAMES_SECTION).zip(of(BYTES_SECTION)).and_then(|(names, bytes)| name_tables(names, bytes)).map(|tables| tables.map(|t| le_bytes(&t)));
    let not_indexed = not_indexed(image, &own);
    for (k, (s, b)) in own.iter().zip(&theirs).enumerate() {
        let (mine, from) = (&image[s.offset..s.offset + s.len], &base[b.offset..b.offset + b.len]);
        if let Some(i) = TABLE_SECTIONS.iter().position(|&t| t == k) && tables.as_ref().is_some_and(|tables| tables[i] == mine) {
            entries.push([s.offset, s.len, s.width, b.offset, 0, TABLE, 0]);
            rests.push(Vec::new());
            continue;
        }
        if let (INDEX_SECTION | INDEX_TABLE_SECTION, Some(lacking)) = (k, &not_indexed) {
            let (form, rest) = if k == INDEX_SECTION { (INDEX, lacking.iter().flat_map(|range| [range.start, range.end]).flat_map(u32::to_le_bytes).collect()) } else { (INDEX_TABLE, Vec::new()) };
            entries.push([s.offset, s.len, s.width, b.offset, 0, form, rest.len()]);
            rests.push(rest);
            continue;
        }
        if let Some(columns) = (k == REGISTRY_SECTION).then(|| super::columns::encode_registry(mine, from)).flatten() {
            entries.push([s.offset, s.len, s.width, b.offset, 0, REGISTRY, columns.len()]);
            rests.push(columns);
            continue;
        }
        let common = mine.iter().zip(from).take_while(|(x, y)| x == y).count();
        let shared = if s.width == b.width { common - common % s.width } else { 0 };
        let rest = &mine[shared..];
        let terms = (k == TERMS_SECTION && s.width == TERM).then(|| u32::try_from(shared / TERM).ok()).flatten()
            .and_then(|first| super::columns::encode_terms(mine, first));
        if let Some(columns) = terms {
            entries.push([s.offset, s.len, s.width, b.offset, shared, TERMS, columns.len()]);
            rests.push(columns);
            continue;
        }
        let transposed = s.width > 1 && !rest.is_empty() && {
            let t = transpose(rest, s.width);
            let better = compressed_size(&t)? < compressed_size(rest)?;
            if better { rests.push(t); }
            better
        };
        if !transposed { rests.push(rest.to_vec()); }
        entries.push([s.offset, s.len, s.width, b.offset, shared, if transposed { TRANSPOSED } else { PLAIN }, rest.len()]);
    }
    let mut by_offset: Vec<Section> = own.clone();
    by_offset.sort_by_key(|s| s.offset);
    let mut outside = Vec::new();
    let mut at = 0;
    for s in &by_offset {
        outside.extend_from_slice(&image[at..s.offset]);
        at = s.offset + s.len;
    }
    outside.extend_from_slice(&image[at..]);
    let w = |out: &mut dyn Write, b: &[u8]| out.write_all(b).map_err(|e| e.to_string());
    w(out, MAGIC)?;
    w(out, blake3::hash(base).as_bytes())?;
    w(out, blake3::hash(image).as_bytes())?;
    w(out, &(image.len() as u64).to_le_bytes())?;
    w(out, &(entries.len() as u64).to_le_bytes())?;
    for e in &entries {
        for v in e { w(out, &(*v as u64).to_le_bytes())?; }
    }
    w(out, &outside)?;
    for r in &rests { w(out, r)?; }
    Ok(())
}

/// The next `n` bytes of `slim`, which has no fewer.
fn take(slim: &mut impl Read, n: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    slim.by_ref().take(n as u64).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    if bytes.len() == n { Ok(bytes) } else { Err("a truncated slim image".into()) }
}

/// The image whose slim form is what `slim` reads ([`write`]), made over the base image `base`, into `out`, section after section as they come:
/// refused when `base` is not the base it was made over or the result is not the image it was made of.
pub(crate) fn rebuild(mut slim: impl Read, base: &[u8], out: &mut impl Write) -> Result<(), String> {
    if take(&mut slim, MAGIC.len())? != MAGIC { return Err("not a slim kernel image".into()); }
    if take(&mut slim, 32)? != blake3::hash(base).as_bytes() { return Err("made over another toolchain image than this binary's".into()); }
    let digest = take(&mut slim, 32)?;
    let mut word = || usize::try_from(u64::from_le_bytes(take(&mut slim, 8)?.try_into().expect("8 bytes"))).map_err(|_| "a size out of range".to_string());
    let (len, count) = (word()?, word()?);
    if len > MOST_BYTES || count > MOST_SECTIONS { return Err(format!("an image of {len} bytes in {count} sections")); }
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let mut e = [0usize; 7];
        for v in &mut e { *v = word()?; }
        entries.push(e);
    }
    let covered = entries.iter().try_fold(0usize, |sum, e| sum.checked_add(e[1])).ok_or("a size out of range")?;
    // Each part of the base is a prefix of one section's: together they are no more than it.
    if entries.iter().try_fold(0usize, |sum, e| sum.checked_add(e[4])).is_none_or(|shared| shared > base.len()) { return Err("more from the toolchain image than it has".into()); }
    let mut end = 0;
    for (k, e) in entries.iter().enumerate() {
        let [offset, size, _, _, shared, form, len] = *e;
        let rest = size.checked_sub(shared).ok_or("a prefix longer than its section")?;
        let fits = match form {
            PLAIN | TRANSPOSED => rest == len,
            REGISTRY => k == REGISTRY_SECTION && shared == 0,
            TERMS => k == TERMS_SECTION && shared % TERM == 0,
            TABLE => TABLE_SECTIONS.contains(&k) && shared == 0 && len == 0,
            INDEX => k == INDEX_SECTION && shared == 0 && len % 8 == 0,
            INDEX_TABLE => k == INDEX_TABLE_SECTION && shared == 0 && len == 0 && entries[INDEX_SECTION][5] == INDEX,
            _ => return Err("an unknown section form".into()),
        };
        if !fits { return Err("a rest of another length or form than its section's".into()); }
        if offset < end { return Err("sections out of order".into()); }
        end = offset.checked_add(size).ok_or("a size out of range")?;
    }
    // Two slots of 8 bytes for each name, up to a power of two: known before anything of their size is made.
    let tabled = entries.iter().any(|e| e[5] == TABLE);
    if tabled {
        let names = entries[NAMES_SECTION][1];
        if names % NAME != 0 || names / NAME > MOST_NAMES { return Err(format!("names of {names} bytes")); }
        let table = 8 * (2 * (names / NAME)).next_power_of_two().max(16);
        if TABLE_SECTIONS.iter().any(|&k| entries.get(k).is_some_and(|e| e[5] == TABLE && e[1] != table)) {
            return Err("tables of names of another size than the names'".into());
        }
    }
    let indexed = entries.iter().any(|e| e[5] == INDEX);
    if indexed {
        let (terms, names) = (entries[TERMS_SECTION][1], entries[NAMES_SECTION][1]);
        if terms % TERM != 0 || names % NAME != 0 { return Err("terms or names of partial records".into()); }
        if terms / TERM > MOST_TERMS || names / NAME > MOST_NAMES { return Err(format!("an index of {} terms and {} names", terms / TERM, names / NAME)); }
        // Between two ranges of terms that it lacks is one that it has.
        if entries[INDEX_SECTION][6] / 8 > (terms / TERM).div_ceil(2) { return Err("an index that lacks more terms than there are".into()); }
        let keys = (terms / TERM).checked_add(names / NAME).and_then(|n| n.checked_add(2)).ok_or("a size out of range")?;
        if entries.get(INDEX_TABLE_SECTION).is_none_or(|e| e[5] != INDEX_TABLE || Some(e[1]) != keys.checked_mul(4)) { return Err("an index of another size than the terms'".into()); }
    }
    let outside = take(&mut slim, len.checked_sub(covered).ok_or("sections longer than the image")?)?;
    let prefix = |e: &[usize; 7]| base.get(e[3]..e[3].checked_add(e[4]).ok_or("out of range")?).ok_or("a prefix outside the toolchain image");
    let mut hasher = blake3::Hasher::new();
    let mut put = |b: &[u8]| -> Result<(), String> {
        hasher.update(b);
        out.write_all(b).map_err(|e| e.to_string())
    };
    // What the names' tables and the terms' index are made of, which come after it: the sections past their prefixes.
    let keeps = |k: usize| tabled && [NAMES_SECTION, BYTES_SECTION].contains(&k)
        || indexed && [TERMS_SECTION, EXTRA_SECTION, LEVELS_SECTION, NATS_SECTION, STRS_SECTION, BYTES_SECTION].contains(&k);
    let mut kept: Vec<Vec<u8>> = vec![Vec::new(); entries.len()];
    let (mut tables, mut index) = (None, None);
    let (mut written, mut from_outside) = (0usize, 0usize);
    for (k, e) in entries.iter().enumerate() {
        let [offset, size, width, _, shared, form, len] = *e;
        let gap = offset - written;
        put(outside.get(from_outside..).and_then(|rest| rest.get(..gap)).ok_or("a truncated slim image")?)?;
        from_outside += gap;
        put(prefix(e)?)?;
        if form == TABLE && tables.is_none() {
            tables = Some(name_tables([prefix(&entries[NAMES_SECTION])?, &kept[NAMES_SECTION]], [prefix(&entries[BYTES_SECTION])?, &kept[BYTES_SECTION]]).ok_or("names of no image")?);
            for done in [NAMES_SECTION, BYTES_SECTION] { kept[done] = Vec::new(); }
        }
        if form == INDEX {
            let words: Vec<u32> = take(&mut slim, len)?.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().expect("4 bytes"))).collect();
            let without: Vec<std::ops::Range<u32>> = words.chunks_exact(2).map(|w| w[0]..w[1]).collect();
            let terms = entries[TERMS_SECTION][1] / TERM;
            // Each after the one before, and the pairs those of the terms in none: known before any of them is made.
            let in_order = words.is_sorted_by(|a, b| a < b) && words.last().is_none_or(|&end| end as usize <= terms);
            if !in_order || size != 8 * (terms - without.iter().map(|range| range.len()).sum::<usize>()) { return Err("an index of other terms than it says".into()); }
            let parts = |k: usize| -> Result<Parts<'_>, String> { Ok([prefix(&entries[k])?, &kept[k]]) };
            let of = Indexed {
                terms: parts(TERMS_SECTION)?, extra: parts(EXTRA_SECTION)?, levels: parts(LEVELS_SECTION)?, nats: parts(NATS_SECTION)?,
                strs: parts(STRS_SECTION)?, bytes: parts(BYTES_SECTION)?, names: entries[NAMES_SECTION][1] / NAME,
            };
            index = Some(of.index(&without).ok_or("terms of no image")?);
            for done in [TERMS_SECTION, EXTRA_SECTION, LEVELS_SECTION, NATS_SECTION, STRS_SECTION] { kept[done] = Vec::new(); }
        }
        let mut keep = keeps(k).then(|| &mut kept[k]);
        let mut made = shared;
        let mut put = |b: &[u8]| -> Result<(), String> {
            if b.len() > size - made { return Err("a section past its size".into()); }
            made += b.len();
            if let Some(keep) = &mut keep { keep.extend_from_slice(b); }
            put(b)
        };
        match form {
            PLAIN => put(&take(&mut slim, len)?)?,
            TRANSPOSED => transposed_back(&take(&mut slim, len)?, width, &mut put)?,
            TABLE => {
                let i = TABLE_SECTIONS.iter().position(|&t| t == k).expect("a table's section");
                for some in tables.as_ref().expect("the names' tables")[i].chunks(CHUNK / 8) { put(&le_bytes(some))?; }
            }
            INDEX => for pairs in std::mem::take(&mut index.as_mut().expect("the terms' index").pairs) { put(&pairs)?; },
            INDEX_TABLE => for begins in index.take().expect("the terms' index").begins { put(&begins)?; },
            REGISTRY => {
                let theirs = sections(base)?.get(k).copied().ok_or("a toolchain image without a registry")?;
                super::columns::decode_registry(&take(&mut slim, len)?, &base[theirs.offset..theirs.offset + theirs.len], size, &mut put)?;
            }
            TERMS => {
                let mut terms = slim.by_ref().take(len as u64);
                super::columns::decode_terms(&mut terms, u32::try_from(shared / TERM).map_err(|_| "a term out of range")?, &mut put)?;
                if terms.limit() != 0 { return Err("a truncated slim image".into()); }
            }
            _ => unreachable!("a form of those above"),
        }
        if made != size { return Err("a section short of its size".into()); }
        written = end_of(e);
    }
    put(&outside[from_outside..])?;
    if written + (outside.len() - from_outside) != len { return Err("not the image's length".into()); }
    if slim.read(&mut [0]).map_err(|e| e.to_string())? != 0 { return Err("trailing bytes".into()); }
    if hasher.finalize().as_bytes()[..] != digest { return Err("not the image it was made of".into()); }
    Ok(())
}

/// Where the section of the entry `e` ends, which its offset and size were checked to have.
fn end_of(e: &[usize; 7]) -> usize { e[0] + e[1] }

/// [`rebuild`] of what `slim` reads over the image file `base` into the new file `out`, on a thread of its own, so that it goes on while more
/// of `slim` comes. What is written goes to the disk meanwhile, so that little is left to wait for when the image is installed.
pub(crate) fn rebuild_file(slim: impl Read, base: &Path, out: &Path) -> Result<(), String> {
    let of = |p: &Path, e: std::io::Error| format!("{}: {e}", p.display());
    let base = std::fs::File::open(base).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| of(base, e))?;
    let file = std::fs::File::create_new(out).map_err(|e| of(out, e))?;
    rebuild_synced(slim, &base, file, SYNC, |file| file.sync_data().map_err(|e| of(out, e)))
}

/// [`rebuild_file`] over the image `base` into `file`, which `sync` brings to the disk: each time `every` more bytes are written, and at the end. A
/// failure of any of them is the rebuild's, as the system tells a file's failed write once: a later sync of it can succeed.
fn rebuild_synced(mut slim: impl Read, base: &[u8], file: std::fs::File, every: usize, sync: impl Fn(&std::fs::File) -> Result<(), String> + Sync) -> Result<(), String> {
    let (sent, received) = std::sync::mpsc::sync_channel(PIECES);
    let (more, written) = std::sync::mpsc::sync_channel::<()>(1);
    let (file, sync) = (&file, &sync);
    let sync_meanwhile = move || written.iter().try_for_each(|()| sync(file));
    let make = move || -> Result<(), String> {
        let mut writer = std::io::BufWriter::with_capacity(CHUNK, Synced { file, every, new: 0, more });
        rebuild(Pieces { received, piece: Vec::new(), at: 0 }, base, &mut writer)?;
        writer.flush().map_err(|e| e.to_string())?;
        sync(file)
    };
    leap_sys::process::scope(|scope| {
        let syncing = scope.spawn_join(sync_meanwhile);
        let making = scope.spawn_join(make);
        // It goes before the threads are waited for, which end once it has, also in a panic here.
        let sent = sent;
        let read = loop {
            let mut piece = Vec::with_capacity(CHUNK);
            match slim.by_ref().take(CHUNK as u64).read_to_end(&mut piece) {
                Ok(0) => break Ok(()),
                // A rebuild that has ended says why.
                Ok(_) => if sent.send(piece).is_err() { break Ok(()) },
                Err(e) => break Err(e.to_string()),
            }
        };
        drop(sent);
        let made = making.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        let synced = syncing.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic));
        read.and(made).and(synced)
    })
}

/// A file that asks for a sync each time `every` more bytes are written, unless one is asked for already.
struct Synced<'a> {
    file: &'a std::fs::File,
    every: usize,
    new: usize,
    more: std::sync::mpsc::SyncSender<()>,
}

const SYNC: usize = 64 << 20;

impl Write for Synced<'_> {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        let n = self.file.write(buf)?;
        self.new += n;
        if self.new >= self.every && self.more.try_send(()).is_ok() { self.new = 0; }
        Ok(n)
    }

    fn flush(&mut self) -> std::io::Result<()> { self.file.flush() }
}

/// How many pieces of a slim image wait for its rebuild.
const PIECES: usize = 16;

/// What the pieces `received` have, one after another.
struct Pieces {
    received: std::sync::mpsc::Receiver<Vec<u8>>,
    piece: Vec<u8>,
    at: usize,
}

impl Read for Pieces {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        if self.at == self.piece.len() {
            let Ok(piece) = self.received.recv() else { return Ok(0) };
            (self.piece, self.at) = (piece, 0);
        }
        let n = buf.len().min(self.piece.len() - self.at);
        buf[..n].copy_from_slice(&self.piece[self.at..self.at + n]);
        self.at += n;
        Ok(n)
    }
}

/// [`write`] of the image file `image` over the image file `base` into the new file `out`, once that rebuilds to `image`.
pub(crate) fn write_file(image: &Path, base: &Path, out: &Path) -> Result<(), String> {
    let map = |p: &Path| std::fs::File::open(p).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| format!("{}: {e}", p.display()));
    let (image, base) = (map(image)?, map(base)?);
    let file = std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut writer = std::io::BufWriter::with_capacity(CHUNK, file);
    write(&image, &base, &mut writer)?;
    writer.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| format!("{}: {e}", out.display()))?;
    rebuild(&map(out)?[..], &base, &mut std::io::sink()).map_err(|e| format!("{}: the image does not come back: {e}", out.display()))
}

/// Whether the slim form of the image at `path` over the one at `base` has neither its tables of names nor its index, and comes back; damaged at
/// any place it is refused, or still the image.
#[cfg(test)]
pub(crate) fn slims_whole(path: &Path, base: &Path) {
    let (image, base) = (std::fs::read(path).unwrap(), std::fs::read(base).unwrap());
    let mut slim = Vec::new();
    write(&image, &base, &mut slim).unwrap();
    let word = |at: usize| u64::from_le_bytes(slim[at..at + 8].try_into().unwrap()) as usize;
    let form = |k: usize| word(96 + 56 * k + 40);
    assert_eq!([TABLE_SECTIONS[0], TABLE_SECTIONS[1], INDEX_SECTION, INDEX_TABLE_SECTION].map(form), [TABLE, TABLE, INDEX, INDEX_TABLE]);
    let rebuilt = |slim: &[u8]| { let mut out = Vec::new(); rebuild(slim, &base, &mut out).map(|()| out) };
    assert!(rebuilt(&slim).unwrap() == image, "another image");
    let mut dice = super::columns::tests::Dice(7);
    for _ in 0..3000 {
        let mut damaged = slim.clone();
        let at = dice.below(slim.len());
        damaged[at] = dice.below(256) as u8;
        if let Ok(out) = rebuilt(&damaged) { assert!(out == image, "{at}: another image"); }
    }
}

/// A flat image of `sections` (width, bytes), each 8-aligned after the directory with zero padding.
#[cfg(test)]
pub(crate) fn fixture_image(sections: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut out = vec![0u8; DIRECTORY + 32 * sections.len()];
    out[..8].copy_from_slice(IMAGE_MAGIC);
    out[SECTION_COUNT..SECTION_COUNT + 8].copy_from_slice(&(sections.len() as u64).to_le_bytes());
    for (k, (width, bytes)) in sections.iter().enumerate() {
        while out.len() % 8 != 0 { out.push(0); }
        let at = DIRECTORY + 32 * k;
        for (i, v) in [k as u64 + 1, *width as u64, (bytes.len() / width) as u64, out.len() as u64].into_iter().enumerate() {
            out[at + 8 * i..at + 8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(bytes);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::fixture_image as image;

    fn records(width: usize, n: usize, seed: u8) -> Vec<u8> {
        (0..width * n).map(|i| ((i / width) as u8).wrapping_mul(7).wrapping_add((i % width) as u8 ^ seed)).collect()
    }

    #[test]
    fn a_slim_image_rebuilds_over_its_base_alone() {
        let base = image(&[(16, records(16, 40, 1)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        let mut grown = records(16, 40, 1);
        grown.extend(records(16, 300, 5));
        let mut changed = records(4, 9, 3);
        changed[0] ^= 1;
        changed.extend(records(4, 50, 9));
        let full = image(&[(16, grown), (1, b"abcdefgh".to_vec()), (4, changed)]);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        assert!(slim.len() < full.len());
        let mut again = Vec::new();
        super::rebuild(&slim[..], &base, &mut again).unwrap();
        assert_eq!(again, full);
        // Over another base, or damaged, it is refused.
        let other = image(&[(16, records(16, 40, 2)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        assert!(super::rebuild(&slim[..], &other, &mut Vec::new()).unwrap_err().contains("another toolchain image"));
        let mut damaged = slim.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(super::rebuild(&damaged[..], &base, &mut Vec::new()).unwrap_err().contains("not the image"));
        assert!(super::rebuild(&slim[..slim.len() - 1], &base, &mut Vec::new()).is_err());
    }

    /// A sync that fails while an image is made fails it, though the later ones succeed; what is written last is synced too.
    #[test]
    fn a_failed_sync_is_not_forgotten() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let base = image(&[(16, records(16, 40, 1))]);
        let full = image(&[(16, records(16, 400, 1))]);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        let path = std::env::temp_dir().join(format!("leap-synced-image-{}", std::process::id()));
        // The bytes that are written come at once: one sync while it is made, one at the end.
        let made = |fails: usize| {
            let syncs = AtomicUsize::new(0);
            let file = std::fs::File::create(&path).unwrap();
            let sync = |file: &std::fs::File| {
                assert_eq!(file.metadata().unwrap().len(), full.len() as u64);
                if syncs.fetch_add(1, Ordering::SeqCst) + 1 == fails { Err(format!("sync {fails} failed")) } else { Ok(()) }
            };
            let made = super::rebuild_synced(&slim[..], &base, file, 1, sync);
            (made, syncs.into_inner(), std::fs::read(&path).unwrap() == full)
        };
        assert_eq!(made(0), (Ok(()), 2, true));
        assert_eq!(made(1), (Err("sync 1 failed".into()), 2, true));
        assert_eq!(made(2), (Err("sync 2 failed".into()), 2, true));
        std::fs::remove_file(&path).unwrap();
    }

    /// The tables of an image's names are not in its slim form, and come back; an image with other tables has them.
    #[test]
    fn the_tables_of_names_are_made_again() {
        let names = |n: usize| -> (Vec<u8>, Vec<u8>) {
            let (mut names, mut bytes) = (Vec::new(), Vec::new());
            for i in 0..n as u32 {
                let text = format!("name{i}");
                let at = bytes.len() as u32;
                for word in [1, i / 2, at, 0, text.len() as u32, at + text.len() as u32, 0, text.len() as u32] { names.extend(word.to_le_bytes()); }
                bytes.extend(text.repeat(2).into_bytes());
            }
            (names, bytes)
        };
        let of = |n: usize, table: &dyn Fn(Vec<u8>) -> Vec<u8>| {
            let (names, bytes) = names(n);
            let tables = super::name_tables([&names, &[]], [&bytes, &[]]).unwrap().map(|t| table(super::le_bytes(&t)));
            let mut sections = vec![(4, Vec::new()); 16];
            sections[super::NAMES_SECTION] = (32, names);
            sections[super::BYTES_SECTION] = (1, bytes);
            for (k, t) in super::TABLE_SECTIONS.into_iter().zip(tables) { sections[k] = (8, t); }
            image(&sections)
        };
        let (base, full) = (of(300, &|t| t), of(5000, &|t| t));
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        // Each table has two slots of 8 bytes or more for a name.
        assert!(slim.len() + 2 * 2 * 8 * 5000 < full.len(), "{} of {} bytes", slim.len(), full.len());
        let mut again = Vec::new();
        super::rebuild(&slim[..], &base, &mut again).unwrap();
        assert!(again == full);
        let other = of(5000, &|mut t| { t[0] ^= 1; t });
        let mut slim = Vec::new();
        super::write(&other, &base, &mut slim).unwrap();
        let mut again = Vec::new();
        super::rebuild(&slim[..], &base, &mut again).unwrap();
        assert!(again == other);
    }

    /// What an image shares with its base ends within a string or a number's digits, of a term or of a name, wherever the bytes differ first.
    #[test]
    fn what_is_shared_ends_within_a_string() {
        let words = |words: &[u32]| words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let mut bytes = b"text".to_vec();
        bytes.extend([1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]);
        bytes.extend(b"shownas");
        let of = |bytes: &[u8]| {
            // A string, a number with a zero within and one above its highest digit, and a constant with two levels; the string and the number as names.
            let (terms, levels, nats, strs) = (words(&[0, 0, 0, 10, 0, 0, 0, 9, 1, 1, 0, 3]), words(&[2, 5, 6]), words(&[4, 0, 11]), words(&[0, 0, 4]));
            let names = words(&[1, 0, 0, 0, 4, 15, 0, 5, 2, 0, 4, 0, 11, 20, 0, 2]);
            let indexed = super::Indexed { terms: [&terms, &[]], extra: [&[], &[]], levels: [&levels, &[]], nats: [&nats, &[]], strs: [&strs, &[]], bytes: [bytes, &[]], names: 2 };
            let index = indexed.index(&[]).unwrap();
            let tables = super::name_tables([&names, &[]], [bytes, &[]]).unwrap().map(|t| super::le_bytes(&t));
            let mut sections = vec![(4, Vec::new()); 16];
            for (k, width, bytes) in [(super::TERMS_SECTION, 16, terms), (super::LEVELS_SECTION, 4, levels), (super::NATS_SECTION, 12, nats), (super::STRS_SECTION, 12, strs),
                (super::NAMES_SECTION, 32, names), (super::BYTES_SECTION, 1, bytes.to_vec()), (super::INDEX_SECTION, 8, index.pairs.concat()), (super::INDEX_TABLE_SECTION, 4, index.begins.concat())] { sections[k] = (width, bytes); }
            for (k, t) in super::TABLE_SECTIONS.into_iter().zip(tables) { sections[k] = (8, t); }
            image(&sections)
        };
        let full = of(&bytes);
        for at in 0..=bytes.len() {
            let mut others = bytes.clone();
            if let Some(b) = others.get_mut(at) { *b ^= 1; }
            let base = of(&others);
            let mut slim = Vec::new();
            super::write(&full, &base, &mut slim).unwrap();
            let entry = |k: usize, i: usize| u64::from_le_bytes(slim[96 + 56 * k + 8 * i..][..8].try_into().unwrap()) as usize;
            assert_eq!([entry(super::BYTES_SECTION, 4), entry(super::INDEX_SECTION, 5), entry(super::TABLE_SECTIONS[0], 5)], [at, super::INDEX, super::TABLE]);
            let mut again = Vec::new();
            super::rebuild(&slim[..], &base, &mut again).unwrap();
            assert!(again == full, "{at}");
        }
    }

    /// A small slim form of a large image is refused before anything is written: more sections or bytes than any image has, more of the base
    /// than there is, a registry or terms in another section's place.
    #[test]
    fn a_slim_image_larger_than_any_is_refused() {
        let base = image(&[(1, vec![7; 5000])]);
        let slim = |len: usize, entries: &[[usize; 7]]| {
            let mut slim = super::MAGIC.to_vec();
            slim.extend(blake3::hash(&base).as_bytes());
            slim.extend([0; 32]);
            for word in [len, entries.len()].into_iter().chain(entries.iter().flatten().copied()) { slim.extend((word as u64).to_le_bytes()); }
            slim
        };
        let refused = |slim: &[u8], why: &str| {
            let mut out = Vec::new();
            let e = super::rebuild(slim, &base, &mut out).unwrap_err();
            assert!(e.contains(why) && out.is_empty(), "{e}, {} bytes", out.len());
        };
        let n = base.len();
        let copies = |k: usize| (0..k).map(|i| [i * n, n, 1, 0, n, super::PLAIN, 0]).collect::<Vec<_>>();
        refused(&slim(65 * n, &copies(65)), "in 65 sections");
        refused(&slim(2 * n, &copies(2)), "more from the toolchain image");
        refused(&slim(super::MOST_BYTES + 1, &[]), "bytes in 0 sections");
        refused(&slim(n - 1, &[[0, n - 1, 1, 0, n, super::PLAIN, 0]]), "a prefix longer than its section");
        for form in [super::REGISTRY, super::TERMS, super::TABLE] {
            let entries = [[0, 0, 1, 0, 0, super::PLAIN, 0], [0, n, 16, 0, 0, form, 0]];
            refused(&slim(n, &entries), "form than its section's");
        }
        refused(&slim(n, &[[0, n, 1, 0, 0, 9, 0]]), "an unknown section form");
        refused(&slim(n, &[[1, 0, 1, 0, 0, super::PLAIN, 0], [0, 0, 1, 0, 0, super::PLAIN, 0]]), "out of order");
        // Tables of a gigabyte for no names.
        let mut entries = vec![[0, 0, 1, 0, 0, super::PLAIN, 0]; 16];
        entries[super::TABLE_SECTIONS[0]] = [0, 1 << 30, 8, 0, 0, super::TABLE, 0];
        for e in &mut entries[super::TABLE_SECTIONS[0] + 1..] { e[0] = 1 << 30; }
        refused(&slim(1 << 30, &entries), "another size than the names'");
        // An index of more terms or names than any image has, and one of another size than its terms'.
        let indexed = |terms: usize, names: usize, keys: usize| {
            let sizes = (0..13).map(|k| match k { super::TERMS_SECTION => 16 * terms, super::NAMES_SECTION => 32 * names, super::INDEX_SECTION => 8 * terms, super::INDEX_TABLE_SECTION => 4 * keys, _ => 0 });
            let mut at = 0;
            let entries: Vec<[usize; 7]> = sizes.enumerate().map(|(k, size)| {
                let form = match k { super::TERMS_SECTION => super::TERMS, super::INDEX_SECTION => super::INDEX, super::INDEX_TABLE_SECTION => super::INDEX_TABLE, _ => super::PLAIN };
                at += size;
                [at - size, size, 1, 0, 0, form, if form == super::PLAIN { size } else { 0 }]
            }).collect();
            slim(at, &entries)
        };
        refused(&indexed(super::MOST_TERMS + 1, 0, super::MOST_TERMS + 3), "an index of 134217729 terms");
        refused(&indexed(1, super::MOST_NAMES + 1, super::MOST_NAMES + 4), "terms and 16777217 names");
        refused(&indexed(10, 3, 14), "an index of another size than the terms'");
        // One copy is written, and is not the image that it says.
        assert!(super::rebuild(&slim(n, &copies(1))[..], &base, &mut Vec::new()).unwrap_err().contains("not the image"));
    }

    /// An image whose registry and terms are told by their columns rebuilds; with bytes changed or missing it is refused, whatever they are, or
    /// still the image, when they say nothing of it.
    #[test]
    fn a_damaged_slim_image_is_refused() {
        use super::super::columns::tests::{Dice, image_registry, image_terms};
        let mut dice = Dice(5);
        let terms = image_terms(&mut dice, 3000);
        let mut sections = vec![(16, terms[..16 * 700].to_vec())];
        sections.extend((1..super::REGISTRY_SECTION).map(|k| (4, records(4, 5 + k, k as u8))));
        sections.push((1, image_registry(&mut dice)));
        let base = image(&sections);
        sections[0].1 = terms;
        // The first three modules are the base's.
        let (theirs, own) = (std::mem::take(&mut sections[super::REGISTRY_SECTION].1), image_registry(&mut dice));
        let [of_base, of_own] = [&theirs, &own].map(|registry| super::super::columns::registry_parts(registry).unwrap());
        sections[super::REGISTRY_SECTION].1 = [&own[..of_own[0]], &theirs[of_base[0]..of_base[3]], &own[of_own[3]..]].concat();
        sections[3].1.extend(records(4, 200, 8));
        let full = image(&sections);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        let forms: Vec<u64> = (0..sections.len()).map(|k| u64::from_le_bytes(slim[96 + 56 * k + 40..][..8].try_into().unwrap())).collect();
        assert_eq!((forms[super::TERMS_SECTION], forms[super::REGISTRY_SECTION]), (super::TERMS as u64, super::REGISTRY as u64));
        let rebuilt = |slim: &[u8]| { let mut out = Vec::new(); (super::rebuild(slim, &base, &mut out).is_ok(), out) };
        assert!(rebuilt(&slim) == (true, full.clone()));
        for n in 0..4000 {
            let mut damaged = slim.clone();
            // Half of them in what says where the sections are.
            let at = if n % 2 == 0 { dice.below(96 + 56 * sections.len()) } else { dice.below(slim.len()) };
            damaged[at] = dice.below(256) as u8;
            let (is, out) = rebuilt(&damaged);
            assert!(!is || out == full, "{at}: another image");
            assert!(is || out.len() <= 4 * full.len() || at < 96 + 56 * sections.len(), "{at}: {}", out.len());
        }
        for n in (0..slim.len()).step_by(41) { assert!(!rebuilt(&slim[..n]).0, "{n}"); }
    }

    #[test]
    fn only_a_flat_image_slims() {
        let base = image(&[(8, records(8, 4, 0))]);
        assert!(super::write(b"leapbasX-not-an-image", &base, &mut Vec::new()).is_err());
        let two = image(&[(8, records(8, 4, 0)), (8, records(8, 4, 0))]);
        assert!(super::write(&two, &base, &mut Vec::new()).unwrap_err().contains("different sections"));
    }
}
