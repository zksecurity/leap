//! A package's artifacts one by one, for a project that needs some of them: one file on the server that holds a dictionary, then, each compressed
//! by itself, every artifact's first part with its record ([`super::partial`]), then every kernel section, then every header with its directory. The
//! first parts are compressed with the dictionary, which has what many of them have, as each reader takes it with the first of them. The
//! package's manifest has the lengths ([`Singles`]), so that a request names the stretches of what it takes ([`super::stretches`]).
//!
//! What a piece unpacks to is bounded here and checked against the artifact's hash: a header is hashed by it, and names the hash of the
//! kernel section. A first part is checked as a pack's ([`super::partial::check_prefix`]).
use super::{partial::Record, stretches::Pieces};
use crate::artifact::{Artifact, Hash, Section};
use std::{collections::HashMap, io::{Read, Write}, path::{Path, PathBuf}};

/// The most bytes of a first part, and of its columns, which are smaller but for their lists.
const FIRST_PART: usize = 64 << 20;
const COLUMNS: usize = FIRST_PART + (1 << 20);
/// The most bytes of a record, of a kernel section and of a header with its directory.
const RECORD: usize = 64 << 10;
const KERNEL: usize = 64 << 20;
const HEADER: usize = 4 << 20;
/// The most bytes of the dictionary; how many first parts it is trained on at most, each a sample of this many bytes at most; and how many there
/// have to be for one.
const DICTIONARY: usize = 110 << 10;
const SAMPLES: usize = 1000;
const SAMPLE: usize = 128 << 10;
const FEWEST: usize = 200;

/// The file of a package's single artifacts, as the package's manifest names it: its SHA-256, the pack of what follows the first parts,
/// the artifacts, those most used first, with their modules, the length of the dictionary, none when it is 0, and of each artifact's first part,
/// kernel section and header in the file.
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct Singles {
    pub id: String,
    /// The bytes of the pack that holds the same artifacts, which is less to download when most are needed.
    pub packs: u64,
    pub deferred: Option<String>,
    pub artifacts: Vec<String>,
    /// The module of each, by which a reader chooses: what it is of is checked against the artifact's header.
    pub modules: Vec<String>,
    pub dictionary: u64,
    first_parts: Vec<u64>,
    kernels: Vec<u64>,
    headers: Vec<u64>,
}

/// What a file of single artifacts has of each.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Part { First, Kernel, Header }

impl Singles {
    /// The hashes of the artifacts and where the pieces lie, refused when the tables don't fit each other or are more than a file's.
    pub(crate) fn places(&self) -> Result<(Vec<Hash>, Pieces), String> {
        let n = self.artifacts.len();
        if self.modules.len() != n || [&self.first_parts, &self.kernels, &self.headers].iter().any(|lens| lens.len() != n) { return Err("tables of other lengths than the artifacts'".into()); }
        let hashes = self.artifacts.iter().map(|a| crate::artifact::of_hex(a)).collect::<Result<Vec<Hash>, _>>().map_err(|_| "an artifact not named by its hash")?;
        if hashes.iter().collect::<std::collections::HashSet<_>>().len() != n { return Err("an artifact twice".into()); }
        if self.modules.iter().collect::<std::collections::HashSet<_>>().len() != n { return Err("two artifacts of one module".into()); }
        if !super::dependency_cache::is_sha256(&self.id) || self.deferred.as_ref().is_some_and(|id| !super::dependency_cache::is_sha256(id)) { return Err("a file not named by a SHA-256".into()); }
        if self.dictionary > DICTIONARY as u64 { return Err(format!("a dictionary of {} bytes", self.dictionary)); }
        Ok((hashes, Pieces::new(std::iter::once(&self.dictionary).chain(&self.first_parts).chain(&self.kernels).chain(&self.headers).copied())?))
    }

    /// Say in the records `records` of artifacts where their kernel sections are in this file, at `url`.
    pub(crate) fn kernels_of<'a>(&self, url: &str, records: impl Iterator<Item = (Hash, &'a mut Record)>) -> Result<(), String> {
        let (hashes, pieces) = self.places()?;
        let at: HashMap<&Hash, usize> = hashes.iter().enumerate().map(|(i, hash)| (hash, i)).collect();
        for (hash, record) in records {
            let Some(&i) = at.get(&hash) else { continue };
            let (start, end) = pieces.place(self.piece(Part::Kernel, i));
            record.kernel = (start < end).then(|| super::partial::KernelPiece { url: url.to_owned(), total: pieces.total(), at: start, len: end - start });
        }
        Ok(())
    }

    /// The number of the piece that holds `part` of the artifact `i`.
    pub(crate) fn piece(&self, part: Part, i: usize) -> usize { 1 + part as usize * self.artifacts.len() + i }

    /// The number of the dictionary's piece.
    pub(crate) const DICTIONARY_PIECE: usize = 0;
}

/// What the first parts are unpacked with: the dictionary of the file that has them, none when it is empty. It is as the server sent it, and
/// each piece's decoder takes it by itself, which refuses a damaged one.
pub(crate) struct Dictionary(pub Vec<u8>);

/// A dictionary for the packed forms `first_parts`: empty when they are too few for one.
fn train(first_parts: &[Vec<u8>]) -> Result<Vec<u8>, String> {
    if first_parts.len() < FEWEST { return Ok(Vec::new()); }
    let samples: Vec<&[u8]> = first_parts.iter().step_by(first_parts.len().div_ceil(SAMPLES)).map(|part| &part[..part.len().min(SAMPLE)]).collect();
    zstd::dict::from_samples(&samples, DICTIONARY).map_err(|e| format!("a dictionary of {} first parts: {e}", samples.len()))
}

fn pack(bytes: &[u8], dictionary: Option<&zstd::dict::EncoderDictionary<'_>>) -> Result<Vec<u8>, String> {
    let mut encoder = match dictionary {
        Some(dictionary) => zstd::stream::write::Encoder::with_prepared_dictionary(Vec::new(), dictionary),
        None => zstd::stream::write::Encoder::new(Vec::new(), 19),
    }.map_err(|e| e.to_string())?;
    encoder.window_log(super::dependency_cache::WINDOW_LOG).map_err(|e| e.to_string())?;
    encoder.write_all(bytes).map_err(|e| e.to_string())?;
    encoder.finish().map_err(|e| e.to_string())
}

/// What the piece `piece` unpacks to with `dictionary`, the whole of it: refused past `most` bytes.
fn unpack(piece: &[u8], most: usize, dictionary: &Dictionary) -> Result<Vec<u8>, String> {
    let mut decoder = zstd::stream::read::Decoder::with_dictionary(piece, &dictionary.0).map_err(|e| e.to_string())?;
    decoder.window_log_max(super::dependency_cache::WINDOW_LOG).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    decoder.take(most as u64 + 1).read_to_end(&mut bytes).map_err(|e| e.to_string())?;
    if bytes.len() > most { return Err(format!("a piece that unpacks to more than {most} bytes")); }
    Ok(bytes)
}

/// The first part of an artifact with its record, when it has one, as a piece has them: the record's length, the record and the columns.
fn columns_of(first: &[u8], record: Option<&Record>) -> Result<Vec<u8>, String> {
    let record = record.map_or(Vec::new(), |r| serde_json::to_vec(r).expect("a record"));
    let columns = super::columns::encode(&[first]);
    if first.len() > FIRST_PART || columns.len() > COLUMNS || record.len() > RECORD { return Err(format!("a first part of {} bytes", first.len())); }
    Ok([&(record.len() as u32).to_le_bytes()[..], &record, &columns].concat())
}

/// The first part and the record that `piece` holds ([`columns_of`]), compressed with `dictionary`, not checked against the artifact.
pub(crate) fn first_part(piece: &[u8], dictionary: &Dictionary) -> Result<(Vec<u8>, Option<Record>), String> {
    let short = || "a first part that ends early".to_string();
    let bytes = unpack(piece, 4 + RECORD + COLUMNS, dictionary)?;
    let (len, rest) = bytes.split_at_checked(4).ok_or_else(short)?;
    let len = u32::from_le_bytes(len.try_into().expect("4 bytes")) as usize;
    if len > RECORD { return Err(format!("a record of {len} bytes")); }
    let (record, columns) = rest.split_at_checked(len).ok_or_else(short)?;
    let record = if record.is_empty() { None } else { Some(serde_json::from_slice(record).map_err(|e| format!("a record: {e}"))?) };
    let mut first = None;
    super::columns::decode(columns, FIRST_PART, |file| if first.replace(file.to_vec()).is_none() { Ok(()) } else { Err("two files in a piece".into()) })?;
    Ok((first.ok_or("a piece without a file")?, record))
}

/// The header with its directory of the artifact `hash` that `piece` holds: hashed by it.
pub(crate) fn header(piece: &[u8], hash: &Hash) -> Result<Vec<u8>, String> {
    let bytes = unpack(piece, HEADER, &Dictionary(Vec::new()))?;
    if blake3::hash(&bytes).as_bytes() != hash { return Err("the header and directory are not the artifact's".into()); }
    Ok(bytes)
}

/// The kernel section `hash` that `piece` holds.
pub(crate) fn kernel(piece: &[u8], hash: &Hash) -> Result<Vec<u8>, String> {
    let bytes = unpack(piece, KERNEL, &Dictionary(Vec::new()))?;
    if blake3::hash(&bytes).as_bytes() != hash { return Err("the kernel section is not its directory's".into()); }
    Ok(bytes)
}

/// Write the file of the single artifacts `artifacts` (their hashes, in the order it has them) of the store `store` to `to`, with the records
/// `records` of those that are cut, whose rest is in the pack `deferred`: what the manifest says of it, but for its hash and the pack's size.
pub(crate) fn write(store: &Path, artifacts: &[Hash], records: &HashMap<Hash, Record>, deferred: Option<String>, to: &Path) -> Result<Singles, String> {
    let fail = |e: std::io::Error| format!("{}: {e}", to.display());
    let packed = super::par::map(artifacts, |hash| -> Result<(String, [Vec<u8>; 3]), String> {
        let path: PathBuf = crate::artifact::path(store, hash);
        let of = |e: String| format!("{}: {e}", path.display());
        let a = Artifact::map(&path, hash).map_err(of)?;
        let whole = std::fs::read(&path).map_err(|e| of(e.to_string()))?;
        let record = records.get(hash);
        let first = columns_of(&whole[..record.map_or(whole.len(), |r| r.cut as usize)], record).map_err(of)?;
        let kernel = if a.has_section(Section::Kernel) { pack(a.section(Section::Kernel).map_err(of)?, None).map_err(of)? } else { Vec::new() };
        Ok((a.header.module.clone(), [first, kernel, pack(a.header_bytes(), None).map_err(of)?]))
    }).into_iter().collect::<Result<Vec<_>, String>>()?;
    let (modules, pieces): (Vec<String>, Vec<[Vec<u8>; 3]>) = packed.into_iter().unzip();
    let (mut first_parts, others): (Vec<Vec<u8>>, Vec<[Vec<u8>; 2]>) = pieces.into_iter().map(|[first, kernel, header]| (first, [kernel, header])).unzip();
    let dictionary = train(&first_parts)?;
    let prepared = (!dictionary.is_empty()).then(|| zstd::dict::EncoderDictionary::copy(&dictionary, 19));
    first_parts = super::par::map(&first_parts, |first| pack(first, prepared.as_ref())).into_iter().collect::<Result<_, String>>()?;
    let mut file = std::io::BufWriter::new(std::fs::File::create(to).map_err(fail)?);
    file.write_all(&dictionary).map_err(fail)?;
    let mut lens = [const { Vec::new() }; 3];
    let columns: [Vec<&Vec<u8>>; 3] = [first_parts.iter().collect(), others.iter().map(|o| &o[0]).collect(), others.iter().map(|o| &o[1]).collect()];
    for (lens, pieces) in lens.iter_mut().zip(columns) {
        for piece in pieces {
            file.write_all(piece).map_err(fail)?;
            lens.push(piece.len() as u64);
        }
    }
    file.into_inner().map_err(|e| fail(e.into_error()))?.sync_all().map_err(fail)?;
    let [first_parts, kernels, headers] = lens;
    let singles = Singles { id: String::new(), packs: 0, deferred, artifacts: artifacts.iter().map(|a| crate::artifact::hex(a)).collect(), modules, dictionary: dictionary.len() as u64, first_parts, kernels, headers };
    Ok(singles)
}

/// The numbers of `modules`, each with its imports and after those of them that are here: those that the most of the others need,
/// directly or not, first.
pub(crate) fn most_used_first(modules: &[(&str, Vec<&str>)]) -> Vec<usize> {
    let at: HashMap<&str, usize> = modules.iter().enumerate().map(|(i, (name, _))| (*name, i)).collect();
    // Who needs a module, a bit for each.
    let words = modules.len().div_ceil(64);
    let mut users = vec![0u64; words * modules.len()];
    for (i, (_, imports)) in modules.iter().enumerate().rev() {
        let (before, own) = users.split_at_mut(words * i);
        own[i / 64] |= 1 << (i % 64);
        for &j in imports.iter().filter_map(|import| at.get(import)) {
            assert!(j < i, "a module before one that it imports");
            for (word, own) in before[words * j..][..words].iter_mut().zip(&*own) { *word |= own; }
        }
    }
    let used = |i: usize| users[words * i..][..words].iter().map(|w| w.count_ones()).sum::<u32>();
    let mut order: Vec<usize> = (0..modules.len()).collect();
    order.sort_by_cached_key(|&i| std::cmp::Reverse(used(i)));
    order
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build::partial;

    #[test]
    fn the_most_used_come_first() {
        let modules: Vec<(&str, Vec<&str>)> = vec![("A", vec!["Init"]), ("B", vec![]), ("C", vec!["B"]), ("D", vec!["C", "A"]), ("E", vec!["C"]), ("F", vec![])];
        // B: C, D, E; C: D, E; A: D.
        assert_eq!(most_used_first(&modules), [1, 2, 0, 3, 4, 5]);
        // Past a word of bits: a chain, whose first is needed by all.
        let names: Vec<String> = (0..200).map(|i| i.to_string()).collect();
        let chain: Vec<(&str, Vec<&str>)> = (0..200).map(|i| (names[i].as_str(), if i == 0 { vec![] } else { vec![names[i - 1].as_str()] })).collect();
        assert_eq!(most_used_first(&chain), (0..200).collect::<Vec<_>>());
        assert!(most_used_first(&[]).is_empty());
    }

    fn temp(what: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-singles-{what}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    }

    /// Two artifacts of a store, cut, in a file of their own: the file, what a manifest says of it, the store and the artifacts.
    fn fixture(root: &Path) -> (Vec<u8>, Singles, PathBuf, [Hash; 2]) {
        let store = root.join("artifacts");
        let hashes = ["P", "Q"].map(|m| partial::tests::artifact_of(m, &store, m.repeat(100).as_bytes(), b"cold"));
        let records = hashes.iter().map(|hash| {
            let whole = std::fs::read(crate::artifact::path(&store, hash)).unwrap();
            let cut = partial::cut(&Artifact::open(&store, hash).unwrap()).unwrap();
            let digest = |bytes: &[u8]| blake3::hash(bytes).to_hex().to_string();
            (*hash, Record { cut: cut as u64, prefix: digest(&whole[..cut]), suffix: digest(&whole[cut..]), cold_exts: None, kernel: None,
                deferred: partial::Deferred { url: "beside".into(), frame_at: 0, frame: 1, offset: 0, len: (whole.len() - cut) as u64 } })
        }).collect();
        let to = root.join("singles");
        let singles = Singles { id: "a".repeat(64), ..write(&store, &hashes, &records, Some("d".repeat(64)), &to).unwrap() };
        (std::fs::read(&to).unwrap(), singles, store, hashes)
    }

    #[test]
    fn each_artifact_comes_by_itself() {
        let root = temp("each");
        let (file, singles, store, hashes) = fixture(&root);
        let (named, pieces) = singles.places().unwrap();
        assert_eq!((&named[..], pieces.total()), (&hashes[..], file.len() as u64));
        assert_eq!(singles.modules, ["P", "Q"]);
        for (i, hash) in hashes.iter().enumerate() {
            let piece = |part| { let (start, end) = pieces.place(singles.piece(part, i)); &file[start as usize..end as usize] };
            let whole = std::fs::read(crate::artifact::path(&store, hash)).unwrap();
            let (first, record) = first_part(piece(Part::First), &Dictionary(Vec::new())).unwrap();
            let record = record.unwrap();
            assert_eq!(first, whole[..record.cut as usize]);
            partial::check_prefix(&first, hash, &record).unwrap();
            let a = Artifact::open(&store, hash).unwrap();
            assert_eq!(header(piece(Part::Header), hash).unwrap(), a.header_bytes());
            let of_kernel = *blake3::hash(b"kernel").as_bytes();
            assert_eq!(kernel(piece(Part::Kernel), &of_kernel).unwrap(), b"kernel");
            // Another artifact's.
            assert!(header(piece(Part::Header), &hashes[1 - i]).is_err() && kernel(piece(Part::Kernel), hash).is_err());
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn tables_that_do_not_fit_are_refused() {
        let root = temp("tables");
        let (_, good, _, _) = fixture(&root);
        type Change = fn(&mut Singles);
        let changes: [(&str, Change); 9] = [("a long dictionary", |s| s.dictionary = DICTIONARY as u64 + 1), ("a module less", |s| { s.modules.pop(); }), ("a length less", |s| { s.kernels.pop(); }), ("a length more", |s| s.headers.push(1)), ("an artifact twice", |s| s.artifacts[1] = s.artifacts[0].clone()),
            ("a module twice", |s| s.modules[1] = s.modules[0].clone()), ("another name than a hash", |s| s.id = "../x".into()),
            ("no hash", |s| s.artifacts[0] = "../x".into()), ("a long piece", |s| s.first_parts[0] = u64::MAX)];
        for (what, change) in changes {
            let mut bad = good.clone();
            change(&mut bad);
            assert!(bad.places().is_err(), "{what}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_damaged_piece_is_refused() {
        let zeros = pack(&vec![0; HEADER + 1], None).unwrap();
        assert!(zeros.len() < 10_000 && unpack(&zeros, HEADER, &Dictionary(Vec::new())).is_err() && unpack(&zeros, HEADER + 1, &Dictionary(Vec::new())).is_ok());
        let columns = super::super::columns::encode(&[b"file"]);
        let two = super::super::columns::encode(&[b"file", b"file"]);
        let piece = |len: u32, record: &[u8], columns: &[u8]| pack(&[&len.to_le_bytes()[..], record, columns].concat(), None).unwrap();
        assert_eq!(first_part(&piece(0, b"", &columns), &Dictionary(Vec::new())).unwrap().0, b"file");
        for (what, bad) in [("no length", pack(b"abc", None).unwrap()), ("a record past the end", piece(9, b"{}", b"")), ("a long record", piece(u32::MAX, b"{}", &columns)),
            ("no record", piece(2, b"{}", &columns)), ("two files", piece(0, b"", &two)), ("no file", piece(0, b"", b"")), ("more after it", piece(0, b"", &[&columns[..], b"x"].concat())),
            ("no frame", b"abc".to_vec()), ("a frame that ends early", { let p = piece(0, b"", &columns); p[..p.len() - 1].to_vec() })]
        {
            assert!(first_part(&bad, &Dictionary(Vec::new())).is_err(), "{what}");
        }
    }

    /// First parts that have much in common get a dictionary, with which they are smaller and without which they do not unpack.
    #[test]
    fn many_first_parts_have_a_dictionary() {
        let mut dice = crate::build::columns::tests::Dice(3);
        let words: Vec<String> = (0..400).map(|i| format!("Common.word.number.{i}.{} ", dice.below(1 << 30))).collect();
        let parts: Vec<Vec<u8>> = (0..FEWEST).map(|i| {
            let text: String = (0..200).map(|_| words[dice.below(words.len())].as_str()).collect();
            columns_of(format!("{i} {text}").as_bytes(), None).unwrap()
        }).collect();
        assert!(train(&parts[1..]).unwrap().is_empty());
        let dictionary = train(&parts).unwrap();
        assert!(!dictionary.is_empty() && dictionary.len() <= DICTIONARY && train(&parts).unwrap() == dictionary);
        let prepared = zstd::dict::EncoderDictionary::copy(&dictionary, 19);
        let (mut with, mut without) = (0, 0);
        for part in parts.iter().step_by(20) {
            let (piece, alone) = (pack(part, Some(&prepared)).unwrap(), pack(part, None).unwrap());
            assert_eq!(first_part(&piece, &Dictionary(dictionary.clone())).unwrap().0, first_part(&alone, &Dictionary(Vec::new())).unwrap().0);
            assert!(first_part(&piece, &Dictionary(Vec::new())).is_err());
            assert!(first_part(&piece, &Dictionary([&dictionary[..4], &[0xff; 60]].concat())).is_err());
            with += piece.len();
            without += alone.len();
        }
        assert!(with * 10 < without * 9, "{with} bytes with it, {without} without");
    }
}
