//! Trial (`kernel-names SET ROOT...`): the display names that more than one module of ROOT's full import closure in SET
//! declares, read from the kernel sections, and whether their copies can stand for each other in the kernel: each a theorem,
//! the same parameters, the same type with every reference resolved to its owning module and row, or by spelling.
use crate::artifact::{Hash, Section};
use rustc_hash::{FxHashMap, FxHashSet};

const SELF: u32 = u32::MAX;

struct Reader<'a> { b: &'a [u8], at: usize }
impl<'a> Reader<'a> {
    fn bytes(&mut self, n: usize) -> &'a [u8] { let x = &self.b[self.at..self.at + n]; self.at += n; x }
    fn byte(&mut self) -> u8 { self.bytes(1)[0] }
    fn u32(&mut self) -> u32 { u32::from_le_bytes(self.bytes(4).try_into().unwrap()) }
    fn blob(&mut self) -> &'a [u8] { let n = self.u32() as usize; self.bytes(n) }
    fn row(&mut self) -> (u32, u32) { (self.u32(), self.u32()) }
    fn rows(&mut self) -> Vec<(u32, u32)> { (0..self.u32()).map(|_| self.row()).collect() }
    fn list(&mut self) -> Vec<(String, Hash)> { (0..self.u32()).map(|_| (String::from_utf8(self.blob().to_vec()).unwrap(), self.bytes(32).try_into().unwrap())).collect() }
}

/// 128 bits of a structure's bytes.
fn digest(parts: &[&[u8]]) -> u128 { let mut h = blake3::Hasher::new(); for p in parts { h.update(p); } u128::from_le_bytes(h.finalize().as_bytes()[..16].try_into().unwrap()) }

struct Head { imports: Vec<(String, Hash)>, refs: Vec<(String, Hash)>, decls: Vec<String>, terms_at: usize, names: Vec<String>, levels: Vec<u128> }

fn head(b: &[u8]) -> Head {
    let mut r = Reader { b, at: 0 };
    assert!(r.bytes(19) == b"leap-kernel-section" && r.u32() == 2);
    r.bytes(33); r.blob();
    let (imports, refs) = (r.list(), r.list());
    let mut names: Vec<String> = Vec::new();
    for _ in 0..r.u32() {
        let t = r.byte();
        if t == 0 { names.push(String::new()); continue; }
        let (slot, i) = r.row(); assert_eq!(slot, SELF);
        // A length before each component keeps `a.1` apart from `a.«1»`.
        let part = if t == 1 { let s = r.blob(); format!("{}:{}", s.len(), std::str::from_utf8(s).unwrap()) } else { let n = r.u32(); format!("#{:?}", r.bytes(4 * n as usize)) };
        names.push(format!("{}.{part}", names[i as usize]));
    }
    let mut levels: Vec<u128> = Vec::new();
    for _ in 0..r.u32() {
        let t = r.byte();
        let l = |r: &mut Reader| { let (s, i) = r.row(); assert_eq!(s, SELF); levels[i as usize].to_le_bytes() };
        let d = match t { 0 => digest(&[b"0"]), 1 => { let (_, i) = r.row(); digest(&[b"p", names[i as usize].as_bytes()]) } 2 => { let a = l(&mut r); digest(&[b"s", &a]) } _ => { let (a, c) = (l(&mut r), l(&mut r)); digest(&[&[t], &a, &c]) } };
        levels.push(d);
    }
    let mut decls = Vec::new();
    for _ in 0..r.u32() {
        r.byte(); let size = r.u32(); r.bytes(32);
        for _ in 0..size { let (_, i) = r.row(); decls.push(names[i as usize].clone()); if r.byte() == 1 { r.u32(); } r.u32(); }
    }
    Head { imports, refs, decls, terms_at: r.at, names, levels }
}

/// A declaration's kind for the kernel (`theorem`: opaque, with a theorem's fingerprint), its parameters, its type by what it
/// refers to and by spelling, and the declarations (module, row) its type mentions.
struct Body { theorem: bool, kind: u8, params: Vec<String>, by_ref: u128, by_name: u128, mentions: Vec<(u32, u32)> }

fn bodies(b: &[u8], me: u32, h: &Head, module: &dyn Fn(&str) -> u32, name: &dyn Fn(u32, u32) -> u128, wanted: &FxHashSet<u32>) -> Vec<(u32, Body)> {
    let mut r = Reader { b, at: h.terms_at };
    let owner: Vec<u32> = h.refs.iter().map(|(m, _)| module(m)).collect();
    let at = |(slot, i): (u32, u32)| (if slot == SELF { me } else { owner[slot as usize] }, i);
    let mut terms: Vec<(u128, u128)> = Vec::new();
    let mut shape: Vec<(Option<(u32, u32)>, [u32; 3])> = Vec::new();
    for _ in 0..r.u32() {
        let t = r.byte(); let mut kids = [u32::MAX; 3]; let mut c = None;
        let mut child = |r: &mut Reader, n: usize| { let (_, i) = r.row(); kids[n] = i; terms[i as usize] };
        let d = match t {
            0 => { let n = r.u32().to_le_bytes(); let d = digest(&[b"b", &n]); (d, d) }
            1 => { let (_, i) = r.row(); let d = digest(&[b"u", &h.levels[i as usize].to_le_bytes()]); (d, d) }
            2 | 7 => {
                let x = at(r.row()); c = Some(x); let mut rest = vec![t];
                let (a, b) = if t == 2 { for (_, i) in r.rows() { rest.extend(h.levels[i as usize].to_le_bytes()); } (0, 0) } else { rest.extend(r.u32().to_le_bytes()); child(&mut r, 0) };
                (digest(&[&rest, &x.0.to_le_bytes(), &x.1.to_le_bytes(), &a.to_le_bytes()]), digest(&[&rest, &name(x.0, x.1).to_le_bytes(), &b.to_le_bytes()]))
            }
            3..=6 => { let mut v = Vec::new(); for n in 0..(if t == 6 { 3 } else { 2 }) { v.push(child(&mut r, n)); } let f = |p: fn(&(u128, u128)) -> u128| { let mut s = vec![t]; for x in &v { s.extend(p(x).to_le_bytes()); } digest(&[&s]) }; (f(|x| x.0), f(|x| x.1)) }
            8 => { let n = r.u32(); let d = digest(&[b"n", r.bytes(4 * n as usize)]); (d, d) }
            9 => { let d = digest(&[b"t", r.blob()]); (d, d) }
            _ => panic!("term tag {t}"),
        };
        terms.push(d); shape.push((c, kids));
    }
    let mut out = Vec::new();
    for k in 0..h.decls.len() as u32 {
        r.bytes(2); let params: Vec<String> = r.rows().into_iter().map(|(_, i)| h.names[i as usize].clone()).collect(); let ty = r.row().1; let kind = r.byte();
        match kind {
            0 | 2 => {}
            1 => { r.row(); if r.byte() == 2 { r.u32(); } }
            3 => { r.bytes(8); r.rows(); r.bytes(2); r.u32(); r.rows(); r.row(); r.row(); }
            4 => { r.row(); r.bytes(8); }
            5 => { r.bytes(16); r.byte(); r.row(); for _ in 0..r.u32() { r.row(); r.u32(); r.row(); } }
            6 => { r.blob(); }
            _ => panic!("kind {kind}"),
        }
        let identity = r.byte();
        match identity { 0 => {} 1 => { r.row(); } 2 => { r.bytes(16); } 3 => { r.bytes(8); r.rows(); r.rows(); r.u32(); r.bytes(3); } 4 => { r.row(); r.bytes(9); } _ => panic!("identity {identity}") }
        if !wanted.contains(&k) { continue; }
        let (mut todo, mut seen, mut mentions) = (vec![ty], FxHashSet::default(), Vec::new());
        while let Some(e) = todo.pop() { if seen.insert(e) { let (c, kids) = shape[e as usize]; mentions.extend(c); todo.extend(kids.into_iter().filter(|&i| i != u32::MAX)); } }
        mentions.sort(); mentions.dedup();
        out.push((k, Body { theorem: kind == 2 && identity == 2, kind, params, by_ref: terms[ty as usize].0, by_name: terms[ty as usize].1, mentions }));
    }
    assert_eq!(r.at, b.len(), "bytes left");
    out
}

pub fn run(dir: &std::path::Path, roots: &[String]) {
    let t0 = std::time::Instant::now();
    let set = super::deps::DependencySet::load(dir);
    let module: FxHashMap<&str, u32> = set.modules.iter().enumerate().map(|(k, m)| (m.header.module.as_str(), k as u32)).collect();
    let arts: Vec<_> = set.modules.iter().map(|m| m.open()).collect();
    let sec = |k: usize| arts[k].section(Section::Kernel).unwrap();
    let t1 = std::time::Instant::now();
    let ids: Vec<usize> = (0..arts.len()).collect();
    let heads = super::par::map(&ids, |&k| head(sec(k)));
    let heads_ms = t1.elapsed().as_millis();
    let hashes: Vec<Hash> = arts.iter().map(|a| a.place(Section::Kernel).unwrap().2).collect();
    let incoherent: Vec<_> = heads.iter().enumerate().flat_map(|(k, h)| h.imports.iter().chain(&h.refs).filter(|(m, x)| hashes[module[m.as_str()] as usize] != *x).map(move |(m, _)| (k, m.clone()))).collect();
    let mut declared: FxHashMap<&str, Vec<(u32, u32)>> = Default::default();
    for (k, h) in heads.iter().enumerate() { for (i, n) in h.decls.iter().enumerate() { declared.entry(n).or_default().push((k as u32, i as u32)); } }
    let total = heads.iter().map(|h| h.decls.len()).sum::<usize>();
    declared.retain(|_, c| c.iter().map(|x| x.0).collect::<FxHashSet<_>>().len() > 1);
    let mut wanted: Vec<FxHashSet<u32>> = vec![Default::default(); arts.len()];
    for c in declared.values() { for &(m, i) in c { wanted[m as usize].insert(i); } }
    let need: Vec<usize> = (0..arts.len()).filter(|&k| !wanted[k].is_empty()).collect();
    let t2 = std::time::Instant::now();
    let read = super::par::map(&need, |&k| bodies(sec(k), k as u32, &heads[k], &|m| module[m], &|m, i| spelled(&heads[m as usize].decls[i as usize]), &wanted[k]));
    let bodies_ms = t2.elapsed().as_millis();
    let body: FxHashMap<(u32, u32), Body> = need.iter().zip(read).flat_map(|(&k, v)| v.into_iter().map(move |(i, b)| ((k as u32, i), b))).collect();
    eprintln!("{} modules, {total} declarations, sections {} MB; set opened {} ms, names read {heads_ms} ms, {} modules' types {bodies_ms} ms; sections naming another hash of an import than the set's: {}", arts.len(),
        (0..arts.len()).map(|k| sec(k).len()).sum::<usize>() >> 20, (t1 - t0).as_millis(), need.len(), incoherent.len());
    let imports: Vec<Vec<usize>> = heads.iter().map(|h| h.imports.iter().map(|(m, _)| module[m.as_str()] as usize).collect()).collect();
    let show = |n: &str| n.split('.').skip(1).map(|p| p.split_once(':').map_or(p, |x| x.1)).collect::<Vec<_>>().join(".");
    for root in roots {
        let mut seen = vec![root == "*"; arts.len()];
        if root != "*" { let mut stack = imports[module[root.as_str()] as usize].clone(); while let Some(j) = stack.pop() { if !std::mem::replace(&mut seen[j], true) { stack.extend(&imports[j]); } } }
        let here: Vec<(&str, Vec<(u32, u32)>)> = declared.iter().map(|(n, c)| (*n, c.iter().copied().filter(|x| seen[x.0 as usize]).collect::<Vec<_>>())).filter(|(_, c)| c.len() > 1).collect();
        let names: FxHashSet<&str> = here.iter().map(|x| x.0).collect();
        let (mut kinds, mut params, mut refs, mut spelled, mut mention) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (n, c) in &here {
            let b: Vec<&Body> = c.iter().map(|x| &body[x]).collect();
            if b.iter().any(|x| !x.theorem) { kinds.push((show(n), c.iter().map(|x| (heads_name(&set, x.0), body[x].kind)).collect::<Vec<_>>())); }
            if b.iter().any(|x| x.params != b[0].params) { params.push(show(n)); }
            if b.iter().any(|x| x.by_name != b[0].by_name) { spelled.push(show(n)); }
            if b.iter().any(|x| x.by_ref != b[0].by_ref) { refs.push((show(n), b.iter().all(|x| x.by_name == b[0].by_name), c.iter().map(|x| heads_name(&set, x.0)).collect::<Vec<_>>(), b.iter().map(|x| x.mentions.iter().filter(|m| names.contains(heads[m.0 as usize].decls[m.1 as usize].as_str())).map(|m| (show(&heads[m.0 as usize].decls[m.1 as usize]), heads_name(&set, m.0))).collect::<Vec<_>>()).collect::<Vec<_>>())); }
            if b.iter().any(|x| x.mentions.iter().any(|m| names.contains(heads[m.0 as usize].decls[m.1 as usize].as_str()))) { mention.push(show(n)); }
        }
        println!("{}", serde_json::json!({"root": root, "closure": seen.iter().filter(|&&b| b).count(), "own": if root == "*" { 0 } else { heads[module[root.as_str()] as usize].decls.len() }, "repeated": here.len(),
            "not_theorems": kinds, "other_parameters": params, "other_spelling": spelled, "other_references": refs, "mention_a_repeated_name": mention}));
    }
}

fn heads_name(set: &super::deps::DependencySet, k: u32) -> String { set.modules[k as usize].header.module.clone() }

fn spelled(name: &str) -> u128 { digest(&[name.as_bytes()]) }

/// An index of the names of a root's import closure, for [`check`]: for each module its name, artifact, kernel section and
/// imports; each declaration's name by module and row, and the declarations sorted by name; the names repeated in the
/// closure, and those the repeated ones' statements mention.
struct Index { map: memmap2::Mmap }

const MODULE: usize = 16 + 32 + 32 + 8;

impl Index {
    fn count(&self, i: usize) -> usize { u32::from_le_bytes(self.map[4 * i..4 * i + 4].try_into().unwrap()) as usize }
    /// Where part `i` starts: modules, imports, names by row, declarations by name, repeated names, mentioned names.
    fn at(&self, i: usize) -> usize { 32 + (0..i).map(|j| self.count(j) * [MODULE, 4, 16, 24, 16, 16][j]).sum::<usize>() }
    fn u128(&self, at: usize) -> u128 { u128::from_le_bytes(self.map[at..at + 16].try_into().unwrap()) }
    fn u32(&self, at: usize) -> u32 { u32::from_le_bytes(self.map[at..at + 4].try_into().unwrap()) }
    fn name(&self, m: u32, row: u32) -> u128 { self.u128(self.at(2) + 16 * (self.u32(self.at(0) + m as usize * MODULE + 84) + row) as usize) }
    fn imports(&self, m: usize) -> impl Iterator<Item = u32> + '_ {
        let start = |m: usize| if m == self.count(0) { self.count(1) } else { self.u32(self.at(0) + m * MODULE + 80) as usize };
        (start(m)..start(m + 1)).map(|i| self.u32(self.at(1) + 4 * i))
    }
    fn copies(&self, name: u128) -> Vec<(u32, u32)> {
        let (at, n) = (self.at(3), self.count(3));
        let (mut lo, mut hi) = (0, n);
        while lo < hi { let mid = (lo + hi) / 2; if self.u128(at + 24 * mid) < name { lo = mid + 1 } else { hi = mid } }
        (lo..n).take_while(|&i| self.u128(at + 24 * i) == name).map(|i| (self.u32(at + 24 * i + 16), self.u32(at + 24 * i + 20))).collect()
    }
    fn has(&self, part: usize, name: u128) -> bool {
        let (at, mut lo, mut hi) = (self.at(part), 0, self.count(part));
        while lo < hi { let mid = (lo + hi) / 2; if self.u128(at + 16 * mid) < name { lo = mid + 1 } else { hi = mid } }
        lo < self.count(part) && self.u128(at + 16 * lo) == name
    }
}

/// Write ROOT's index from SET, a set with every module of its closure, or say why its names do not allow one.
pub fn write_index(out: &std::path::Path, dir: &std::path::Path, root: &str) {
    let t0 = std::time::Instant::now();
    let set = super::deps::DependencySet::load(dir);
    let all: FxHashMap<&str, usize> = set.modules.iter().enumerate().map(|(k, m)| (m.header.module.as_str(), k)).collect();
    let arts: Vec<_> = set.modules.iter().map(|m| m.open()).collect();
    let ids: Vec<usize> = (0..arts.len()).collect();
    let heads = super::par::map(&ids, |&k| head(arts[k].section(Section::Kernel).unwrap()));
    let mut seen = FxHashSet::default();
    let mut stack: Vec<usize> = heads[all[root]].imports.iter().map(|(m, _)| all[m.as_str()]).collect();
    while let Some(j) = stack.pop() { if seen.insert(j) { stack.extend(heads[j].imports.iter().map(|(m, _)| all[m.as_str()])); } }
    let mut here: Vec<usize> = seen.into_iter().collect(); here.sort();
    let pos: FxHashMap<&str, u32> = here.iter().enumerate().map(|(p, &k)| (set.modules[k].header.module.as_str(), p as u32)).collect();
    let names: Vec<Vec<u128>> = super::par::map(&here, |&k| heads[k].decls.iter().map(|n| spelled(n)).collect());
    let hash = |k: usize| arts[k].place(Section::Kernel).unwrap().2;
    for &k in &here { for (m, x) in heads[k].imports.iter().chain(&heads[k].refs) { assert!(hash(all[m.as_str()]) == *x, "{} names another section of {m}", set.modules[k].header.module); } }
    let mut sorted: Vec<(u128, u32, u32)> = names.iter().enumerate().flat_map(|(p, v)| v.iter().enumerate().map(move |(i, &n)| (n, p as u32, i as u32))).collect();
    sorted.sort_unstable();
    let mut wanted: Vec<FxHashSet<u32>> = vec![Default::default(); here.len()];
    let mut groups: Vec<&[(u128, u32, u32)]> = sorted.chunk_by(|a, b| a.0 == b.0).filter(|g| g.iter().any(|x| x.1 != g[0].1)).collect();
    groups.sort_by_key(|g| g[0].0);
    for g in &groups { for x in *g { wanted[x.1 as usize].insert(x.2); } }
    let need: Vec<usize> = (0..here.len()).filter(|&p| !wanted[p].is_empty()).collect();
    let read = super::par::map(&need, |&p| bodies(arts[here[p]].section(Section::Kernel).unwrap(), p as u32, &heads[here[p]], &|m| pos[m], &|m, i| names[m as usize][i as usize], &wanted[p]));
    let body: FxHashMap<(u32, u32), Body> = need.iter().zip(read).flat_map(|(&p, v)| v.into_iter().map(move |(i, b)| ((p as u32, i), b))).collect();
    let repeated: Vec<u128> = groups.iter().map(|g| g[0].0).collect();
    let mut mentioned: Vec<u128> = Vec::new();
    for g in &groups {
        let first = &body[&(g[0].1, g[0].2)];
        for x in *g { let b = &body[&(x.1, x.2)]; assert!(b.theorem && b.params == first.params && b.by_name == first.by_name, "copies that differ"); mentioned.extend(b.mentions.iter().map(|m| names[m.0 as usize][m.1 as usize])); }
    }
    mentioned.sort_unstable(); mentioned.dedup();
    assert!(!mentioned.iter().any(|m| repeated.binary_search(m).is_ok()), "a repeated name's statement mentions a repeated name");
    let mut imports: Vec<u32> = Vec::new(); let mut modules = Vec::new(); let mut row = 0u32;
    for (p, &k) in here.iter().enumerate() {
        modules.extend(spelled(&set.modules[k].header.module).to_le_bytes()); modules.extend(arts[k].hash); modules.extend(hash(k));
        modules.extend((imports.len() as u32).to_le_bytes()); modules.extend(row.to_le_bytes()); row += names[p].len() as u32;
        imports.extend(heads[k].imports.iter().map(|(m, _)| pos[m.as_str()]));
    }
    let mut bytes: Vec<u8> = Vec::new();
    for n in [here.len(), imports.len(), row as usize, sorted.len(), repeated.len(), mentioned.len(), 0, 0] { bytes.extend((n as u32).to_le_bytes()); }
    bytes.extend(modules); for i in imports { bytes.extend(i.to_le_bytes()); }
    for v in &names { for n in v { bytes.extend(n.to_le_bytes()); } }
    for (n, m, i) in &sorted { bytes.extend(n.to_le_bytes()); bytes.extend(m.to_le_bytes()); bytes.extend(i.to_le_bytes()); }
    for n in repeated.iter().chain(&mentioned) { bytes.extend(n.to_le_bytes()); }
    std::fs::write(out, &bytes).unwrap();
    println!("{root}: {} modules, {row} declarations, {} repeated names; index of {:.1} MB in {} ms", here.len(), repeated.len(), bytes.len() as f64 / 1e6, t0.elapsed().as_millis());
}

/// Whether the names of a closure allow leaving its root open: `closure` has each module and its artifact, `open` maps the
/// artifacts that the index at `path` does not have. Says what it read.
pub fn check(path: &std::path::Path, closure: &[(&str, Hash)], open: impl Fn(&Hash) -> crate::artifact::Artifact + Sync) -> (bool, String) {
    let index = Index { map: crate::artifact::map_immutable(&std::fs::File::open(path).unwrap()).unwrap() };
    let n = index.count(0);
    let modules = index.at(0);
    let pos: FxHashMap<u128, u32> = (0..n).map(|p| (index.u128(modules + p * MODULE), p as u32)).collect();
    let artifact = |p: usize| -> Hash { index.map[modules + p * MODULE + 16..][..32].try_into().unwrap() };
    let section = |p: usize| -> Hash { index.map[modules + p * MODULE + 48..][..32].try_into().unwrap() };
    let mut inside = vec![false; n];
    let mut changed: Vec<(u32, Hash)> = Vec::new();
    let mut added: FxHashMap<&str, u32> = Default::default();
    for (m, h) in closure {
        match pos.get(&spelled(m)) {
            Some(&p) => { inside[p as usize] = true; if artifact(p as usize) != *h { changed.push((p, *h)); } }
            None => { let p = (n + added.len()) as u32; added.insert(m, p); changed.push((p, *h)); }
        }
    }
    let place = |m: &str| added.get(m).copied().unwrap_or_else(|| pos[&spelled(m)]);
    let arts = super::par::map(&changed, |(_, h)| open(h));
    let sec = |a: &crate::artifact::Artifact| -> Vec<u8> { a.section(Section::Kernel).unwrap().to_vec() };
    let secs = super::par::map(&arts, sec);
    let heads = super::par::map(&secs, |s| head(s));
    let now: FxHashMap<u32, usize> = changed.iter().enumerate().map(|(i, c)| (c.0, i)).collect();
    let current = |p: u32| now.get(&p).map_or_else(|| section(p as usize), |&i| arts[i].place(Section::Kernel).unwrap().2);
    let mut coherent = heads.iter().all(|h| h.imports.iter().chain(&h.refs).all(|(m, x)| current(place(m)) == *x));
    if !changed.is_empty() { coherent &= (0..n).all(|p| !inside[p] || now.contains_key(&(p as u32)) || index.imports(p).all(|j| !now.contains_key(&j) || current(j) == section(j as usize))); }
    let names: Vec<Vec<u128>> = heads.iter().map(|h| h.decls.iter().map(|n| spelled(n)).collect()).collect();
    let mut groups: FxHashMap<u128, Vec<(u32, u32)>> = Default::default();
    for (i, v) in names.iter().enumerate() { for (r, &x) in v.iter().enumerate() { groups.entry(x).or_default().push((changed[i].0, r as u32)); } }
    for (x, c) in &mut groups { c.extend(index.copies(*x).into_iter().filter(|(m, _)| inside[*m as usize] && !now.contains_key(m))); }
    groups.retain(|_, c| c.iter().any(|x| x.0 != c[0].0));
    let mut wanted: std::collections::BTreeMap<u32, FxHashSet<u32>> = Default::default();
    for c in groups.values() { for &(m, r) in c { wanted.entry(m).or_default().insert(r); } }
    let name = |m: u32, r: u32| now.get(&m).map_or_else(|| index.name(m, r), |&i| names[i][r as usize]);
    let need: Vec<(u32, FxHashSet<u32>)> = wanted.into_iter().collect();
    let read = super::par::map(&need, |(m, w)| match now.get(m) {
        Some(&i) => bodies(&secs[i], *m, &heads[i], &place, &name, w),
        None => { let a = open(&artifact(*m as usize)); let s = sec(&a); bodies(&s, *m, &head(&s), &place, &name, w) }
    });
    let body: FxHashMap<(u32, u32), Body> = need.iter().zip(read).flat_map(|((m, _), v)| v.into_iter().map(move |(i, b)| ((*m, i), b))).collect();
    let mut same = true;
    let mut mentioned: Vec<u128> = Vec::new();
    for (x, c) in &groups {
        let first = &body[&c[0]];
        same &= index.has(4, *x) || !index.has(5, *x);
        for at in c { let b = &body[at]; mentioned.extend(b.mentions.iter().map(|m| name(m.0, m.1))); same &= b.theorem && b.params == first.params && b.by_name == first.by_name && !b.mentions.iter().any(|m| { let n = name(m.0, m.1); index.has(4, n) || groups.contains_key(&n) }); }
    }
    let limit: usize = std::env::var("LEAP_TRIAL_NAMES_UPDATE").ok().map_or(usize::MAX, |n| n.parse().unwrap());
    if coherent && same && (changed.len() >= limit || closure.len() + limit <= n) {
        let t = std::time::Instant::now();
        let sections: Vec<Hash> = arts.iter().map(|a| a.place(Section::Kernel).unwrap().2).collect();
        let bytes = update(&index, closure, &inside, &changed, &names, &sections, &heads.iter().map(|h| h.imports.iter().map(|(m, _)| place(m)).collect()).collect::<Vec<Vec<u32>>>(), mentioned);
        let new = path.with_extension(format!("new-{}", std::process::id()));
        std::fs::write(&new, &bytes).unwrap(); std::fs::rename(&new, path).unwrap();
        lean_rt::interp::trial_mark(&format!("names index updated in {} us, {} modules changed", t.elapsed().as_micros(), changed.len()));
    }
    (coherent && same, format!("{} of {} modules changed, {} declarations, {} repeated names in {} modules, coherent {coherent}, same {same}", changed.len(), closure.len(), names.iter().map(Vec::len).sum::<usize>(), groups.len(), need.len()))
}

/// The index of `closure` from that of an earlier one: its modules that are the same keep their part. `changed` are the
/// others by position (after the index's modules for ones it lacks), with their names, kernel sections and imports.
#[allow(clippy::too_many_arguments)]
fn update(index: &Index, closure: &[(&str, Hash)], inside: &[bool], changed: &[(u32, Hash)], names: &[Vec<u128>], sections: &[Hash], imports: &[Vec<u32>], mut mentioned: Vec<u128>) -> Vec<u8> {
    let n = index.count(0);
    let now: FxHashMap<u32, usize> = changed.iter().enumerate().map(|(i, c)| (c.0, i)).collect();
    let order: Vec<u32> = (0..n as u32).filter(|&p| inside[p as usize]).chain(changed.iter().map(|c| c.0).filter(|&p| p as usize >= n)).collect();
    assert_eq!(order.len(), closure.len());
    let mut to = vec![u32::MAX; n + changed.len()];
    for (new, &old) in order.iter().enumerate() { to[old as usize] = new as u32; }
    let spelled_new: FxHashMap<Hash, u128> = closure.iter().map(|(m, h)| (*h, spelled(m))).collect();
    let row_at = |p: usize| if p == n { index.count(2) } else { index.u32(index.at(0) + p * MODULE + 84) as usize };
    let (mut modules, mut edges, mut rows, mut count, mut row) = (Vec::new(), Vec::<u8>::new(), Vec::<u8>::new(), 0u32, 0u32);
    for &p in &order {
        let at = index.at(0) + p as usize * MODULE;
        match now.get(&p) {
            Some(&i) => { modules.extend(spelled_new[&changed[i].1].to_le_bytes()); modules.extend(changed[i].1); modules.extend(sections[i]); }
            None => modules.extend(&index.map[at..at + 80]),
        }
        modules.extend(count.to_le_bytes()); modules.extend(row.to_le_bytes());
        match now.get(&p) {
            Some(&i) => { for &j in &imports[i] { edges.extend(to[j as usize].to_le_bytes()); count += 1; } for x in &names[i] { rows.extend(x.to_le_bytes()); row += 1; } }
            None => {
                for j in index.imports(p as usize) { edges.extend(to[j as usize].to_le_bytes()); count += 1; }
                let (a, b) = (row_at(p as usize), row_at(p as usize + 1)); rows.extend(&index.map[index.at(2) + 16 * a..index.at(2) + 16 * b]); row += (b - a) as u32;
            }
        }
    }
    let mut fresh: Vec<(u128, u32, u32)> = names.iter().zip(changed).flat_map(|(v, c)| { let m = to[c.0 as usize]; v.iter().enumerate().map(move |(i, &x)| (x, m, i as u32)) }).collect();
    fresh.sort_unstable();
    let (mut sorted, mut repeated, mut last, mut fresh) = (Vec::with_capacity(24 * row as usize), Vec::new(), (0u128, u32::MAX), fresh.into_iter().peekable());
    let mut push = |x: (u128, u32, u32)| {
        if last.1 != u32::MAX && x.0 == last.0 && x.1 != last.1 && repeated.last() != Some(&x.0) { repeated.push(x.0); }
        last = (x.0, x.1); sorted.extend(x.0.to_le_bytes()); sorted.extend(x.1.to_le_bytes()); sorted.extend(x.2.to_le_bytes());
    };
    let at = index.at(3);
    for i in 0..index.count(3) {
        let m = index.u32(at + 24 * i + 16);
        if !inside[m as usize] || now.contains_key(&m) { continue; }
        let x = index.u128(at + 24 * i);
        while fresh.peek().is_some_and(|f| f.0 < x) { push(fresh.next().unwrap()); }
        push((x, to[m as usize], index.u32(at + 24 * i + 20)));
    }
    for f in fresh { push(f); }
    mentioned.extend((0..index.count(5)).map(|i| index.u128(index.at(5) + 16 * i))); mentioned.sort_unstable(); mentioned.dedup();
    let mut bytes = Vec::with_capacity(32 + modules.len() + edges.len() + rows.len() + sorted.len());
    for c in [order.len(), count as usize, row as usize, sorted.len() / 24, repeated.len(), mentioned.len(), 0, 0] { bytes.extend((c as u32).to_le_bytes()); }
    bytes.extend(modules); bytes.extend(edges); bytes.extend(rows); bytes.extend(sorted);
    for x in repeated.iter().chain(&mentioned) { bytes.extend(x.to_le_bytes()); }
    bytes
}

/// A readable summary of an index, the same for two indexes of the same closure whatever their modules' order, but for the
/// mentioned names, of which an updated index may keep more.
pub fn describe(path: &std::path::Path) {
    let index = Index { map: crate::artifact::map_immutable(&std::fs::File::open(path).unwrap()).unwrap() };
    let n = index.count(0); let module = |p: usize| index.u128(index.at(0) + p * MODULE);
    let mut lines: Vec<String> = (0..n).map(|p| { let at = index.at(0) + p * MODULE; let end = if p + 1 == n { index.count(2) } else { index.u32(at + MODULE + 84) as usize };
        format!("{:032x} {} {} {:?} {}", module(p), crate::artifact::hex(&index.map[at + 16..at + 48].try_into().unwrap()), crate::artifact::hex(&index.map[at + 48..at + 80].try_into().unwrap()), index.imports(p).map(|j| module(j as usize)).collect::<Vec<_>>(), blake3::hash(&index.map[index.at(2) + 16 * index.u32(at + 84) as usize..index.at(2) + 16 * end]).to_hex()) }).collect();
    let mut by_name: Vec<(u128, u128, u32)> = (0..index.count(3)).map(|i| { let at = index.at(3) + 24 * i; (index.u128(at), module(index.u32(at + 16) as usize), index.u32(at + 20)) }).collect();
    assert!(by_name.is_sorted_by_key(|x| x.0)); by_name.sort_unstable(); lines.sort();
    let mut h = blake3::Hasher::new(); for l in &lines { h.update(l.as_bytes()); } for x in &by_name { h.update(format!("{x:?}").as_bytes()); } h.update(&index.map[index.at(4)..index.at(5)]);
    println!("{} {n} modules, {} declarations, {} repeated, {} mentioned", h.finalize().to_hex(), by_name.len(), index.count(4), index.count(5));
}
