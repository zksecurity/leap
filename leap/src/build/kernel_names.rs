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

fn bodies(b: &[u8], me: u32, h: &Head, module: &FxHashMap<&str, u32>, heads: &[Head], wanted: &FxHashSet<u32>) -> Vec<(u32, Body)> {
    let mut r = Reader { b, at: h.terms_at };
    let owner: Vec<u32> = h.refs.iter().map(|(m, _)| module[m.as_str()]).collect();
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
                (digest(&[&rest, &x.0.to_le_bytes(), &x.1.to_le_bytes(), &a.to_le_bytes()]), digest(&[&rest, heads[x.0 as usize].decls[x.1 as usize].as_bytes(), &b.to_le_bytes()]))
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
    let read = super::par::map(&need, |&k| bodies(sec(k), k as u32, &heads[k], &module, &heads, &wanted[k]));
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
