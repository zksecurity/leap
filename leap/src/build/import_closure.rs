//! What each module of a set or a plan is built over ([`Imports`]) when each module of it has a given artifact: for who asks whether modules fit
//! together that it did not build. A build asks [`super::artifacts::Artifacts`], which knows its own.
#![forbid(unsafe_code)]
use crate::artifact::{DirectImport, Hash, ImportRef, Imports};
use rustc_hash::FxHashMap;

/// The modules `names`, outside the toolchain or in it, with the import closure of some of them.
pub(crate) struct ImportGraph<'a> {
    names: Vec<&'a str>,
    /// Each module's direct imports outside the toolchain, in source order, repeats included.
    direct: Vec<Vec<usize>>,
    /// The modules in the order of their names.
    by_name: Vec<usize>,
    /// The import closure outside the toolchain of each module below a root, or a root: a bit for each place in `by_name`.
    below: Vec<Option<Box<[u64]>>>,
}

impl<'a> ImportGraph<'a> {
    /// Those of `names`, which are distinct, with the direct imports `direct` outside the toolchain, for the closures of `roots`. An error is a
    /// module that imports itself through others.
    pub fn new(names: Vec<&'a str>, direct: Vec<Vec<usize>>, roots: impl IntoIterator<Item = usize>) -> Result<Self, usize> {
        let mut by_name: Vec<usize> = (0..names.len()).collect();
        by_name.sort_unstable_by_key(|&k| names[k]);
        let mut rank = vec![0; names.len()];
        for (r, &k) in by_name.iter().enumerate() { rank[k] = r; }
        let mut below: Vec<Option<Box<[u64]>>> = vec![None; names.len()];
        let mut entered = vec![false; names.len()];
        let mut stack: Vec<(usize, bool)> = Vec::new();
        for root in roots {
            stack.push((root, false));
            while let Some((k, done)) = stack.pop() {
                if below[k].is_some() { continue; }
                if done {
                    let mut bits = vec![0u64; names.len().div_ceil(64)].into_boxed_slice();
                    for &j in &direct[k] {
                        // Entered before `k` and not done: `k` is below it.
                        let theirs = below[j].as_deref().ok_or(j)?;
                        for (dst, src) in bits.iter_mut().zip(theirs) { *dst |= src; }
                        bits[rank[j] / 64] |= 1 << (rank[j] % 64);
                    }
                    below[k] = Some(bits);
                } else if !std::mem::replace(&mut entered[k], true) {
                    stack.push((k, true));
                    stack.extend(direct[k].iter().filter(|&&j| below[j].is_none()).map(|&j| (j, false)));
                }
            }
        }
        Ok(ImportGraph { names, direct, by_name, below })
    }

    /// What module `k`, a root or below one, is over when each module `j` of its closure has the artifact `artifact(j)` (its hash, and whether
    /// it is a stand-in's); none when one has none.
    pub fn imports(&self, k: usize, artifact: impl Fn(usize) -> Option<(Hash, bool)>) -> Option<Imports> {
        let closure = ones(self.below[k].as_deref().expect("a module below a root")).map(|r| {
            let j = self.by_name[r];
            artifact(j).map(|(hash, stand_in)| ImportRef { module: self.names[j], hash, stand_in })
        }).collect::<Option<Vec<_>>>()?;
        Some(Imports::over(self.direct[k].iter().map(|&j| self.names[j]), closure.into_iter()))
    }
}

/// A module as its artifact names it, with that artifact.
#[derive(Clone, Copy)]
pub(crate) struct Node<'a> {
    pub module: &'a str,
    pub hash: Hash,
    /// Whether the artifact is a stand-in's.
    pub stand_in: bool,
    pub direct: &'a [DirectImport],
}

/// Modules outside the toolchain with their artifacts, and what some of them are over when they are over these.
pub(crate) struct Closures<'a> {
    nodes: Vec<Node<'a>>,
    graph: ImportGraph<'a>,
}

impl<'a> Closures<'a> {
    /// Those of `nodes`, for the modules at the places `which`. Each module imports only others of them and those that `in_toolchain` names.
    /// An error names the module that is given twice, the import that is missing, or a module that imports itself through others.
    pub fn of(nodes: Vec<Node<'a>>, which: impl IntoIterator<Item = usize>, in_toolchain: impl Fn(&str) -> bool) -> Result<Self, String> {
        let mut at: FxHashMap<&str, usize> = FxHashMap::with_capacity_and_hasher(nodes.len(), Default::default());
        for (k, n) in nodes.iter().enumerate() {
            if at.insert(n.module, k).is_some() { return Err(format!("`{}` is given twice", n.module)); }
        }
        let direct = nodes.iter().map(|n| n.direct.iter().filter(|d| !in_toolchain(&d.module))
            .map(|d| at.get(d.module.as_str()).copied().ok_or_else(|| format!("`{}` imports `{}`, which is missing", n.module, d.module)))
            .collect()).collect::<Result<_, _>>()?;
        let graph = ImportGraph::new(nodes.iter().map(|n| n.module).collect(), direct, which)
            .map_err(|k| format!("`{}` imports itself through others", nodes[k].module))?;
        Ok(Closures { nodes, graph })
    }

    /// What the module at the place `k`, one of `which` or below one, is over when it is over these.
    pub fn imports(&self, k: usize) -> Imports {
        self.graph.imports(k, |j| Some((self.nodes[j].hash, self.nodes[j].stand_in))).expect("an artifact of each")
    }
}

/// The places of the ones among `bits`, in order.
pub(crate) fn ones(bits: &[u64]) -> impl Iterator<Item = usize> + '_ {
    bits.iter().enumerate().flat_map(|(w, &word)| {
        let mut left = word;
        std::iter::from_fn(move || {
            if left == 0 { return None; }
            let b = left.trailing_zeros() as usize;
            left &= left - 1;
            Some(w * 64 + b)
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn direct(names: &[&str]) -> Vec<DirectImport> {
        names.iter().map(|n| DirectImport { module: n.to_string(), public: true, all: false, meta: false }).collect()
    }

    /// The answer of an artifact that lists its whole import closure beside [`Imports`]', for one change at a time at every place of a graph.
    #[test]
    fn imports_answer_as_the_whole_list_does() {
        // Two ways to `A`, a module that no other sees, and imports of the toolchain; not in an order in which each comes after its imports.
        let graph: [(&str, &[&str]); 7] = [("Top", &["K", "Init"]), ("Z", &["Init"]), ("A", &["Lean", "Z"]), ("M.B", &["A"]), ("M", &["A", "Z", "A"]), ("K", &["M.B", "M"]), ("Alone", &[])];
        let directs: Vec<Vec<DirectImport>> = graph.iter().map(|(_, d)| direct(d)).collect();
        let closures = |hashes: &[(Hash, bool)]| {
            let nodes = graph.iter().zip(&directs).zip(hashes).map(|(((module, _), direct), &(hash, stand_in))| Node { module, hash, stand_in, direct }).collect();
            Closures::of(nodes, 0..graph.len(), |m| ["Init", "Lean"].contains(&m)).unwrap()
        };
        let base: Vec<(Hash, bool)> = (0..7u8).map(|i| ([i; 32], i == 6)).collect();
        // The list of a module: its closure, each module with its artifact and mark.
        let list = |hashes: &[(Hash, bool)], top: usize| -> Vec<(String, Hash, bool)> {
            let mut below = std::collections::BTreeMap::new();
            let mut stack = vec![top];
            while let Some(k) = stack.pop() {
                for j in graph[k].1.iter().filter_map(|m| graph.iter().position(|g| g.0 == *m)) {
                    if below.insert(graph[j].0, j).is_none() { stack.push(j); }
                }
            }
            below.into_iter().map(|(module, j)| (module.to_owned(), hashes[j].0, hashes[j].1)).collect()
        };
        assert_eq!(list(&base, 0).iter().map(|i| i.0.as_str()).collect::<Vec<_>>(), ["A", "K", "M", "M.B", "Z"]);
        for changed in 0..graph.len() {
            for kind in 0..2 {
                let mut other = base.clone();
                if kind == 0 { other[changed].0[31] ^= 1 } else { other[changed].1 ^= true }
                for top in 0..graph.len() {
                    let [was, is] = [&base, &other].map(|h| closures(h).imports(top));
                    assert_eq!(was == is, list(&base, top) == list(&other, top), "{} over another {}", graph[top].0, graph[changed].0);
                    assert_eq!(was.direct() == is.direct(), !graph[top].1.contains(&graph[changed].0));
                }
            }
        }
        assert!(!closures(&base).imports(0).stand_ins(), "`Alone` is below no module");
    }

    #[test]
    fn modules_that_do_not_make_a_set_are_named() {
        let [a, b, c] = [direct(&["B"]), direct(&["C"]), direct(&["A"])];
        let node = |module, direct| Node { module, hash: [0; 32], stand_in: false, direct };
        let of = |nodes: Vec<Node<'_>>| Closures::of(nodes.clone(), 0..nodes.len(), |_| false).err().expect("no set");
        assert_eq!(of(vec![node("A", &a), node("B", &b)]), "`B` imports `C`, which is missing");
        assert!(of(vec![node("A", &a), node("B", &b), node("C", &c)]).ends_with("imports itself through others"));
        assert_eq!(of(vec![node("A", &[]), node("A", &[])]), "`A` is given twice");
        let own = direct(&["A"]);
        assert_eq!(of(vec![node("A", &own)]), "`A` imports itself through others");
    }

    #[test]
    fn a_module_below_one_without_an_artifact_has_no_imports() {
        let graph = ImportGraph::new(vec!["A", "B", "C"], vec![vec![], vec![0], vec![]], [1, 2]).unwrap();
        assert_eq!(graph.imports(1, |_| None), None);
        assert!(graph.imports(2, |_| None).is_some_and(|i| i.direct().is_empty()));
        assert_eq!(graph.imports(1, |_| Some(([1; 32], true))).map(|i| i.stand_ins()), Some(true));
    }
}
