//! `dump_addresses < EXPORT > TABLE`: one line per declaration of a Lean export, tab-separated:
//! name, kind, address, info, shape, type shape, direct hashed dependencies (comma-separated line numbers from 0).
//!
//! A shape is a digest of the declaration's own hashed content that names the constants it mentions instead of using
//! their addresses. Two declarations with one shape and different addresses differ only through a dependency.
//! Names are JSON strings of their components, so that numeric and string components stay apart.
use rustc_hash::{FxHashMap, FxHasher};
use std::hash::{Hash, Hasher};
use std::io::{BufWriter, Write};
use vlean_export::*;
use vlean_import::Import;

type Shape = (u64, u64);

fn shape(x: impl Hash) -> Shape {
    let run = |seed: u64| {
        let mut h = FxHasher::default();
        seed.hash(&mut h);
        x.hash(&mut h);
        // FxHash's low bits are weak: finish with a mixer.
        let mut z = h.finish();
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    };
    (run(0x9e3779b97f4a7c15), run(0x2545f4914f6cdd1d))
}

/// Shapes of the export's rows, by row index.
struct Shapes {
    names: Vec<Shape>,
    /// Levels keep their structure: parameters are positional, so their shape waits for the declaration.
    levels: Vec<Level>,
    exprs: Vec<ExprRecord>,
}
#[derive(Clone)]
enum Level {
    Zero,
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

fn put<T: Clone>(v: &mut Vec<T>, i: u32, x: T, fill: T) {
    if v.len() <= i as usize {
        v.resize(i as usize + 1, fill);
    }
    v[i as usize] = x;
}

impl Shapes {
    fn add(&mut self, r: &Record) {
        match r {
            Record::Name(i, n) => {
                let s = match n {
                    NameNode::Anon => shape(0u8),
                    NameNode::Str(p, s) => shape((1u8, self.names[*p as usize], s)),
                    NameNode::Num(p, s) => shape((2u8, self.names[*p as usize], s)),
                };
                put(&mut self.names, *i, s, (0, 0));
            }
            Record::Level(i, l) => {
                let l = match *l {
                    LevelRecord::Succ(a) => Level::Succ(a),
                    LevelRecord::Max(a, b) => Level::Max(a, b),
                    LevelRecord::IMax(a, b) => Level::IMax(a, b),
                    LevelRecord::Param(p) => Level::Param(p),
                };
                put(&mut self.levels, *i, l, Level::Zero);
            }
            Record::Expr(i, e) => put(&mut self.exprs, *i, e.clone(), ExprRecord::BVar(0)),
            _ => {}
        }
    }

    fn level(&self, l: u32, params: &[u32]) -> Shape {
        match self.levels[l as usize] {
            Level::Zero => shape(3u8),
            Level::Succ(a) => shape((4u8, self.level(a, params))),
            Level::Max(a, b) => shape((5u8, self.level(a, params), self.level(b, params))),
            Level::IMax(a, b) => shape((6u8, self.level(a, params), self.level(b, params))),
            Level::Param(p) => shape((7u8, params.iter().position(|&q| q == p))),
        }
    }

    /// The shape of a term, `memo` being the declaration's.
    fn expr(&self, root: u32, params: &[u32], memo: &mut FxHashMap<u32, Shape>) -> Shape {
        let mut stack = vec![(root, false)];
        while let Some((x, ready)) = stack.pop() {
            if memo.contains_key(&x) {
                continue;
            }
            let e = &self.exprs[x as usize];
            if !ready {
                stack.push((x, true));
                match *e {
                    ExprRecord::App(a, b) | ExprRecord::Lam(a, b) | ExprRecord::Pi(a, b) => {
                        stack.extend([(a, false), (b, false)])
                    }
                    ExprRecord::Let { ty, value, body, .. } => {
                        stack.extend([(ty, false), (value, false), (body, false)])
                    }
                    ExprRecord::Proj(_, _, a) | ExprRecord::MData(a) => stack.push((a, false)),
                    _ => {}
                }
                continue;
            }
            let s = match e {
                ExprRecord::BVar(i) => shape((10u8, i)),
                ExprRecord::Sort(l) => shape((11u8, self.level(*l, params))),
                ExprRecord::Const(n, us) => {
                    let us: Vec<_> = us.iter().map(|&u| self.level(u, params)).collect();
                    shape((12u8, self.names[*n as usize], us))
                }
                ExprRecord::App(a, b) => shape((13u8, memo[a], memo[b])),
                ExprRecord::Lam(a, b) => shape((14u8, memo[a], memo[b])),
                ExprRecord::Pi(a, b) => shape((15u8, memo[a], memo[b])),
                ExprRecord::Let { ty, value, body, .. } => {
                    shape((16u8, memo[ty], memo[value], memo[body]))
                }
                ExprRecord::Proj(n, i, a) => shape((17u8, self.names[*n as usize], i, memo[a])),
                ExprRecord::Nat(n) => shape((18u8, n.to_string())),
                ExprRecord::Str(s) => shape((19u8, s.to_string())),
                ExprRecord::MData(a) => memo[a],
            };
            memo.insert(x, s);
        }
        memo[&root]
    }
}

/// The shapes of a declaration's names: (name, own shape, type shape).
fn decl_shapes(s: &Shapes, d: &DeclRecord, out: &mut FxHashMap<u32, (Shape, Shape)>) {
    let memo = &mut FxHashMap::default();
    match d {
        DeclRecord::Axiom(d) => {
            let t = s.expr(d.ty, &d.level_params, memo);
            out.insert(d.name, (shape((20u8, d.level_params.len(), t)), t));
        }
        DeclRecord::Def(d) => {
            let t = s.expr(d.ty, &d.level_params, memo);
            let v = s.expr(d.value, &d.level_params, memo);
            out.insert(d.name, (shape((21u8, d.level_params.len(), t, v)), t));
        }
        DeclRecord::Thm(d) => {
            let t = s.expr(d.ty, &d.level_params, memo);
            out.insert(d.name, (shape((22u8, d.level_params.len(), t)), t));
        }
        DeclRecord::Opaque(d) => {
            let t = s.expr(d.ty, &d.level_params, memo);
            let v = s.expr(d.value, &d.level_params, memo);
            out.insert(d.name, (shape((23u8, d.level_params.len(), t, v)), t));
        }
        DeclRecord::Quot(d) => {
            let t = s.expr(d.ty, &d.level_params, memo);
            out.insert(d.name, (shape((24u8, t)), t));
        }
        DeclRecord::Inductive(d) => {
            let ps = &d.types[0].level_params;
            let mut own = vec![];
            for t in &d.types {
                own.push((s.names[t.name as usize], s.expr(t.ty, ps, memo)));
                for c in &t.ctors {
                    let c = d.ctors.iter().find(|x| x.name == *c).unwrap();
                    own.push((s.names[c.name as usize], s.expr(c.ty, ps, memo)));
                }
            }
            for r in &d.recs {
                let memo = &mut FxHashMap::default();
                own.push((s.names[r.name as usize], s.expr(r.ty, &r.level_params, memo)));
                for rule in &r.rules {
                    let rhs = s.expr(rule.rhs, &r.level_params, memo);
                    own.push((s.names[rule.ctor as usize], rhs));
                }
            }
            let own = shape((25u8, ps.len(), d.types[0].num_params, &own));
            for n in d.member_names() {
                out.insert(n, (own, own));
            }
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut import = Import::new();
    // Row 0 of both tables is implicit: the anonymous name and level zero.
    let mut shapes = Shapes {
        names: vec![shape(0u8)],
        levels: vec![Level::Zero],
        exprs: vec![],
    };
    let mut decls = vec![];
    stream(
        std::io::stdin().lock(),
        |_| {},
        |batches| -> Result<(), RecordError> {
            for batch in batches {
                let batch = batch?;
                for r in &batch.records {
                    shapes.add(r);
                    if let Record::Decl(d) = r {
                        decls.push((**d).clone());
                    }
                }
                import.add(&batch);
            }
            Ok(())
        },
    )?;
    import.finish();
    let found = vlean_import::parallel::each(
        decls.chunks(decls.len().div_ceil(64)).collect(),
        |chunk: &[DeclRecord]| {
            let mut out = FxHashMap::default();
            chunk.iter().for_each(|d| decl_shapes(&shapes, d, &mut out));
            out
        },
    );
    let mut own = FxHashMap::default();
    found.into_iter().for_each(|m| own.extend(m));
    let hashed: FxHashMap<u32, &DeclRecord> = decls
        .iter()
        .filter_map(|d| match d {
            DeclRecord::Thm(t) => Some((t.name, d)),
            _ => None,
        })
        .collect();
    let mut out = BufWriter::new(std::io::stdout().lock());
    let hex = |d: &vlean_hash::Digest| -> String {
        vlean_hash::to_u32s(d).iter().map(|w| format!("{w:08x}")).collect()
    };
    for d in &import.decls {
        // A theorem's proof is not hashed: its dependencies are those of its type alone.
        let deps: Vec<String> = match hashed.get(&d.name) {
            Some(DeclRecord::Thm(t)) => {
                let (mut seen, mut stack, mut deps) =
                    (rustc_hash::FxHashSet::default(), vec![t.ty], vec![]);
                while let Some(x) = stack.pop() {
                    if !seen.insert(x) {
                        continue;
                    }
                    match shapes.exprs[x as usize] {
                        ExprRecord::App(a, b) | ExprRecord::Lam(a, b) | ExprRecord::Pi(a, b) => {
                            stack.extend([a, b])
                        }
                        ExprRecord::Let { ty, value, body, .. } => stack.extend([ty, value, body]),
                        ExprRecord::MData(a) => stack.push(a),
                        ExprRecord::Proj(n, _, a) => {
                            stack.push(a);
                            deps.push(n);
                        }
                        ExprRecord::Const(n, _) => deps.push(n),
                        _ => {}
                    }
                }
                deps.sort_unstable();
                deps.dedup();
                deps.iter().filter_map(|n| import.by_name.get(n)).map(|i| i.to_string()).collect()
            }
            _ => d.deps.iter().map(|i| i.to_string()).collect(),
        };
        let name: Vec<serde_json::Value> = import
            .name_parts(d.name)
            .into_iter()
            .map(|p| match p {
                vlean_hash::NamePart::Str(s) => s.into(),
                vlean_hash::NamePart::Num(n) => serde_json::Value::Number(n.parse().unwrap()),
            })
            .collect();
        let (s, t) = own[&d.name];
        writeln!(
            out,
            "{}\t{:?}\t{}\t{}\t{:016x}{:016x}\t{:016x}{:016x}\t{}",
            serde_json::to_string(&name)?,
            d.kind,
            hex(&d.address),
            hex(&d.info),
            s.0,
            s.1,
            t.0,
            t.1,
            deps.join(",")
        )?;
    }
    eprintln!("{} declarations, {} skipped units", import.decls.len(), import.skipped.units.len());
    Ok(())
}
