use super::encoding::HashError;
use super::verifier::VerifyVerdict;
use super::*;
use crate::declaration::{Declaration, Safety, Signature};
use crate::env::Hints;
use crate::parse::Input;
use crate::term::{universe_args, Node};
use num_bigint::BigUint;
use std::num::NonZeroUsize;

#[test]
fn poseidon2_known_vectors() {
    let input: [u32; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];
    let expected: [u32; 16] = [
        1906786279, 1737026427, 1959749225, 700325316, 1638050605, 1021608788, 1726691001,
        1761127344, 1552405120, 417318995, 36799261, 1215172152, 614923223, 1300746575,
        957311597, 304856115,
    ];
    assert_eq!(poseidon2::permute(input), expected);

    let a: Digest = [1, 2, 3, 4, 5, 6, 7, 8];
    let b: Digest = [9, 10, 11, 12, 13, 14, 15, 16];
    let expected_c: Digest = [
        1673702101, 1525859235, 120947565, 429360971, 1845930432, 111235026, 438992771,
        1404408241,
    ];
    assert_eq!(poseidon2::compress(&a, &b), expected_c);
}

#[test]
fn base24_digits_match_reference() {
    fn decimal_to_base24(dec: &str) -> Vec<u32> {
        let mut digits: Vec<u32> = Vec::new();
        for b in dec.bytes() {
            let mut carry = (b - b'0') as u64;
            for d in &mut digits {
                let v = (*d as u64) * 10 + carry;
                *d = (v & 0x00FF_FFFF) as u32;
                carry = v >> 24;
            }
            if carry > 0 {
                digits.push(carry as u32);
            }
        }
        digits
    }

    let cases = [
        "0",
        "1",
        "42",
        "16777215",
        "16777216",
        "4294967295",
        "4294967296",
        "281474976710656",
        "18446744073709551615",
        "18446744073709551616",
        "22300745198530623141535718272648361505980416",
        "22300745198530623141535718272648361505980417",
        "99999999999999999999999999999999999999999999999999999999999999",
    ];
    for dec in cases {
        let n: BigUint = dec.parse().unwrap();
        assert_eq!(encoding::biguint_base24_digits(&n), decimal_to_base24(dec), "case {dec}");
    }
}

#[test]
fn vlean_hash_vectors_file() {
    assert_eq!(encoding::HASH_VERSION, 6);
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/vlean-hash-vectors.json");
    let text = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("missing vlean hash vectors fixture {}: {e}", path.display()));
    let mut doc = crate::json::Document::default();
    let root = doc.parse(&text).unwrap();
    let cases = root.field("cases").unwrap().elements().unwrap();
    let mut outputs: rustc_hash::FxHashMap<String, rustc_hash::FxHashMap<String, Digest>> =
        rustc_hash::FxHashMap::default();

    fn parse_digest(v: crate::json::Value<'_>) -> Digest {
        let mut out = [0u32; 8];
        for (i, el) in v.elements().unwrap().enumerate() {
            out[i] = el.as_u64().unwrap() as u32;
        }
        out
    }

    fn resolve_ref(
        v: crate::json::Value<'_>,
        outputs: &rustc_hash::FxHashMap<String, rustc_hash::FxHashMap<String, Digest>>,
    ) -> Digest {
        if let Ok(d) = v.field("digest") {
            return parse_digest(d);
        }
        let r = v.field("ref").unwrap().as_str().unwrap();
        let (c, f) = r.split_once('/').unwrap();
        outputs[c][f]
    }

    fn hash_level_json(v: crate::json::Value<'_>) -> Digest {
        if let Ok(s) = v.as_str() {
            assert_eq!(&*s, "zero");
            return encoding::level_zero();
        }
        if let Ok(i) = v.field("param") {
            return encoding::level_param(i.as_u64().unwrap()).unwrap();
        }
        if let Ok(a) = v.field("succ") {
            return encoding::level_succ(&hash_level_json(a));
        }
        if let Ok(pair) = v.field("max") {
            let mut els = pair.elements().unwrap();
            let a = hash_level_json(els.next().unwrap());
            let b = hash_level_json(els.next().unwrap());
            return encoding::level_max(&a, &b);
        }
        if let Ok(pair) = v.field("imax") {
            let mut els = pair.elements().unwrap();
            let a = hash_level_json(els.next().unwrap());
            let b = hash_level_json(els.next().unwrap());
            return encoding::level_imax(&a, &b);
        }
        panic!("unexpected level json");
    }

    fn hash_levels_json(v: crate::json::Value<'_>) -> Digest {
        let ds: Vec<Digest> = v.elements().unwrap().map(hash_level_json).collect();
        encoding::level_list(&ds).unwrap()
    }

    fn hash_name_json(v: crate::json::Value<'_>) -> Digest {
        let mut d = encoding::name_anon();
        for part in v.elements().unwrap() {
            if let Ok(s) = part.as_str() {
                d = encoding::name_str(&d, &s).unwrap();
            } else {
                let n = part.field("num").unwrap();
                let big: BigUint = if let Ok(s) = n.as_str() {
                    s.parse().unwrap()
                } else {
                    BigUint::from(n.as_u64().unwrap())
                };
                d = encoding::name_num(&d, &big).unwrap();
            }
        }
        d
    }

    #[derive(Clone, Copy)]
    enum Mode {
        Plain,
        BlockRelative,
        Interface,
        Normal(Digest),
    }

    fn hash_expr_json(
        v: crate::json::Value<'_>,
        mode: Mode,
        outputs: &rustc_hash::FxHashMap<String, rustc_hash::FxHashMap<String, Digest>>,
    ) -> Digest {
        if let Ok(inner) = v.field("mdata") {
            return hash_expr_json(inner, mode, outputs);
        }
        if let Ok(i) = v.field("bvar") {
            return encoding::expr_bvar(i.as_u64().unwrap()).unwrap();
        }
        if let Ok(l) = v.field("sort") {
            return encoding::expr_sort(&hash_level_json(l));
        }
        if let Ok(arr) = v.field("const") {
            let mut els = arr.elements().unwrap();
            let a = resolve_ref(els.next().unwrap(), outputs);
            let ls = hash_levels_json(els.next().unwrap());
            return encoding::expr_const(&a, &ls);
        }
        if let Ok(arr) = v.field("member") {
            let mut els = arr.elements().unwrap();
            let role = els.next().unwrap().as_u64().unwrap();
            let i = els.next().unwrap().as_u64().unwrap();
            let j = els.next().unwrap().as_u64().unwrap();
            let ls = hash_levels_json(els.next().unwrap());
            return match mode {
                Mode::BlockRelative => {
                    assert_eq!(role, encoding::role::INDUCTIVE);
                    encoding::expr_self(i, &ls).unwrap()
                }
                Mode::Interface => {
                    let r = encoding::member_reference(role, i, j).unwrap();
                    encoding::expr_const(&r, &ls)
                }
                Mode::Normal(block) => {
                    let a = encoding::member_address(&block, role, i, j).unwrap();
                    encoding::expr_const(&a, &ls)
                }
                Mode::Plain => panic!("member in plain mode"),
            };
        }
        if let Ok(arr) = v.field("app") {
            let mut els = arr.elements().unwrap();
            let f = hash_expr_json(els.next().unwrap(), mode, outputs);
            let a = hash_expr_json(els.next().unwrap(), mode, outputs);
            return encoding::expr_app(&f, &a);
        }
        if let Ok(arr) = v.field("lam") {
            let mut els = arr.elements().unwrap();
            let t = hash_expr_json(els.next().unwrap(), mode, outputs);
            let b = hash_expr_json(els.next().unwrap(), mode, outputs);
            return encoding::expr_lam(&t, &b);
        }
        if let Ok(arr) = v.field("pi") {
            let mut els = arr.elements().unwrap();
            let t = hash_expr_json(els.next().unwrap(), mode, outputs);
            let b = hash_expr_json(els.next().unwrap(), mode, outputs);
            return encoding::expr_pi(&t, &b);
        }
        if let Ok(arr) = v.field("let") {
            let mut els = arr.elements().unwrap();
            let t = hash_expr_json(els.next().unwrap(), mode, outputs);
            let val = hash_expr_json(els.next().unwrap(), mode, outputs);
            let b = hash_expr_json(els.next().unwrap(), mode, outputs);
            return encoding::expr_let(&t, &val, &b);
        }
        if let Ok(arr) = v.field("proj") {
            let mut els = arr.elements().unwrap();
            let s = resolve_ref(els.next().unwrap(), outputs);
            let idx = els.next().unwrap().as_u64().unwrap();
            let e = hash_expr_json(els.next().unwrap(), mode, outputs);
            return encoding::expr_proj(&s, idx, &e).unwrap();
        }
        if let Ok(n) = v.field("nat") {
            let s = n.as_str().unwrap();
            let big: BigUint = s.parse().unwrap();
            return encoding::expr_nat(&big).unwrap();
        }
        if let Ok(s) = v.field("str") {
            return encoding::expr_str(&s.as_str().unwrap()).unwrap();
        }
        panic!("unexpected expr json");
    }

    let mut checked = 0usize;
    for c in cases {
        let cname = c.field("name").unwrap().as_str().unwrap().into_owned();
        let kind = c.field("kind").unwrap().as_str().unwrap().into_owned();
        let expect = c.field("expect").unwrap();
        let mut case_out: rustc_hash::FxHashMap<String, Digest> = rustc_hash::FxHashMap::default();
        match kind.as_str() {
            "permutation" => {
                let mut inp = [0u32; 16];
                for (i, el) in c.field("input").unwrap().elements().unwrap().enumerate() {
                    inp[i] = el.as_u64().unwrap() as u32;
                }
                let mut exp = [0u32; 16];
                for (i, el) in expect.field("output").unwrap().elements().unwrap().enumerate() {
                    exp[i] = el.as_u64().unwrap() as u32;
                }
                assert_eq!(poseidon2::permute(inp), exp, "case {cname}");
                checked += 1;
            }
            "compress" => {
                let d = poseidon2::compress(
                    &parse_digest(c.field("a").unwrap()),
                    &parse_digest(c.field("b").unwrap()),
                );
                assert_eq!(d, parse_digest(expect.field("digest").unwrap()), "case {cname}");
                case_out.insert("digest".into(), d);
                checked += 1;
            }
            "level" => {
                let d = hash_level_json(c.field("level").unwrap());
                assert_eq!(d, parse_digest(expect.field("digest").unwrap()), "case {cname}");
                case_out.insert("digest".into(), d);
                checked += 1;
            }
            "level_list" => {
                let d = hash_levels_json(c.field("levels").unwrap());
                assert_eq!(d, parse_digest(expect.field("digest").unwrap()), "case {cname}");
                case_out.insert("digest".into(), d);
                checked += 1;
            }
            "expr" => {
                let d = hash_expr_json(c.field("expr").unwrap(), Mode::Plain, &outputs);
                assert_eq!(d, parse_digest(expect.field("digest").unwrap()), "case {cname}");
                case_out.insert("digest".into(), d);
                checked += 1;
            }
            "name" => {
                let d = hash_name_json(c.field("lean_name").unwrap());
                assert_eq!(d, parse_digest(expect.field("digest").unwrap()), "case {cname}");
                case_out.insert("digest".into(), d);
                checked += 1;
            }
            "axiom" | "theorem" | "def" | "opaque" => {
                let u = c.field("u").unwrap().as_u64().unwrap();
                let name = hash_name_json(c.field("lean_name").unwrap());
                let ty = hash_expr_json(c.field("type").unwrap(), Mode::Plain, &outputs);
                let ai = match kind.as_str() {
                    "axiom" => encoding::axiom(u, &name, &ty).unwrap(),
                    "theorem" => encoding::theorem(u, &name, &ty).unwrap(),
                    "def" => {
                        let val = hash_expr_json(c.field("value").unwrap(), Mode::Plain, &outputs);
                        encoding::definition(u, &name, &ty, &val).unwrap()
                    }
                    "opaque" => {
                        let val = hash_expr_json(c.field("value").unwrap(), Mode::Plain, &outputs);
                        encoding::opaque(u, &name, &ty, &val).unwrap()
                    }
                    _ => unreachable!(),
                };
                assert_eq!(ai.address, parse_digest(expect.field("address").unwrap()), "case {cname}/address");
                assert_eq!(ai.info, parse_digest(expect.field("info").unwrap()), "case {cname}/info");
                case_out.insert("address".into(), ai.address);
                case_out.insert("info".into(), ai.info);
                checked += 1;
            }
            "block" | "nested_block" => {
                let u = c.field("u").unwrap().as_u64().unwrap();
                let params = c.field("numParams").unwrap().as_u64().unwrap();
                let mut specs = Vec::new();
                for (i, t) in c.field("types").unwrap().elements().unwrap().enumerate() {
                    let tname = hash_name_json(t.field("lean_name").unwrap());
                    let tty = hash_expr_json(t.field("type").unwrap(), Mode::BlockRelative, &outputs);
                    assert_eq!(tty, parse_digest(expect.field(&format!("rel.ind.{i}.type")).unwrap()), "case {cname}/rel.ind.{i}.type");
                    let mut ctors = Vec::new();
                    for (j, ct) in t.field("ctors").unwrap().elements().unwrap().enumerate() {
                        let cn = hash_name_json(ct.field("lean_name").unwrap());
                        let ct_ty = hash_expr_json(ct.field("type").unwrap(), Mode::BlockRelative, &outputs);
                        assert_eq!(ct_ty, parse_digest(expect.field(&format!("rel.ctor.{i}.{j}.type")).unwrap()), "case {cname}/rel.ctor.{i}.{j}.type");
                        ctors.push((cn, ct_ty));
                    }
                    specs.push(encoding::ind_spec(&tname, &tty, &ctors).unwrap());
                }
                let structural = encoding::block_structure(u, params, &specs).unwrap();
                let compute_members = |mode: Mode| -> Vec<(u64, u64, u64, String, Digest)> {
                    let mut out = Vec::new();
                    let mut ctors_out = Vec::new();
                    let mut recs_v = Vec::new();
                    for (i, t) in c.field("types").unwrap().elements().unwrap().enumerate() {
                        let tname = hash_name_json(t.field("lean_name").unwrap());
                        let tty = hash_expr_json(t.field("type").unwrap(), mode, &outputs);
                        let nidx = t.field("numIndices").unwrap().as_u64().unwrap();
                        let is_rec = t.field("isRec").unwrap().as_bool().unwrap();
                        let ctor_list: Vec<_> = t.field("ctors").unwrap().elements().unwrap().collect();
                        let info = encoding::inductive_info(&tname, u, params, nidx, ctor_list.len() as u64, is_rec, &tty).unwrap();
                        out.push((0, i as u64, 0, format!("ind.{i}"), info));
                        for (j, ct) in ctor_list.into_iter().enumerate() {
                            let cn = hash_name_json(ct.field("lean_name").unwrap());
                            let cty = hash_expr_json(ct.field("type").unwrap(), mode, &outputs);
                            let nfields = ct.field("numFields").unwrap().as_u64().unwrap();
                            let cinfo = encoding::constructor_info(&cn, u, params, nfields, &cty).unwrap();
                            ctors_out.push((1, i as u64, j as u64, format!("ctor.{i}.{j}"), cinfo));
                        }
                        recs_v.push(t.field("rec").unwrap());
                    }
                    out.extend(ctors_out);
                    if let Ok(aux) = c.field("auxiliary") {
                        for r in aux.elements().unwrap() {
                            recs_v.push(r);
                        }
                    }
                    for (i, r) in recs_v.into_iter().enumerate() {
                        let rn = hash_name_json(r.field("lean_name").unwrap());
                        let ru = r.field("u").unwrap().as_u64().unwrap();
                        let rty = hash_expr_json(r.field("type").unwrap(), mode, &outputs);
                        let nidx = r.field("numIndices").unwrap().as_u64().unwrap();
                        let nmot = r.field("numMotives").unwrap().as_u64().unwrap();
                        let nmin = r.field("numMinors").unwrap().as_u64().unwrap();
                        let rk = r.field("k").unwrap().as_bool().unwrap();
                        let mut rules = Vec::new();
                        for rr in r.field("rules").unwrap().elements().unwrap() {
                            let nfields = rr.field("nfields").unwrap().as_u64().unwrap();
                            let ctor_v = rr.field("ctor").unwrap();
                            let ctor_d = if ctor_v.field("digest").is_ok() || ctor_v.field("ref").is_ok() {
                                resolve_ref(ctor_v, &outputs)
                            } else {
                                let mut els = ctor_v.elements().unwrap();
                                let ci = els.next().unwrap().as_u64().unwrap();
                                let cj = els.next().unwrap().as_u64().unwrap();
                                match mode {
                                    Mode::Interface => encoding::member_reference(1, ci, cj).unwrap(),
                                    Mode::Normal(b) => encoding::member_address(&b, 1, ci, cj).unwrap(),
                                    _ => unreachable!(),
                                }
                            };
                            let rhs = hash_expr_json(rr.field("rhs").unwrap(), mode, &outputs);
                            rules.push(encoding::rec_rule(&ctor_d, nfields, &rhs).unwrap());
                        }
                        let rinfo = encoding::recursor_info(&rn, ru, params, nidx, nmot, nmin, rk, &rty, &rules).unwrap();
                        out.push((2, i as u64, 0, format!("rec.{i}"), rinfo));
                    }
                    out
                };
                let rel_members = compute_members(Mode::Interface);
                let mut ifaces = Vec::new();
                for (r, i, j, _, info) in &rel_members {
                    ifaces.push(encoding::member_interface(*r, *i, *j, info).unwrap());
                }
                let block = encoding::bind_block(&structural, &encoding::interface_root(&ifaces).unwrap());
                assert_eq!(block, parse_digest(expect.field("block").unwrap()), "case {cname}/block");
                case_out.insert("block".into(), block);
                for (r, i, j, key, info) in compute_members(Mode::Normal(block)) {
                    let addr = encoding::member_address(&block, r, i, j).unwrap();
                    assert_eq!(addr, parse_digest(expect.field(&format!("{key}.address")).unwrap()), "case {cname}/{key}.address");
                    assert_eq!(info, parse_digest(expect.field(&format!("{key}.info")).unwrap()), "case {cname}/{key}.info");
                    case_out.insert(format!("{key}.address"), addr);
                    case_out.insert(format!("{key}.info"), info);
                }
                checked += 1;
            }
            "quot" => {
                let eq = resolve_ref(c.field("eq").unwrap(), &outputs);
                let pkg = encoding::quot_package(&eq);
                assert_eq!(pkg, parse_digest(expect.field("package").unwrap()), "case {cname}/package");
                case_out.insert("package".into(), pkg);
                for m in c.field("members").unwrap().elements().unwrap() {
                    let mk = m.field("kind").unwrap().as_u64().unwrap();
                    let mu = m.field("u").unwrap().as_u64().unwrap();
                    let mty = hash_expr_json(m.field("type").unwrap(), Mode::Plain, &outputs);
                    let ai = encoding::quot_member(&pkg, mk, mu, &mty).unwrap();
                    assert_eq!(ai.address, parse_digest(expect.field(&format!("quot.{mk}.address")).unwrap()), "case {cname}/quot.{mk}.address");
                    assert_eq!(ai.info, parse_digest(expect.field(&format!("quot.{mk}.info")).unwrap()), "case {cname}/quot.{mk}.info");
                    case_out.insert(format!("quot.{mk}.address"), ai.address);
                    case_out.insert(format!("quot.{mk}.info"), ai.info);
                }
                checked += 1;
            }
            _ => {
                // Save expected digests for tree/core/axset/judgment cases that earlier cases don't reference.
                if let Ok(d) = expect.field("digest") {
                    case_out.insert("digest".into(), parse_digest(d));
                }
                if let Ok(d) = expect.field("address") {
                    case_out.insert("address".into(), parse_digest(d));
                }
                if let Ok(d) = expect.field("info") {
                    case_out.insert("info".into(), parse_digest(d));
                }
            }
        }
        outputs.insert(cname, case_out);
    }
    assert!(checked >= 40, "expected to verify >=40 vector cases, verified {checked}");
}

/// Test-only predecessor plan helper that feeds the exact production `StatementHasher::new`.
struct TestPlan {
    allowed_decls: rustc_hash::FxHashSet<crate::term::Name>,
    original_names: rustc_hash::FxHashMap<crate::term::Name, crate::term::Name>,
    block_recursors: rustc_hash::FxHashMap<crate::term::Name, Vec<crate::term::Name>>,
    implicit_pins: hasher::ImplicitPins,
}

impl TestPlan {
    fn from_input(input: &Input) -> Self {
        let mut allowed_decls = rustc_hash::FxHashSet::default();
        let mut original_names = rustc_hash::FxHashMap::default();
        let mut block_recursors = rustc_hash::FxHashMap::default();
        let mut budget = crate::limits::Budget::from(crate::limits::Limits::none());
        let (_, recursors_by_family) = cert::scan_recursors_and_accepted(&input.env, &mut budget).unwrap();
        for idx in 0..input.env.name_keys().len() {
            let n = idx as crate::term::Name;
            if let Some(orig) = input.original_copy_name(n) {
                original_names.insert(n, orig);
            }
            let Some(decl) = input.env.decls().get(&n) else {
                continue;
            };
            allowed_decls.insert(n);
            if let crate::env::Kind::Inductive { all, nested, .. } = &decl.kind
                && all.first() == Some(&n)
            {
                let mut recs = Vec::with_capacity(all.len() + *nested);
                let mut ok = true;
                for &m in all {
                    if let Some(&r) = recursors_by_family.get(&(m, 0)) {
                        recs.push(r);
                    } else {
                        ok = false;
                    }
                }
                for k in 1..=*nested {
                    if let Some(&r) = recursors_by_family.get(&(n, k)) {
                        recs.push(r);
                    } else {
                        ok = false;
                    }
                }
                if ok {
                    block_recursors.insert(n, recs);
                }
            }
        }
        let implicit_pins = hasher::ImplicitPins {
            eq: input.spelling("Eq"),
            quot_mk: input.spelling("Quot.mk"),
            nat: input.spelling("Nat"),
            string: input.spelling("String"),
            string_of_list: input.spelling("String.ofList"),
            list_nil: input.spelling("List.nil"),
            list_cons: input.spelling("List.cons"),
            char_ty: input.spelling("Char"),
            char_of_nat: input.spelling("Char.ofNat"),
        };
        Self {
            allowed_decls,
            original_names,
            block_recursors,
            implicit_pins,
        }
    }

    fn hasher<'a>(&'a self, input: &'a Input) -> hasher::StatementHasher<'a> {
        hasher::StatementHasher::new(
            &input.env,
            &input.t,
            &self.allowed_decls,
            &self.original_names,
            &self.block_recursors,
            self.implicit_pins.eq,
        )
    }
}

#[test]
fn in_kernel_hasher_simple_and_opaque_mask() {
    let mut input = Input::new_default(NonZeroUsize::MIN);
    let prop = input.node(Node::Sort(0));

    // Module 0: declare axiom P : Prop, unexposed def Q : Prop := P, opaque O : Prop := P.
    let tc = [0u8; 32];
    input.name_native_module(0, "M0").unwrap();
    input.name_native_module(1, "M1").unwrap();
    let m0 = crate::parse::artifact::Module {
        index: 0,
        name: "M0",
        toolchain: tc,
        imports: &[],
        partial_axioms: &[],
        expose_all: false,
        expose_private_of: &[],
    };
    let cp0 = input.begin_module_artifact(&m0).unwrap();
    let n_p = input.str_name(0, "P");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: n_p, params: vec![], ty: prop },
            unsafe_: false,
        })
        .unwrap();
    let e_p = input.node(Node::Const(n_p, universe_args(&[])));

    let n_q = input.str_name(0, "Q");
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_q, params: vec![], ty: prop },
            value: e_p,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();

    let n_o = input.str_name(0, "O");
    input
        .declare(Declaration::Opaque {
            signature: Signature { name: n_o, params: vec![], ty: prop },
            value: e_p,
            unsafe_: false,
        })
        .unwrap();

    let e_q = input.node(Node::Const(n_q, universe_args(&[])));
    let e_o = input.node(Node::Const(n_o, universe_args(&[])));
    let thm_ty = input.node(Node::Pi(e_q, e_o));
    let n_t = input.str_name(0, "T");
    input.flush().unwrap();

    // Compute hash inside module 0.
    let hash_in_m0 = {
        let plan = TestPlan::from_input(&input);
        let mut h = plan.hasher(&input);
        h.theorem(n_t, &[], thm_ty).unwrap()
    };
    let sec0 = input
        .commit_module_artifact(cp0, &m0, crate::parse::artifact::Provenance::Source)
        .unwrap();
    input.register_unexposed_defs(0, &[n_q]).unwrap();

    // Enter module 1 importing module 0 with expose_all = false (so Q is masked by OpaqueMask!).
    let imp0 = crate::parse::artifact::Import {
        module: 0,
        hash: sec0.hash,
    };
    let m1 = crate::parse::artifact::Module {
        index: 1,
        name: "M1",
        toolchain: tc,
        imports: &[imp0],
        partial_axioms: &[],
        expose_all: false,
        expose_private_of: &[],
    };
    let cp1 = input.begin_module_artifact(&m1).unwrap();
    let hash_in_m1 = {
        let plan = TestPlan::from_input(&input);
        let mut h = plan.hasher(&input);
        h.theorem(n_t, &[], thm_ty).unwrap()
    };
    let _sec1 = input
        .commit_module_artifact(cp1, &m1, crate::parse::artifact::Provenance::Source)
        .unwrap();

    // Unexposed definition Q MUST hash identically as ADDR_DEF in module 1 despite OpaqueMask!
    assert_eq!(hash_in_m0, hash_in_m1);

    // Cross-check directly against encoding functions.
    let d_prop = encoding::expr_sort(&encoding::level_zero());
    let d_empty_ls = encoding::level_list(&[]).unwrap();
    let d_p_addr = encoding::axiom(0, &encoding::name_str(&encoding::name_anon(), "P").unwrap(), &d_prop)
        .unwrap()
        .address;
    let d_e_p = encoding::expr_const(&d_p_addr, &d_empty_ls);
    let d_q_addr = encoding::definition(0, &encoding::name_str(&encoding::name_anon(), "Q").unwrap(), &d_prop, &d_e_p)
        .unwrap()
        .address;
    let d_o_addr = encoding::opaque(0, &encoding::name_str(&encoding::name_anon(), "O").unwrap(), &d_prop, &d_e_p)
        .unwrap()
        .address;
    let d_thm_ty = encoding::expr_pi(
        &encoding::expr_const(&d_q_addr, &d_empty_ls),
        &encoding::expr_const(&d_o_addr, &d_empty_ls),
    );
    let expected = encoding::theorem(0, &encoding::name_str(&encoding::name_anon(), "T").unwrap(), &d_thm_ty).unwrap();
    assert_eq!(hash_in_m0.address, expected.address);
    assert_eq!(hash_in_m0.info, expected.info);
}

#[test]
fn in_kernel_hasher_rejects_unsafe() {
    let mut input = Input::new_default(NonZeroUsize::MIN);
    let prop = input.node(Node::Sort(0));
    let n_bad = input.str_name(0, "Bad");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: n_bad, params: vec![], ty: prop },
            unsafe_: true,
        })
        .unwrap();
    let e_bad = input.node(Node::Const(n_bad, universe_args(&[])));
    let n_t = input.str_name(0, "UseBad");
    let plan = TestPlan::from_input(&input);
    let mut h = plan.hasher(&input);
    assert_eq!(h.theorem(n_t, &[], e_bad), Err(HashError::UnsafeDeclaration(n_bad)));
}

#[test]
fn in_kernel_hasher_relocated_copy_hashes_original_name() {
    let mut input = Input::new_default(NonZeroUsize::MIN);
    let prop = input.node(Node::Sort(0));

    // Module 0 declares `Foo : Prop`.
    let cp0 = input.checkpoint().unwrap();
    input.enter_module(0, "M0", &[]).unwrap();
    let orig_foo = input.str_name(0, "Foo");
    let m0_foo = input.declaration_name(orig_foo);
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: m0_foo, params: vec![], ty: prop },
            unsafe_: false,
        })
        .unwrap();
    input.flush().unwrap();
    input.commit_checkpoint(&cp0).unwrap();

    // Module 1 (disjoint from module 0) also declares `Foo : Prop` -> relocated to `Foo._leap_copy.0`.
    let cp1 = input.checkpoint().unwrap();
    input.enter_module(1, "M1", &[]).unwrap();
    let m1_foo = input.declaration_name(orig_foo);
    assert_ne!(m1_foo, orig_foo);
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: m1_foo, params: vec![], ty: prop },
            unsafe_: false,
        })
        .unwrap();
    input.flush().unwrap();
    input.commit_checkpoint(&cp1).unwrap();

    // Both module 0's `Foo` and module 1's relocated `Foo` hash to the exact same vlean address!
    let plan = TestPlan::from_input(&input);
    let mut h0 = plan.hasher(&input);
    let addr0 = h0.address(m0_foo).unwrap();
    let mut h1 = plan.hasher(&input);
    let addr1 = h1.address(m1_foo).unwrap();
    assert_eq!(addr0, addr1);

    // A statement mentioning BOTH handles in one cone is refused as ambiguous!
    let e0 = input.node(Node::Const(m0_foo, universe_args(&[])));
    let e1 = input.node(Node::Const(m1_foo, universe_args(&[])));
    let both = input.node(Node::Pi(e0, e1));
    let n_amb = input.str_name(0, "Amb");
    let plan_amb = TestPlan::from_input(&input);
    let mut h_amb = plan_amb.hasher(&input);
    assert!(matches!(h_amb.theorem(n_amb, &[], both), Err(HashError::AmbiguousDisplayName(_))));
}

/// Checked-in Lean 4.36 export fixture (`vleanSample` + `Nat.add` + `List`, 52 declarations).
/// Produced with `elan run leanprover/lean4:v4.36.0 leanexport VLeanSample -- vleanSample Nat.add List`
/// from:
/// ```lean
/// theorem vleanSample :
///     (@propext True True (Iff.intro (fun h => h) (fun h => h)) = Eq.refl True) ∧
///     (Classical.choice (Nonempty.intro (0 : Nat)) = 0 ∨ True) ∧
///     (@Quot.sound Nat (fun _ _ => True) 0 0 True.intro = Eq.refl (Quot.mk (fun _ _ => True) 0)) →
///     True :=
///   fun _ => True.intro
/// ```
fn vlean_sample_export_path() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/vlean-sample.ndjson")
}

#[test]
fn in_kernel_hasher_sample_export() {
    let path = vlean_sample_export_path();
    let file = std::fs::File::open(&path)
        .unwrap_or_else(|e| panic!("missing vlean sample fixture {}: {e}", path.display()));
    let len = file.metadata().unwrap().len();
    let mut input = Input::new_default(NonZeroUsize::new(4).unwrap());
    input.read(std::io::BufReader::new(file), Some(len)).unwrap();
    input.flush().unwrap();

    let sample_name = input.env.name("vleanSample");
    let sample_decl = input.env.get(sample_name).unwrap().clone();
    let plan = TestPlan::from_input(&input);
    let allowed_axioms = [
        input.spelling("propext"),
        input.spelling("Classical.choice"),
        input.spelling("Quot.sound"),
    ];
    let mut hasher = plan.hasher(&input);
    let mut budget = crate::limits::Budget::from(crate::limits::Limits::none());
    let sample_claim_name = [hasher::NamePart::Str("vleanSample".to_owned())];
    let sh = hasher
        .certify_theorem(
            &sample_claim_name,
            &sample_decl.params,
            sample_decl.ty,
            pins::AXIOM_PROPEXT | pins::AXIOM_CLASSICAL_CHOICE | pins::AXIOM_QUOT_SOUND,
            allowed_axioms,
            plan.implicit_pins,
            &mut budget,
        )
        .unwrap();
    assert_eq!(
        to_hex(&sh.address),
        "0d5241c3403639be561cb64132de0b456a9a14af640c04fa3c159ee628c18f4d",
        "vleanSample address mismatch against vlean-import"
    );
    assert_eq!(
        to_hex(&sh.info),
        "46780e1e241e0e464eec3c8c767b9b40006f165367cc4a6877df3c3a68f0df2e",
        "vleanSample info mismatch against vlean-import"
    );
    let ai = hasher.decl_addr_info(sample_name).unwrap();
    assert_eq!(sh.address, ai.address);
    assert_eq!(sh.info, ai.info);

    // Verify every Lean 4.36 pinned address (and Quot info) present in the sample export.
    let mut pins_checked = 0usize;
    for i in 0..pins::PIN_COUNT {
        let pin = pins::PinId::from_index(i).unwrap();
        let spelling = pin.spelling();
        let expected = pin.address();
        assert_eq!(expected, pins::PINNED_DIGESTS[i]);
        if let Some(n) = input.spelling(spelling) {
            let actual = hasher.address(n).unwrap();
            assert_eq!(actual, expected, "pin mismatch for {spelling}");
            if let Some(exp_info) = pin.quot_info() {
                let qai = hasher.decl_addr_info(n).unwrap();
                assert_eq!(qai.info, exp_info, "Quot info pin mismatch for {spelling}");
            }
            pins_checked += 1;
        }
    }
    assert!(pins_checked >= 15, "expected at least 15 Lean 4.36 pins in sample export, got {pins_checked}");
}

/// Full Riemann hypothesis comparison against an explicit Lean 4.36 export file.
///
/// Invoke via `kernel/tests/vlean_rh_check.py /path/to/challenge.ndjson` (sets `VLEAN_RH_NDJSON`).
/// Fails if the variable is unset or the file does not exist.
#[test]
#[ignore]
fn rh_challenge_export_from_env() {
    let path = std::env::var("VLEAN_RH_NDJSON")
        .expect("set VLEAN_RH_NDJSON to a Lean 4.36 RH challenge NDJSON export file");
    let file = std::fs::File::open(&path)
        .unwrap_or_else(|e| panic!("failed to open VLEAN_RH_NDJSON={path}: {e}"));
    let len = file.metadata().unwrap().len();
    let mut input = Input::new_default(NonZeroUsize::new(4).unwrap());
    input.read(std::io::BufReader::new(file), Some(len)).unwrap();
    input.flush().unwrap();

    let rh_name = input.env.name("riemannHypothesis");
    let rh_decl = input.env.get(rh_name).unwrap().clone();
    let plan = TestPlan::from_input(&input);
    let allowed_axioms = [
        input.spelling("propext"),
        input.spelling("Classical.choice"),
        input.spelling("Quot.sound"),
    ];
    let t0 = std::time::Instant::now();
    let mut hasher = plan.hasher(&input);
    let mut budget = crate::limits::Budget::from(crate::limits::Limits::none());
    let rh_claim_name = [hasher::NamePart::Str("riemannHypothesis".to_owned())];
    let sh = hasher
        .certify_theorem(
            &rh_claim_name,
            &rh_decl.params,
            rh_decl.ty,
            pins::AXIOM_PROPEXT | pins::AXIOM_CLASSICAL_CHOICE | pins::AXIOM_QUOT_SOUND,
            allowed_axioms,
            plan.implicit_pins,
            &mut budget,
        )
        .unwrap();
    let elapsed = t0.elapsed();
    let addr_hex = to_hex(&sh.address);
    assert_eq!(
        addr_hex,
        "3ce705e034b7e6c30f5148f80d350c7f2eecde4e1f9bc0570b772d183fb3891d",
        "riemannHypothesis address mismatch (took {elapsed:?})"
    );
    let ai = hasher.decl_addr_info(rh_name).unwrap();
    assert_eq!(sh.address, ai.address);
    assert_eq!(sh.info, ai.info);
    for i in 0..pins::PIN_COUNT {
        let pin = pins::PinId::from_index(i).unwrap();
        let spelling = pin.spelling();
        let expected = pin.address();
        assert_eq!(expected, pins::PINNED_DIGESTS[i]);
        if let Some(n) = input.spelling(spelling) {
            let actual = hasher.address(n).unwrap();
            assert_eq!(actual, expected, "pin mismatch for {spelling}");
            if let Some(exp_info) = pin.quot_info() {
                let qai = hasher.decl_addr_info(n).unwrap();
                assert_eq!(qai.info, exp_info, "Quot info pin mismatch for {spelling}");
            }
        }
    }

    // Exercise certified admission and duplicate replay on the full RH statement.
    install_vlean_core(&mut input).unwrap();
    let (ty_propext, val_propext, ty_choice, val_choice, ty_qsound, val_qsound) =
        build_classical_axiom_lets(&mut input);
    let spine = build_cert_spine(&mut input, "riemannHypothesis", "rh-claim-bytes", rh_decl.ty);
    let let_q = input.node(Node::Let(ty_qsound, val_qsound, spine));
    let let_c = input.node(Node::Let(ty_choice, val_choice, let_q));
    let let_p = input.node(Node::Let(ty_propext, val_propext, let_c));
    let expected_mask =
        pins::AXIOM_PROPEXT | pins::AXIOM_CLASSICAL_CHOICE | pins::AXIOM_QUOT_SOUND;
    let _guard = verifier::test_hook::install(move |addr, _info, mask, claim| {
        if to_hex(&addr) == "3ce705e034b7e6c30f5148f80d350c7f2eecde4e1f9bc0570b772d183fb3891d"
            && mask == expected_mask
            && claim == b"rh-claim-bytes"
        {
            VerifyVerdict::Accepted
        } else {
            VerifyVerdict::Refused(RefusalReason::OpeningMismatch, "mismatch".into())
        }
    });
    let cp = input.checkpoint().unwrap();
    let dup_ok = input.str_name(0, "_leanchecker_dup_0");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: dup_ok, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: let_p,
        })
        .unwrap();
    input.flush().unwrap();
    input.rollback(cp).unwrap();
    eprintln!("riemannHypothesis certified-hashed and admitted in {elapsed:?}: {addr_hex}");
}

/// Compare every declaration's `(address, info)` in an NDJSON export against a `dump_addresses` TSV.
///
/// Invoke with `VLEAN_PARITY_NDJSON=/path/or/- VLEAN_PARITY_TSV=/path/to/ref.tsv` (plain TSV, e.g. from `zstdcat`).
#[test]
#[ignore]
fn vlean_parity_against_tsv() {
    use std::io::BufRead;

    let ndjson_path = std::env::var("VLEAN_PARITY_NDJSON")
        .expect("set VLEAN_PARITY_NDJSON to an NDJSON file path or '-' for stdin");
    let tsv_path = std::env::var("VLEAN_PARITY_TSV")
        .expect("set VLEAN_PARITY_TSV to a plain reference TSV path");
    let threads = std::env::var("VLEAN_PARITY_THREADS")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .and_then(NonZeroUsize::new)
        .unwrap_or_else(|| NonZeroUsize::new(8).unwrap());

    let t_read = std::time::Instant::now();
    let mut input = Input::new_default(threads);
    if ndjson_path == "-" {
        let stdin = std::io::stdin();
        input.read(std::io::BufReader::new(stdin), None).unwrap();
    } else {
        let file = std::fs::File::open(&ndjson_path).unwrap();
        let len = file.metadata().unwrap().len();
        input
            .read(std::io::BufReader::new(file), Some(len))
            .unwrap();
    }
    input.flush().unwrap();
    eprintln!("loaded & checked export in {:?}", t_read.elapsed());

    let t_hash = std::time::Instant::now();
    let plan = TestPlan::from_input(&input);
    let mut hasher = plan.hasher(&input);
    let mut str_name_index: rustc_hash::FxHashMap<(crate::term::Name, String), crate::term::Name> =
        rustc_hash::FxHashMap::default();
    let mut num_name_index: rustc_hash::FxHashMap<(crate::term::Name, BigUint), crate::term::Name> =
        rustc_hash::FxHashMap::default();
    for idx in 0..input.env.name_keys().len() {
        let n = idx as crate::term::Name;
        match input.env.name_key(n) {
            crate::env::NameKey::Str(pre, s) => {
                str_name_index.insert((*pre, s.to_string()), n);
            }
            crate::env::NameKey::Num(pre, num) => {
                num_name_index.insert((*pre, num.clone()), n);
            }
            crate::env::NameKey::Root => {}
        }
    }
    let tsv_file = std::fs::File::open(&tsv_path).unwrap();
    let mut doc = crate::json::Document::default();
    let mut checked = 0usize;
    let mut mismatches = 0usize;
    let mut missing = 0usize;
    let mut errors = 0usize;

    for line_res in std::io::BufReader::new(tsv_file).lines() {
        let line = line_res.unwrap();
        if line.is_empty() {
            continue;
        }
        let mut cols = line.split('\t');
        let name_json = cols.next().unwrap();
        let kind = cols.next().unwrap();
        let exp_addr = cols.next().unwrap();
        let exp_info = cols.next().unwrap();

        // Parse JSON name array `["Nat","add"]` or `["foo",{"num":0}]` into structural `Name` lookup.
        let arr = doc.parse(name_json).unwrap();
        let mut cur: crate::term::Name = 0;
        let mut found = true;
        for part in arr.elements().unwrap() {
            if let Ok(s) = part.as_str() {
                if let Some(&next) = str_name_index.get(&(cur, s.into_owned())) {
                    cur = next;
                } else {
                    found = false;
                    break;
                }
            } else {
                let big: BigUint = match part.as_natural().unwrap() {
                    Ok(u) => BigUint::from(u),
                    Err(b) => b,
                };
                if let Some(&next) = num_name_index.get(&(cur, big)) {
                    cur = next;
                } else {
                    found = false;
                    break;
                }
            }
        }
        if !found || !input.env.decls().contains_key(&cur) {
            if missing < 20 {
                eprintln!("MISSING in kernel env: {name_json} ({kind})");
            }
            missing += 1;
            continue;
        }
        match hasher.decl_addr_info(cur) {
            Ok(ai) => {
                let got_addr = to_hex(&ai.address);
                let got_info = to_hex(&ai.info);
                if got_addr != exp_addr || got_info != exp_info {
                    if mismatches < 20 {
                        eprintln!(
                            "MISMATCH {name_json} ({kind}):\n  addr got={got_addr} exp={exp_addr}\n  info got={got_info} exp={exp_info}"
                        );
                    }
                    mismatches += 1;
                }
                checked += 1;
            }
            Err(e) => {
                if errors < 20 {
                    eprintln!("ERROR {name_json} ({kind}): {e:?}");
                }
                errors += 1;
            }
        }
    }
    eprintln!(
        "parity complete in {:?}: checked={checked}, mismatches={mismatches}, errors={errors}, missing={missing}",
        t_hash.elapsed()
    );
    assert_eq!(mismatches, 0, "{mismatches} address/info mismatches");
    assert_eq!(errors, 0, "{errors} hashing errors");
    assert_eq!(missing, 0, "{missing} missing declarations");
}

/// Build a minimal valid Lean environment containing canonical `String` literal support
/// (`Nat`, `List`, `Char`, `String`, `String.ofList`) and `True`/`True.intro` for testing
/// certificate admission end to end.
fn setup_vlean_env(vlean_enabled: bool) -> Input {
    use crate::declaration::{Constructor, Inductive, InductiveBlock};
    let mut input = Input::new(NonZeroUsize::MIN, vlean_enabled);
    input
        .read(
            crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
            None,
        )
        .unwrap();
    input.flush().unwrap();

    if input.spelling("True").is_none() {
        let prop = input.node(Node::Sort(0));
        let n_true = input.str_name(0, "True");
        let n_true_intro = input.str_name(n_true, "intro");
        let e_true = input.node(Node::Const(n_true, universe_args(&[])));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: n_true, params: vec![], ty: prop },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: n_true_intro, params: vec![], ty: e_true },
                        fields: 0,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
    }
    input
}

fn install_vlean_core(input: &mut Input) -> crate::check::Result<()> {
    let prop = input.node(Node::Sort(0));
    let n_string = input.str_name(0, "String");
    let e_string = input.node(Node::Const(n_string, universe_args(&[])));
    let n_vlean = input.str_name(0, "VLean");
    let n_acc = input.str_name(n_vlean, "Accepted");
    let n_sound = input.str_name(n_vlean, "sound");

    // opaque VLean.Accepted : String → String → Prop → Prop := fun _ _ p => p
    let acc_ty_2 = input.node(Node::Pi(prop, prop));
    let acc_ty_1 = input.node(Node::Pi(e_string, acc_ty_2));
    let acc_ty = input.node(Node::Pi(e_string, acc_ty_1));
    let b0 = input.node(Node::Bound(0));
    let acc_val_2 = input.node(Node::Lam(prop, b0));
    let acc_val_1 = input.node(Node::Lam(e_string, acc_val_2));
    let acc_val = input.node(Node::Lam(e_string, acc_val_1));
    input.declare(Declaration::Opaque {
        signature: Signature { name: n_acc, params: vec![], ty: acc_ty },
        value: acc_val,
        unsafe_: false,
    })?;

    // axiom VLean.sound : ∀ (name claim : String) (p : Prop), VLean.Accepted name claim p → p
    let e_acc = input.node(Node::Const(n_acc, universe_args(&[])));
    let b1 = input.node(Node::Bound(1));
    let b2 = input.node(Node::Bound(2));
    let a1 = input.node(Node::App(e_acc, b2));
    let a2 = input.node(Node::App(a1, b1));
    let a3 = input.node(Node::App(a2, b0));
    let s4 = input.node(Node::Pi(a3, b1));
    let s3 = input.node(Node::Pi(prop, s4));
    let s2 = input.node(Node::Pi(e_string, s3));
    let sound_ty = input.node(Node::Pi(e_string, s2));
    input.declare(Declaration::Axiom {
        signature: Signature { name: n_sound, params: vec![], ty: sound_ty },
        unsafe_: false,
    })?;
    input.flush()
}

fn build_cert_spine(
    input: &mut Input,
    name_str: &str,
    claim_str: &str,
    p_expr: crate::term::Expr,
) -> crate::term::Expr {
    let n_vlean = input.str_name(0, "VLean");
    let n_sound = input.str_name(n_vlean, "sound");
    let n_true = input.str_name(0, "True");
    let n_ti = input.str_name(n_true, "intro");
    let e_sound = input.node(Node::Const(n_sound, universe_args(&[])));
    let e_ti = input.node(Node::Const(n_ti, universe_args(&[])));
    let e_name = input.node(Node::Str(std::sync::Arc::new(name_str.to_owned())));
    let e_claim = input.node(Node::Str(std::sync::Arc::new(claim_str.to_owned())));
    let a1 = input.node(Node::App(e_sound, e_name));
    let a2 = input.node(Node::App(a1, e_claim));
    let a3 = input.node(Node::App(a2, p_expr));
    input.node(Node::App(a3, e_ti))
}

#[test]
fn verifier_wire_codec_roundtrip_and_errors() {
    let addr: Digest = [1, 2, 3, 4, 5, 6, 7, 8];
    let info: Digest = [9, 10, 11, 12, 13, 14, 15, 16];
    let req = verifier::encode_request(42, PINNED_VK_VERSION, 0b101, &addr, &info, b"claim").unwrap();
    assert_eq!(&req[..4], b"VLV1");
    assert_eq!(u64::from_le_bytes(req[4..12].try_into().unwrap()), 42);
    assert_eq!(u32::from_le_bytes(req[12..16].try_into().unwrap()), PINNED_VK_VERSION);
    assert_eq!(req[16], 0b101);
    assert_eq!(&req[req.len() - 5..], b"claim");

    // Invalid mask > 0b111 rejected.
    assert!(verifier::encode_request(42, PINNED_VK_VERSION, 0b1000, &addr, &info, b"").is_none());

    // Valid response header decode + request-ID check.
    let mut hdr = [0u8; verifier::RESPONSE_HEADER_LEN];
    hdr[..4].copy_from_slice(b"VLR1");
    hdr[4..12].copy_from_slice(&42u64.to_le_bytes());
    hdr[12] = 0; // accept
    hdr[13] = 0;
    hdr[14..18].copy_from_slice(&0u32.to_le_bytes());
    let (id, status, code, len) = verifier::decode_response_header(&hdr).unwrap();
    assert_eq!((id, status, code, len), (42, 0, 0, 0));
    assert_eq!(verifier::check_response(42, id, status, code, String::new()), VerifyVerdict::Accepted);
    assert!(matches!(
        verifier::check_response(43, id, status, code, String::new()),
        VerifyVerdict::TransportError(_)
    ));

    // Strict reply status/reason/detail rules:
    // - status 0 requires reason 0 AND empty detail
    assert!(matches!(
        verifier::check_response(42, 42, 0, 1, String::new()),
        VerifyVerdict::TransportError(_)
    ));
    assert!(matches!(
        verifier::check_response(42, 42, 0, 0, "extra".into()),
        VerifyVerdict::TransportError(_)
    ));
    // - status 1 accepts ONLY defined wire codes 1..=7
    for code in 1u8..=7u8 {
        assert!(matches!(
            verifier::check_response(42, 42, 1, code, "why".into()),
            VerifyVerdict::Refused(_, _)
        ));
    }
    assert!(matches!(
        verifier::check_response(42, 42, 1, 0, "bad".into()),
        VerifyVerdict::TransportError(_)
    ));
    assert!(matches!(
        verifier::check_response(42, 42, 1, 8, "bad".into()),
        VerifyVerdict::TransportError(_)
    ));
    assert!(matches!(
        verifier::check_response(42, 42, 2, 0, String::new()),
        VerifyVerdict::TransportError(_)
    ));

    // Cold boxed refusal payload does not grow `Presentation` (base `3571101b6f` is 32 bytes).
    assert_eq!(std::mem::size_of::<crate::error::Presentation>(), 32);
}

#[test]
fn transport_req_id_exhaustion_preserves_state() {
    use std::io::{Read, Write};
    use std::os::unix::net::UnixStream;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;
    use std::time::Duration;

    fn read_req_id(stream: &mut UnixStream) -> std::io::Result<u64> {
        let mut head = [0u8; 85];
        stream.read_exact(&mut head)?;
        assert_eq!(&head[0..4], b"VLV1");
        let req_id = u64::from_le_bytes(head[4..12].try_into().unwrap());
        let claim_len = u32::from_le_bytes(head[81..85].try_into().unwrap()) as usize;
        let mut claim = vec![0u8; claim_len];
        stream.read_exact(&mut claim)?;
        Ok(req_id)
    }

    fn write_accept(stream: &mut UnixStream, req_id: u64) -> std::io::Result<()> {
        let mut hdr = [0u8; 18];
        hdr[0..4].copy_from_slice(b"VLR1");
        hdr[4..12].copy_from_slice(&req_id.to_le_bytes());
        stream.write_all(&hdr)
    }

    struct RestoreReqId(u64);
    impl Drop for RestoreReqId {
        fn drop(&mut self) {
            verifier::transport::test_transport::set_next_req_id(self.0);
        }
    }

    let spawns = Arc::new(AtomicUsize::new(0));
    let spawns_c = Arc::clone(&spawns);
    let handles: Arc<std::sync::Mutex<Vec<std::thread::JoinHandle<()>>>> =
        Arc::new(std::sync::Mutex::new(Vec::new()));
    let handles_c = Arc::clone(&handles);

    let _guard = verifier::transport::test_transport::install(
        Some(Duration::from_secs(5)),
        move || {
            let n = spawns_c.fetch_add(1, Ordering::SeqCst) + 1;
            assert_eq!(n, 1, "healthy idle connection must be preserved across exhaustion");
            let (parent, mut server) = UnixStream::pair().map_err(|e| e.to_string())?;
            let h = std::thread::spawn(move || {
                // First request arrives with u64::MAX; second arrives after restoring counter.
                let id1 = read_req_id(&mut server).unwrap();
                assert_eq!(id1, u64::MAX);
                write_accept(&mut server, id1).unwrap();
                let id2 = read_req_id(&mut server).unwrap();
                assert!(id2 > 0 && id2 < u64::MAX);
                write_accept(&mut server, id2).unwrap();
            });
            handles_c.lock().unwrap().push(h);
            Ok(verifier::transport::HelperConn {
                pid: std::process::id(),
                child: None,
                stream: parent,
            })
        },
    );

    let prev = verifier::transport::test_transport::set_next_req_id(u64::MAX - 1);
    let restore = RestoreReqId(prev);

    // First call allocates u64::MAX and leaves a healthy idle connection in HELPER.
    let v1 = verifier::verify_claim([1; 8], [2; 8], 0, b"ok");
    assert_eq!(v1, VerifyVerdict::Accepted);
    assert_eq!(
        verifier::transport::test_transport::state_snapshot(),
        (false, true, u64::MAX)
    );

    // Repeated exhaustion fails closed without setting `busy` or touching/closing `conn`.
    for _ in 0..3 {
        let v = verifier::verify_claim([1; 8], [2; 8], 0, b"ok");
        assert!(
            matches!(v, VerifyVerdict::TransportError(ref m) if m.contains("exhausted")),
            "expected exhaustion error, got {v:?}"
        );
        assert_eq!(
            verifier::transport::test_transport::state_snapshot(),
            (false, true, u64::MAX)
        );
    }

    // Restoring the counter immediately reuses the untouched idle connection (no second spawn).
    drop(restore);
    let v2 = verifier::verify_claim([1; 8], [2; 8], 0, b"ok");
    assert_eq!(v2, VerifyVerdict::Accepted);
    assert_eq!(spawns.load(Ordering::SeqCst), 1);

    drop(_guard);
    for h in handles.lock().unwrap().drain(..) {
        h.join().unwrap();
    }
}

#[test]
fn transport_concurrent_malformed_retire_recovery_and_queued_timeout() {
    use std::io::{Read, Write};
    use std::os::unix::net::UnixStream;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{mpsc, Arc, Mutex};
    use std::time::Duration;

    fn read_req_id(stream: &mut UnixStream) -> std::io::Result<u64> {
        let mut head = [0u8; 85];
        stream.read_exact(&mut head)?;
        assert_eq!(&head[..4], b"VLV1");
        let req_id = u64::from_le_bytes(head[4..12].try_into().unwrap());
        let claim_len = u32::from_le_bytes(head[81..85].try_into().unwrap()) as usize;
        let mut claim = vec![0u8; claim_len];
        if claim_len > 0 {
            stream.read_exact(&mut claim)?;
        }
        Ok(req_id)
    }

    fn write_reply(stream: &mut UnixStream, req_id: u64, status: u8, reason: u8, detail: &[u8]) {
        let mut hdr = [0u8; verifier::RESPONSE_HEADER_LEN];
        hdr[..4].copy_from_slice(b"VLR1");
        hdr[4..12].copy_from_slice(&req_id.to_le_bytes());
        hdr[12] = status;
        hdr[13] = reason;
        hdr[14..18].copy_from_slice(&(detail.len() as u32).to_le_bytes());
        let _ = stream.write_all(&hdr);
        if !detail.is_empty() {
            let _ = stream.write_all(detail);
        }
    }

    // 1. Concurrent callers + malformed reply on conn 1 -> exact conn 1 retired -> conn 2 spawned and succeeds.
    //    Synchronized purely with channels and waiter-count observation (no sleeps).
    let spawn_count = Arc::new(AtomicUsize::new(0));
    let wire_ids = Arc::new(Mutex::new(Vec::<u64>::new()));
    let (conn1_entered_tx, conn1_entered_rx) = mpsc::channel::<()>();
    let (conn1_release_tx, conn1_release_rx) = mpsc::channel::<()>();
    let (conn1_eof_tx, conn1_eof_rx) = mpsc::channel::<bool>();
    let conn1_entered_tx = Arc::new(Mutex::new(Some(conn1_entered_tx)));
    let conn1_release_rx = Arc::new(Mutex::new(Some(conn1_release_rx)));
    let conn1_eof_tx = Arc::new(Mutex::new(Some(conn1_eof_tx)));

    let sc = spawn_count.clone();
    let wids = wire_ids.clone();
    let c1_ent = conn1_entered_tx.clone();
    let c1_rel = conn1_release_rx.clone();
    let c1_eof = conn1_eof_tx.clone();
    let _tguard = verifier::transport::test_transport::install(Some(Duration::from_secs(5)), move || {
        let n = sc.fetch_add(1, Ordering::SeqCst);
        let (client, mut server) = UnixStream::pair().map_err(|e| e.to_string())?;
        let wids_inner = wids.clone();
        let c1_ent_inner = c1_ent.clone();
        let c1_rel_inner = c1_rel.clone();
        let c1_eof_inner = c1_eof.clone();
        std::thread::spawn(move || {
            if n == 0 {
                if let Ok(req_id) = read_req_id(&mut server) {
                    wids_inner.lock().unwrap().push(req_id);
                    if let Some(tx) = c1_ent_inner.lock().unwrap().take() {
                        let _ = tx.send(());
                    }
                    if let Some(rx) = c1_rel_inner.lock().unwrap().take() {
                        let _ = rx.recv();
                    }
                    write_reply(&mut server, req_id, 0, 0, b"unexpected-detail");
                }
                let mut byte = [0u8; 1];
                let eof = server.read(&mut byte).unwrap_or(0) == 0;
                if let Some(tx) = c1_eof_inner.lock().unwrap().take() {
                    let _ = tx.send(eof);
                }
            } else {
                while let Ok(req_id) = read_req_id(&mut server) {
                    wids_inner.lock().unwrap().push(req_id);
                    write_reply(&mut server, req_id, 0, 0, b"");
                }
            }
        });
        Ok(verifier::transport::HelperConn {
            pid: std::process::id(),
            child: None,
            stream: client,
        })
    });

    let addr: Digest = [1; 8];
    let info: Digest = [2; 8];
    let t1 = std::thread::spawn(move || verifier::verify_claim(addr, info, 0, b"a"));
    conn1_entered_rx.recv().unwrap();
    let t2 = std::thread::spawn(move || verifier::verify_claim(addr, info, 0, b"b"));
    while verifier::transport::test_transport::waiter_count() == 0 {
        std::thread::yield_now();
    }
    conn1_release_tx.send(()).unwrap();
    let r1 = t1.join().unwrap();
    let r2 = t2.join().unwrap();
    assert!(matches!(r1, VerifyVerdict::TransportError(_)), "caller 1 must fail on malformed accept: {r1:?}");
    assert_eq!(r2, VerifyVerdict::Accepted, "caller 2 must succeed on fresh conn 2");
    assert_eq!(spawn_count.load(Ordering::SeqCst), 2, "must spawn fresh conn after retiring conn 1");
    assert!(conn1_eof_rx.recv().unwrap(), "conn 1 must be closed on protocol error");
    assert_eq!(verifier::verify_claim(addr, info, 0, b"c"), VerifyVerdict::Accepted);
    assert_eq!(spawn_count.load(Ordering::SeqCst), 2, "healthy conn 2 should be reused");
    let ids = wire_ids.lock().unwrap().clone();
    assert_eq!(ids.len(), 3);
    assert!(ids[0] < ids[1] && ids[1] < ids[2], "wire req_ids not strictly monotone: {ids:?}");
    drop(_tguard);

    // 2. Queued waiter timeout: caller 2 expires while caller 1 holds conn 1, removes its own waiter
    //    registration without touching conn 1, then caller 1 finishes and caller 3 reuses healthy conn 1.
    let qt_spawns = Arc::new(AtomicUsize::new(0));
    let (qt_entered_tx, qt_entered_rx) = mpsc::channel::<()>();
    let (qt_release_tx, qt_release_rx) = mpsc::channel::<()>();
    let qt_entered_tx = Arc::new(Mutex::new(Some(qt_entered_tx)));
    let qt_release_rx = Arc::new(Mutex::new(Some(qt_release_rx)));
    let qts = qt_spawns.clone();
    let qte = qt_entered_tx.clone();
    let qtr = qt_release_rx.clone();
    let _qguard = verifier::transport::test_transport::install(Some(Duration::from_secs(5)), move || {
        qts.fetch_add(1, Ordering::SeqCst);
        let (client, mut server) = UnixStream::pair().map_err(|e| e.to_string())?;
        let qte_inner = qte.clone();
        let qtr_inner = qtr.clone();
        std::thread::spawn(move || {
            let mut first = true;
            while let Ok(req_id) = read_req_id(&mut server) {
                if first {
                    first = false;
                    if let Some(tx) = qte_inner.lock().unwrap().take() {
                        let _ = tx.send(());
                    }
                    if let Some(rx) = qtr_inner.lock().unwrap().take() {
                        let _ = rx.recv();
                    }
                }
                write_reply(&mut server, req_id, 0, 0, b"");
            }
        });
        Ok(verifier::transport::HelperConn {
            pid: std::process::id(),
            child: None,
            stream: client,
        })
    });

    let holder = std::thread::spawn(move || verifier::verify_claim(addr, info, 0, b"hold"));
    qt_entered_rx.recv().unwrap();
    // Give the queued caller a short deadline so it deterministically times out in `recv_timeout`.
    verifier::transport::test_transport::set_deadline(Some(Duration::from_millis(40)));
    let expired = std::thread::spawn(move || verifier::verify_claim(addr, info, 0, b"waiter"));
    let r_exp = expired.join().unwrap();
    assert!(
        matches!(r_exp, VerifyVerdict::TransportError(ref m) if m.contains("timed out")),
        "queued waiter must time out cleanly: {r_exp:?}"
    );
    assert_eq!(
        verifier::transport::test_transport::waiter_count(),
        0,
        "expired waiter must clean up its waiter registration"
    );
    // Restore normal deadline, let caller 1 finish, then verify caller 3 reuses conn 1 (no respawn!).
    verifier::transport::test_transport::set_deadline(Some(Duration::from_secs(5)));
    qt_release_tx.send(()).unwrap();
    assert_eq!(holder.join().unwrap(), VerifyVerdict::Accepted);
    assert_eq!(verifier::verify_claim(addr, info, 0, b"reuse"), VerifyVerdict::Accepted);
    assert_eq!(
        qt_spawns.load(Ordering::SeqCst),
        1,
        "expired waiter must not retire or disturb healthy conn 1"
    );
    drop(_qguard);

    // 3. Late-completing read exceeding deadline is rejected and retires conn 1; conn 2 recovers.
    let late_spawns = Arc::new(AtomicUsize::new(0));
    let (late_eof_tx, late_eof_rx) = mpsc::channel::<bool>();
    let late_eof_tx = Arc::new(Mutex::new(Some(late_eof_tx)));
    let ls = late_spawns.clone();
    let leof = late_eof_tx.clone();
    let _dguard = verifier::transport::test_transport::install(Some(Duration::from_millis(120)), move || {
        let n = ls.fetch_add(1, Ordering::SeqCst);
        let (client, mut server) = UnixStream::pair().map_err(|e| e.to_string())?;
        let leof_inner = leof.clone();
        std::thread::spawn(move || {
            if n == 0 {
                if let Ok(_req_id) = read_req_id(&mut server) {
                    // Hold socket open without replying until client times out and closes conn 1.
                    let mut byte = [0u8; 1];
                    let eof = server.read(&mut byte).unwrap_or(0) == 0;
                    if let Some(tx) = leof_inner.lock().unwrap().take() {
                        let _ = tx.send(eof);
                    }
                }
            } else {
                while let Ok(req_id) = read_req_id(&mut server) {
                    write_reply(&mut server, req_id, 0, 0, b"");
                }
            }
        });
        Ok(verifier::transport::HelperConn {
            pid: std::process::id(),
            child: None,
            stream: client,
        })
    });
    assert!(matches!(
        verifier::verify_claim(addr, info, 0, b"slow"),
        VerifyVerdict::TransportError(_)
    ));
    assert!(late_eof_rx.recv().unwrap(), "timed-out conn 1 must be closed");
    verifier::transport::test_transport::set_deadline(Some(Duration::from_secs(5)));
    assert_eq!(verifier::verify_claim(addr, info, 0, b"fast"), VerifyVerdict::Accepted);
    assert_eq!(late_spawns.load(Ordering::SeqCst), 2, "timed-out read must retire conn 1");
    drop(_dguard);
}

#[test]
fn builtins_pin_vlean_accepted_and_sound() {
    let mut input = setup_vlean_env(true);
    let prop = input.node(Node::Sort(0));
    let n_string = input.str_name(0, "String");
    let e_string = input.node(Node::Const(n_string, universe_args(&[])));
    let n_vlean = input.str_name(0, "VLean");
    let n_acc = input.str_name(n_vlean, "Accepted");

    // Reject a `theorem` named `VLean.Accepted` (must be a non-theorem opaque).
    let acc_ty_2 = input.node(Node::Pi(prop, prop));
    let acc_ty_1 = input.node(Node::Pi(e_string, acc_ty_2));
    let acc_ty = input.node(Node::Pi(e_string, acc_ty_1));
    let b0 = input.node(Node::Bound(0));
    let acc_val_2 = input.node(Node::Lam(prop, b0));
    let acc_val_1 = input.node(Node::Lam(e_string, acc_val_2));
    let acc_val = input.node(Node::Lam(e_string, acc_val_1));

    let cp = input.checkpoint().unwrap();
    assert!(input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_acc, params: vec![], ty: acc_ty },
            value: acc_val,
        })
        .is_err());
    input.rollback(cp).unwrap();

    // Reject `VLean.Accepted` with wrong body `fun _ _ _ => True`.
    let n_true = input.str_name(0, "True");
    let e_true = input.node(Node::Const(n_true, universe_args(&[])));
    let bad_val_2 = input.node(Node::Lam(prop, e_true));
    let bad_val_1 = input.node(Node::Lam(e_string, bad_val_2));
    let bad_val = input.node(Node::Lam(e_string, bad_val_1));
    let cp = input.checkpoint().unwrap();
    assert!(input
        .declare(Declaration::Opaque {
            signature: Signature { name: n_acc, params: vec![], ty: acc_ty },
            value: bad_val,
            unsafe_: false,
        })
        .is_err());
    input.rollback(cp).unwrap();

    // Valid VLean.Accepted + VLean.sound install cleanly.
    install_vlean_core(&mut input).unwrap();
}

#[test]
fn certificate_admission_and_hand_attacks() {
    let mut input = setup_vlean_env(true);
    install_vlean_core(&mut input).unwrap();
    let n_true = input.str_name(0, "True");
    let e_true = input.node(Node::Const(n_true, universe_args(&[])));
    let n_thm = input.str_name(0, "MyThm");
    let expected = {
        let plan = TestPlan::from_input(&input);
        let mut h = plan.hasher(&input);
        h.theorem(n_thm, &[], e_true).unwrap()
    };

    // 1. Valid constructive certificate accepted; verifier receives exact (addr, info, 0, claim_bytes).
    let calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let calls_c = calls.clone();
    let _guard = verifier::test_hook::install(move |addr, info, mask, claim| {
        calls_c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        if addr == expected.address && info == expected.info && mask == 0 && claim == b"good-claim"
        {
            VerifyVerdict::Accepted
        } else {
            VerifyVerdict::Refused(RefusalReason::Unproven, "bad proof".into())
        }
    });

    let cert_val = build_cert_spine(&mut input, "MyThm", "good-claim", e_true);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_thm, params: vec![], ty: e_true },
            value: cert_val,
        })
        .unwrap();
    input.flush().unwrap();
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), 1);

    // 2. Verifier refusal fails closed and returns computed hashes in RefusalDiagnostic.
    let n_bad = input.str_name(0, "BadThm");
    let bad_val = build_cert_spine(&mut input, "BadThm", "fake-claim", e_true);
    let cp = input.checkpoint().unwrap();
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_bad, params: vec![], ty: e_true },
            value: bad_val,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    let diag = err.vlean_refusal().expect("refusal diagnostic attached");
    assert_eq!(diag.decl_name, n_bad);
    assert_eq!(diag.reason, RefusalReason::Unproven);
    assert!(diag.hashes.is_some());
    input.rollback(cp).unwrap();

    // 3. Reusing a valid claim under a different theorem name (`claim_name != d.name`) is ACCEPTED
    //    when statement, universe order, and reached context match (`kernel.md` 4099e1e2eb).
    let n_renamed = input.str_name(0, "RenamedThm");
    let renamed_val = build_cert_spine(&mut input, "MyThm", "good-claim", e_true);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_renamed, params: vec![], ty: e_true },
            value: renamed_val,
        })
        .unwrap();
    input.flush().unwrap();

    // 3a. Preflight checks run on parsed `claim_name`: malformed, `sorryAx`, reserved, or
    //     context-colliding `claim_name`s are refused before calling the verifier.
    let calls_before = calls.load(std::sync::atomic::Ordering::SeqCst);
    for (thm_name, bad_claim_name, expected_reason) in [
        ("BadClaimEmpty", "", RefusalReason::InvalidCertificate),
        ("BadClaimLeadingZero", "Foo.01", RefusalReason::InvalidCertificate),
        ("BadClaimSuperfluousQuote", "«MyThm»", RefusalReason::InvalidCertificate),
        ("BadClaimSorry", "sorryAx", RefusalReason::HashError),
        ("BadClaimReserved", "Nat.add", RefusalReason::HashError),
        ("BadClaimContextCollide", "True", RefusalReason::HashError),
    ] {
        let n_case = input.str_name(0, thm_name);
        let case_val = build_cert_spine(&mut input, bad_claim_name, "good-claim", e_true);
        let cp = input.checkpoint().unwrap();
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_case, params: vec![], ty: e_true },
                value: case_val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("preflight refusal diagnostic");
        assert_eq!(diag.decl_name, n_case, "case {thm_name}");
        assert_eq!(diag.reason, expected_reason, "case {thm_name}");
        assert!(diag.hashes.is_none(), "case {thm_name}");
        input.rollback(cp).unwrap();
    }
    assert_eq!(calls.load(std::sync::atomic::Ordering::SeqCst), calls_before);

    // 3b. Multiple in-flight certificates across worker threads: refusal is deterministically tied
    //     to the first failing declaration in submission order via `diag.decl_name`.
    drop(_guard);
    let mut mt_input = Input::new(NonZeroUsize::new(4).unwrap(), true);
    mt_input
        .read(
            crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
            None,
        )
        .unwrap();
    mt_input.flush().unwrap();
    {
        use crate::declaration::{Constructor, Inductive, InductiveBlock};
        let prop = mt_input.node(Node::Sort(0));
        let nt = mt_input.str_name(0, "True");
        let nti = mt_input.str_name(nt, "intro");
        let et = mt_input.node(Node::Const(nt, universe_args(&[])));
        mt_input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: nt, params: vec![], ty: prop },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: nti, params: vec![], ty: et },
                        fields: 0,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        mt_input.flush().unwrap();
    }
    install_vlean_core(&mut mt_input).unwrap();
    let mt_true = {
        let nt = mt_input.str_name(0, "True");
        mt_input.node(Node::Const(nt, universe_args(&[])))
    };
    let n_ok1 = mt_input.str_name(0, "BatchOk1");
    let n_fail2 = mt_input.str_name(0, "BatchFail2");
    let n_fail3 = mt_input.str_name(0, "BatchFail3");
    let v_ok1 = build_cert_spine(&mut mt_input, "BatchOk1", "ok-claim", mt_true);
    let v_fail2 = build_cert_spine(&mut mt_input, "BatchFail2", "bad-claim-2", mt_true);
    let v_fail3 = build_cert_spine(&mut mt_input, "BatchFail3", "bad-claim-3", mt_true);
    let _mt_guard = verifier::test_hook::install(move |_addr, _info, _mask, claim| {
        if claim == b"ok-claim" {
            VerifyVerdict::Accepted
        } else if claim == b"bad-claim-2" {
            VerifyVerdict::Refused(RefusalReason::OpeningMismatch, "fail 2".into())
        } else {
            VerifyVerdict::Refused(RefusalReason::Unproven, "fail 3".into())
        }
    });
    mt_input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_ok1, params: vec![], ty: mt_true },
            value: v_ok1,
        })
        .unwrap();
    mt_input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_fail2, params: vec![], ty: mt_true },
            value: v_fail2,
        })
        .unwrap();
    mt_input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_fail3, params: vec![], ty: mt_true },
            value: v_fail3,
        })
        .unwrap();
    let mt_err = mt_input.flush().unwrap_err();
    let mt_diag = mt_err.vlean_refusal().expect("async refusal diagnostic attached");
    assert_eq!(mt_diag.decl_name, n_fail2);
    assert_eq!(mt_diag.reason, RefusalReason::OpeningMismatch);
    assert_eq!(mt_diag.detail, "fail 2");
    assert!(mt_diag.hashes.is_some());
    drop(_mt_guard);

    // Re-install hook for steps 4 & 5 on `input`.
    let _guard = verifier::test_hook::install(move |addr, info, mask, claim| {
        if addr == expected.address && info == expected.info && mask == 0 && claim == b"good-claim"
        {
            VerifyVerdict::Accepted
        } else {
            VerifyVerdict::Refused(RefusalReason::Unproven, "bad proof".into())
        }
    });

    // 4. Using VLean.sound ... True.intro inside a `def` is rejected by ordinary checking.
    let n_def = input.str_name(0, "BadDef");
    let def_val = build_cert_spine(&mut input, "BadDef", "good-claim", e_true);
    let cp = input.checkpoint().unwrap();
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_def, params: vec![], ty: e_true },
            value: def_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    assert!(input.flush().is_err());
    input.rollback(cp).unwrap();

    // 5. Synthetic duplicate replay (`_leanchecker_dup_0`) with checkpoint + rollback works for
    //    both ordinary and certified duplicates (reusing `MyThm`'s claim under a fresh physical
    //    name) and leaves kernel state clean for subsequent ordinary declarations reusing the terms.
    let n_ti = input.str_name(n_true, "intro");
    let e_ti = input.node(Node::Const(n_ti, universe_args(&[])));
    let n_dup = input.str_name(0, "_leanchecker_dup_0");
    let cp = input.checkpoint().unwrap();
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_dup, params: vec![], ty: e_true },
            value: cert_val,
        })
        .unwrap();
    input.flush().unwrap();
    input.rollback(cp).unwrap();

    // Refused synthetic duplicate rolled back leaves Input clean for ordinary reuse of the same terms.
    let cp = input.checkpoint().unwrap();
    let n_dup_bad = input.str_name(0, "_leanchecker_dup_1");
    let dup_bad_val = build_cert_spine(&mut input, "MyThm", "fake-claim", e_true);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_dup_bad, params: vec![], ty: e_true },
            value: dup_bad_val,
        })
        .unwrap();
    assert!(input.flush().is_err());
    input.rollback(cp).unwrap();
    let n_after = input.str_name(0, "AfterRollbackThm");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_after, params: vec![], ty: e_true },
            value: e_ti,
        })
        .unwrap();
    input.flush().unwrap();
}

#[test]
fn off_mode_refuses_vlean_sound_and_preserves_immutability() {
    // 1. Fresh install of VLean.sound refused in OFF mode.
    let mut off = setup_vlean_env(false);
    assert!(!off.vlean_enabled());
    assert!(install_vlean_core(&mut off).is_err());

    // 2. freeze + thaw preserves OFF mode (cannot flip OFF -> ON).
    let off2 = setup_vlean_env(false);
    let frozen = crate::snapshot::freeze(off2).ok().expect("freeze off input");
    let mut thawed = crate::snapshot::thaw(&frozen, NonZeroUsize::MIN);
    assert!(!thawed.vlean_enabled());
    let cp = thawed.checkpoint().unwrap();
    assert!(install_vlean_core(&mut thawed).is_err());
    thawed.rollback(cp).unwrap();

    // 3. Ordinary theorems work cleanly in OFF mode without launching any helper.
    let n_true = thawed.str_name(0, "True");
    let n_ti = thawed.str_name(n_true, "intro");
    let e_true = thawed.node(Node::Const(n_true, universe_args(&[])));
    let e_ti = thawed.node(Node::Const(n_ti, universe_args(&[])));
    let n_t = thawed.str_name(0, "T");
    thawed
        .declare(Declaration::Theorem {
            signature: Signature { name: n_t, params: vec![], ty: e_true },
            value: e_ti,
        })
        .unwrap();
    thawed.flush().unwrap();

    // 4. Bootstrap snapshot built in ON mode WITHOUT VLean.sound loads in OFF mode;
    //    bootstrap snapshot built in ON mode WITH VLean.sound is refused in OFF mode (both normal and root).
    let dir = std::env::temp_dir().join(format!("leap-vlean-off-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let tc = [7u8; 32];

    // 4a. ON-built module without VLean.sound -> loads cleanly in OFF mode.
    let mut on_clean = Input::new_default(NonZeroUsize::MIN);
    on_clean.name_native_module(0, "Clean").unwrap();
    let m0 = crate::parse::artifact::Module {
        index: 0,
        name: "Clean",
        toolchain: tc,
        imports: &[],
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    };
    let cp = on_clean.begin_module_artifact(&m0).unwrap();
    let prop = on_clean.node(Node::Sort(0));
    let n_p = on_clean.str_name(0, "P");
    on_clean
        .declare(Declaration::Axiom {
            signature: Signature { name: n_p, params: vec![], ty: prop },
            unsafe_: false,
        })
        .unwrap();
    on_clean.flush().unwrap();
    let sec0 = on_clean
        .commit_module_artifact(cp, &m0, crate::parse::artifact::Provenance::Source)
        .unwrap();
    let clean_path = dir.join("clean.base");
    crate::snapshot::write_bootstrap(&on_clean, &clean_path, &[(0, sec0.hash)], tc).unwrap();
    let bytes = std::fs::read(&clean_path).unwrap();
    let backing: std::sync::Arc<dyn AsRef<[u8]> + Send + Sync> = std::sync::Arc::new(bytes);
    let loaded_off = crate::snapshot::load_bootstrap_mapped(
        backing,
        &[(0, sec0.hash)],
        tc,
        NonZeroUsize::MIN,
        false,
    )
    .unwrap();
    assert!(!loaded_off.vlean_enabled());

    // 4b. ON-built module WITH VLean.sound -> refused on artifact replay AND on both mapped bootstrap loaders in OFF mode.
    let mut on_vlean = Input::new_default(NonZeroUsize::MIN);
    on_vlean.name_native_module(0, "VCore").unwrap();
    let mv = crate::parse::artifact::Module {
        index: 0,
        name: "VCore",
        toolchain: tc,
        imports: &[],
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    };
    let cp = on_vlean.begin_module_artifact(&mv).unwrap();
    let one = on_vlean.level(crate::term::Univ::Succ(0));
    let type0 = on_vlean.node(Node::Sort(one));
    let n_string = on_vlean.str_name(0, "String");
    on_vlean
        .declare(Declaration::Axiom {
            signature: Signature { name: n_string, params: vec![], ty: type0 },
            unsafe_: false,
        })
        .unwrap();
    install_vlean_core(&mut on_vlean).unwrap();
    let sec_v = on_vlean
        .commit_module_artifact(cp, &mv, crate::parse::artifact::Provenance::Source)
        .unwrap();

    // Artifact replay in OFF mode refuses VLean.sound.
    let mut off_replay = Input::new(NonZeroUsize::MIN, false);
    off_replay.name_native_module(0, "VCore").unwrap();
    assert!(off_replay.import_module_artifact(&mv, &sec_v.bytes, sec_v.hash).is_err());

    // Bootstrap mapped loads (normal and root) refuse VLean.sound in OFF mode, succeed in ON mode.
    let vlean_path = dir.join("vlean.base");
    crate::snapshot::write_bootstrap(&on_vlean, &vlean_path, &[(0, sec_v.hash)], tc).unwrap();
    let vbytes = std::fs::read(&vlean_path).unwrap();
    let vbacking: std::sync::Arc<dyn AsRef<[u8]> + Send + Sync> = std::sync::Arc::new(vbytes);
    assert!(crate::snapshot::load_bootstrap_mapped(
        vbacking.clone(),
        &[(0, sec_v.hash)],
        tc,
        NonZeroUsize::MIN,
        false,
    )
    .is_err());
    assert!(crate::snapshot::load_bootstrap_mapped_root(
        vbacking.clone(),
        &[(0, sec_v.hash)],
        tc,
        NonZeroUsize::MIN,
        false,
    )
    .is_err());
    assert!(crate::snapshot::load_bootstrap_mapped(
        vbacking,
        &[(0, sec_v.hash)],
        tc,
        NonZeroUsize::MIN,
        true,
    )
    .is_ok());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn export_name_lit_grammar_and_escaping() {
    use hasher::NamePart;
    // Shortest canonical ExportName parsing into structural components.
    assert_eq!(
        super::cert::parse_claim_name("Foo.bar").unwrap(),
        vec![NamePart::Str("Foo".into()), NamePart::Str("bar".into())]
    );
    assert_eq!(
        super::cert::parse_claim_name("Foo.0.baz").unwrap(),
        vec![
            NamePart::Str("Foo".into()),
            NamePart::Num(BigUint::from(0u32)),
            NamePart::Str("baz".into()),
        ]
    );
    // `1 != «1»`, `«a.b»` stays one component, and empty quoted string component is preserved.
    assert_eq!(
        super::cert::parse_claim_name("Foo.1").unwrap(),
        vec![NamePart::Str("Foo".into()), NamePart::Num(BigUint::from(1u32))]
    );
    assert_eq!(
        super::cert::parse_claim_name("Foo.«1»").unwrap(),
        vec![NamePart::Str("Foo".into()), NamePart::Str("1".into())]
    );
    assert_eq!(
        super::cert::parse_claim_name("Foo.«a.b»").unwrap(),
        vec![NamePart::Str("Foo".into()), NamePart::Str("a.b".into())]
    );
    assert_eq!(
        super::cert::parse_claim_name("Foo.«»").unwrap(),
        vec![NamePart::Str("Foo".into()), NamePart::Str(String::new())]
    );
    // Arbitrary-precision numeric component (> u64::MAX) is never truncated.
    let huge = "99999999999999999999999999999999999999";
    assert_eq!(
        super::cert::parse_claim_name(&format!("Foo.{huge}")).unwrap(),
        vec![
            NamePart::Str("Foo".into()),
            NamePart::Num(huge.parse::<BigUint>().unwrap()),
        ]
    );
    // Refusals: empty, trailing dot, leading zero, superfluous guillemets, guillemets in component.
    assert!(super::cert::parse_claim_name("").is_err());
    assert!(super::cert::parse_claim_name("Foo.").is_err());
    assert!(super::cert::parse_claim_name("Foo..bar").is_err());
    assert!(super::cert::parse_claim_name("Foo.01").is_err());
    assert!(super::cert::parse_claim_name("«Foo»").is_err());
    assert!(super::cert::parse_claim_name("Foo.«bar").is_err());
    let err = super::cert::parse_claim_name("Foo.a»b").unwrap_err();
    assert!(err.contains("guillemets"), "unexpected error: {err}");
    let err = super::cert::parse_claim_name("Foo.«a«b»").unwrap_err();
    assert!(err.contains("guillemets"), "unexpected error: {err}");
}

fn build_classical_axiom_lets(
    input: &mut Input,
) -> (
    crate::term::Expr,
    crate::term::Expr,
    crate::term::Expr,
    crate::term::Expr,
    crate::term::Expr,
    crate::term::Expr,
) {
    let prop = input.node(Node::Sort(0));
    let one = input.level(crate::term::Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));
    let b2 = input.node(Node::Bound(2));
    let b3 = input.node(Node::Bound(3));
    let b4 = input.node(Node::Bound(4));

    let n_iff = input.env.name("Iff");
    let n_eq = input.env.name("Eq");
    let n_ne = input.env.name("Nonempty");
    let n_quot = input.env.name("Quot");
    let n_qmk = input.env.name("Quot.mk");
    let n_propext = input.env.name("propext");
    let n_choice = input.env.name("Classical.choice");
    let n_qsound = input.env.name("Quot.sound");

    // propext : ∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b
    let e_iff = input.node(Node::Const(n_iff, universe_args(&[])));
    let e_eq1 = input.node(Node::Const(n_eq, universe_args(&[one])));
    let iff_ab = {
        let a1 = input.node(Node::App(e_iff, b1));
        input.node(Node::App(a1, b0))
    };
    let eq_prop_ab = {
        let a1 = input.node(Node::App(e_eq1, prop));
        let a2 = input.node(Node::App(a1, b2));
        input.node(Node::App(a2, b1))
    };
    let ty_propext = {
        let r2 = input.node(Node::Pi(iff_ab, eq_prop_ab));
        let r1 = input.node(Node::Pi(prop, r2));
        input.node(Node::Pi(prop, r1))
    };
    let val_propext = input.node(Node::Const(n_propext, universe_args(&[])));

    // Classical.choice.{1} : ∀ {α : Sort 1}, Nonempty.{1} α → α
    let e_ne1 = input.node(Node::Const(n_ne, universe_args(&[one])));
    let ne_a = input.node(Node::App(e_ne1, b0));
    let ty_choice = {
        let r1 = input.node(Node::Pi(ne_a, b1));
        input.node(Node::Pi(type0, r1))
    };
    let val_choice = input.node(Node::Const(n_choice, universe_args(&[one])));

    // Quot.sound.{1} : ∀ {α : Sort 1} {r : α → α → Prop} {a b : α}, r a b → Eq.{1} (Quot.{1} α r) (Quot.mk.{1} α r a) (Quot.mk.{1} α r b)
    let e_quot1 = input.node(Node::Const(n_quot, universe_args(&[one])));
    let e_qmk1 = input.node(Node::Const(n_qmk, universe_args(&[one])));
    let rel_ty = {
        let p2 = input.node(Node::Pi(b1, prop));
        input.node(Node::Pi(b0, p2))
    };
    let h_ty = {
        let a1 = input.node(Node::App(b2, b1));
        input.node(Node::App(a1, b0))
    };
    let q_ar = {
        let a1 = input.node(Node::App(e_quot1, b4));
        input.node(Node::App(a1, b3))
    };
    let qmk_a = {
        let a1 = input.node(Node::App(e_qmk1, b4));
        let a2 = input.node(Node::App(a1, b3));
        input.node(Node::App(a2, b2))
    };
    let qmk_b = {
        let a1 = input.node(Node::App(e_qmk1, b4));
        let a2 = input.node(Node::App(a1, b3));
        input.node(Node::App(a2, b1))
    };
    let q_ret = {
        let a1 = input.node(Node::App(e_eq1, q_ar));
        let a2 = input.node(Node::App(a1, qmk_a));
        input.node(Node::App(a2, qmk_b))
    };
    let ty_qsound = {
        let r4 = input.node(Node::Pi(h_ty, q_ret));
        let r3 = input.node(Node::Pi(b2, r4));
        let r2 = input.node(Node::Pi(b1, r3));
        let r1 = input.node(Node::Pi(rel_ty, r2));
        input.node(Node::Pi(type0, r1))
    };
    let val_qsound = input.node(Node::Const(n_qsound, universe_args(&[one])));

    (ty_propext, val_propext, ty_choice, val_choice, ty_qsound, val_qsound)
}

#[test]
fn classical_certificate_lets_and_hand_attacks() {
    let path = vlean_sample_export_path();
    let file = std::fs::File::open(&path)
        .unwrap_or_else(|e| panic!("missing vlean sample fixture {}: {e}", path.display()));
    let len = file.metadata().unwrap().len();
    let mut input = Input::new_default(NonZeroUsize::new(4).unwrap());
    input.read(std::io::BufReader::new(file), Some(len)).unwrap();
    input.flush().unwrap();

    // `vlean-sample.ndjson` includes real Lean 4.36 `Nat` and `List` but omits `String`/`Char` to
    // stay small (~47 KB); declare minimal `String`/`Char` literal support matching `string-ordinary`.
    let prop = input.node(Node::Sort(0));
    let one = input.level(crate::term::Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));
    let b0 = input.node(Node::Bound(0));
    let n_nat = input.env.name("Nat");
    let n_nat_zero = input.env.name("Nat.zero");
    let n_list = input.env.name("List");
    let e_nat = input.node(Node::Const(n_nat, universe_args(&[])));
    let e_nat_zero = input.node(Node::Const(n_nat_zero, universe_args(&[])));
    let n_string = input.str_name(0, "String");
    let n_char = input.str_name(0, "Char");
    let n_char_of_nat = input.str_name(n_char, "ofNat");
    let n_string_of_list = input.str_name(n_string, "ofList");
    for name in [n_string, n_char] {
        input
            .declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: type0 },
                value: e_nat,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
    }
    let e_char = input.node(Node::Const(n_char, universe_args(&[])));
    let e_string = input.node(Node::Const(n_string, universe_args(&[])));
    let char_of_nat_ty = input.node(Node::Pi(e_nat, e_char));
    let char_of_nat_val = input.node(Node::Lam(e_nat, b0));
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_char_of_nat, params: vec![], ty: char_of_nat_ty },
            value: char_of_nat_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let e_list0 = input.node(Node::Const(n_list, universe_args(&[0])));
    let list_char = input.node(Node::App(e_list0, e_char));
    let sol_ty = input.node(Node::Pi(list_char, e_string));
    let sol_val = input.node(Node::Lam(list_char, e_nat_zero));
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_string_of_list, params: vec![], ty: sol_ty },
            value: sol_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    install_vlean_core(&mut input).unwrap();

    let n_eq = input.env.name("Eq");
    let n_choice = input.env.name("Classical.choice");
    let e_eq1 = input.node(Node::Const(n_eq, universe_args(&[one])));
    let (ty_propext, val_propext, ty_choice, val_choice, ty_qsound, val_qsound) =
        build_classical_axiom_lets(&mut input);

    // Certify `vleanSample` via synthetic duplicate replay (`_leanchecker_dup_0`) with
    // checkpoint + rollback and all 3 classical lets (`claim_name = "vleanSample"` != `d.name`).
    let rh_name = input.env.name("vleanSample");
    let rh_decl = input.env.get(rh_name).unwrap().clone();
    let spine = build_cert_spine(&mut input, "vleanSample", "sample-claim-bytes", rh_decl.ty);
    let let_q = input.node(Node::Let(ty_qsound, val_qsound, spine));
    let let_c = input.node(Node::Let(ty_choice, val_choice, let_q));
    let let_p = input.node(Node::Let(ty_propext, val_propext, let_c));

    let expected_mask =
        pins::AXIOM_PROPEXT | pins::AXIOM_CLASSICAL_CHOICE | pins::AXIOM_QUOT_SOUND;
    let _guard = verifier::test_hook::install(move |addr, _info, mask, claim| {
        if to_hex(&addr) == "0d5241c3403639be561cb64132de0b456a9a14af640c04fa3c159ee628c18f4d"
            && mask == expected_mask
            && claim == b"sample-claim-bytes"
        {
            VerifyVerdict::Accepted
        } else {
            VerifyVerdict::Refused(RefusalReason::OpeningMismatch, "mismatch".into())
        }
    });
    let cp = input.checkpoint().unwrap();
    let dup_ok = input.str_name(0, "_leanchecker_dup_0");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: dup_ok, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: let_p,
        })
        .unwrap();
    input.flush().unwrap();
    input.rollback(cp).unwrap();

    // Attack 1: out-of-order lets (choice before propext) refused at grammar stage.
    let cp = input.checkpoint().unwrap();
    let bad_order_inner = input.node(Node::Let(ty_propext, val_propext, spine));
    let bad_order = input.node(Node::Let(ty_choice, val_choice, bad_order_inner));
    let n_a1 = input.str_name(0, "_leanchecker_dup_a1");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a1, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: bad_order,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    assert!(err.to_string().contains("the vlean certificate of `_leanchecker_dup_a1` is refused:"));
    input.rollback(cp).unwrap();

    // Attack 2: duplicate propext let refused at grammar stage.
    let cp = input.checkpoint().unwrap();
    let dup_inner = input.node(Node::Let(ty_propext, val_propext, spine));
    let dup_outer = input.node(Node::Let(ty_propext, val_propext, dup_inner));
    let n_a2 = input.str_name(0, "_leanchecker_dup_a2");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a2, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: dup_outer,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    input.rollback(cp).unwrap();

    // Attack 3: wrong level argument on Classical.choice (`[0]` instead of `[1]`).
    let cp = input.checkpoint().unwrap();
    let bad_choice_val = input.node(Node::Const(n_choice, universe_args(&[0])));
    let bad_level = input.node(Node::Let(ty_choice, bad_choice_val, spine));
    let n_a3 = input.str_name(0, "_leanchecker_dup_a3");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a3, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: bad_level,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    input.rollback(cp).unwrap();

    // Attack 4: wrong let type (`Prop` instead of canonical propext type).
    let cp = input.checkpoint().unwrap();
    let bad_ty = input.node(Node::Let(prop, val_propext, spine));
    let n_a4 = input.str_name(0, "_leanchecker_dup_a4");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a4, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: bad_ty,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    input.rollback(cp).unwrap();

    // Attack 5: loose bound variable referencing the let binder inside `p_expr`.
    let cp = input.checkpoint().unwrap();
    let loose_spine = build_cert_spine(&mut input, "vleanSample", "sample-claim-bytes", b0);
    let loose_let = input.node(Node::Let(ty_propext, val_propext, loose_spine));
    let n_a5 = input.str_name(0, "_leanchecker_dup_a5");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a5, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: loose_let,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    input.rollback(cp).unwrap();

    // Attack 6: missing classical axiom permission (`mask = 0` when vleanSample uses classical axioms)
    // produces structured `HashError::ForbiddenAxiom` with human-readable name (no Debug handles).
    let cp = input.checkpoint().unwrap();
    let n_a6 = input.str_name(0, "_leanchecker_dup_a6");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_a6, params: rh_decl.params.clone(), ty: rh_decl.ty },
            value: spine,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    let diag = err.vlean_refusal().unwrap();
    assert_eq!(diag.reason, RefusalReason::HashError);
    assert!(matches!(diag.hash_error, Some(HashError::ForbiddenAxiom(_))));
    assert!(diag.detail.contains("rests on the axiom `"));
    assert!(!diag.detail.contains("ForbiddenAxiom("), "raw Debug leaked: {}", diag.detail);
    input.rollback(cp).unwrap();

    // Test all 8 axiom masks (0..=7) on a constructive statement (`True`), confirming exact mask forwarding
    // and separate permission-pin verification.
    let n_true = input.env.name("True");
    let e_true = input.node(Node::Const(n_true, universe_args(&[])));
    let observed_masks = std::sync::Arc::new(std::sync::Mutex::new(Vec::<u8>::new()));
    let observed_c = observed_masks.clone();
    drop(_guard);
    let _mask_guard = verifier::test_hook::install(move |_addr, _info, mask, _claim| {
        observed_c.lock().unwrap().push(mask);
        VerifyVerdict::Accepted
    });
    for mask in 0u8..8u8 {
        let cp = input.checkpoint().unwrap();
        let n_m = input.str_name(0, &format!("MaskCase_{mask}"));
        let mut expr = build_cert_spine(&mut input, &format!("MaskCase_{mask}"), "m", e_true);
        if (mask & pins::AXIOM_QUOT_SOUND) != 0 {
            expr = input.node(Node::Let(ty_qsound, val_qsound, expr));
        }
        if (mask & pins::AXIOM_CLASSICAL_CHOICE) != 0 {
            expr = input.node(Node::Let(ty_choice, val_choice, expr));
        }
        if (mask & pins::AXIOM_PROPEXT) != 0 {
            expr = input.node(Node::Let(ty_propext, val_propext, expr));
        }
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_m, params: vec![], ty: e_true },
                value: expr,
            })
            .unwrap();
        input.flush().unwrap();
        input.rollback(cp).unwrap();
    }
    assert_eq!(*observed_masks.lock().unwrap(), vec![0, 1, 2, 3, 4, 5, 6, 7]);
    drop(_mask_guard);

    // Native retry + literal-only Nat dependency: `Eq.{0} (Eq.{1} Nat (Nat.add 1 1) 2) (@Eq.refl.{1} Nat 2) (@Eq.refl.{1} Nat 2)`
    // triggers `native::authorized` inside `check_declaration` during `check_decl_type`, yet `verify_claim`
    // is invoked exactly once (only after final success of `check_declaration`).
    let n_nat = input.env.name("Nat");
    let n_nat_add = input.env.name("Nat.add");
    let n_eq_refl = input.env.name("Eq.refl");
    let e_nat = input.node(Node::Const(n_nat, universe_args(&[])));
    let e_add = input.node(Node::Const(n_nat_add, universe_args(&[])));
    let e_eq0 = input.node(Node::Const(n_eq, universe_args(&[0])));
    let e_refl1 = input.node(Node::Const(n_eq_refl, universe_args(&[one])));
    let lit1 = input.node(Node::Nat(BigUint::from(1u32).into()));
    let lit2 = input.node(Node::Nat(BigUint::from(2u32).into()));
    let add_1_1 = {
        let a1 = input.node(Node::App(e_add, lit1));
        input.node(Node::App(a1, lit1))
    };
    let eq_add_2 = {
        let a1 = input.node(Node::App(e_eq1, e_nat));
        let a2 = input.node(Node::App(a1, add_1_1));
        input.node(Node::App(a2, lit2))
    };
    let refl_2 = {
        let a1 = input.node(Node::App(e_refl1, e_nat));
        input.node(Node::App(a1, lit2))
    };
    let native_retry_ty = {
        let a1 = input.node(Node::App(e_eq0, eq_add_2));
        let a2 = input.node(Node::App(a1, refl_2));
        input.node(Node::App(a2, refl_2))
    };
    let retry_calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let retry_c = retry_calls.clone();
    let _retry_guard = verifier::test_hook::install(move |_addr, _info, _mask, _claim| {
        retry_c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        VerifyVerdict::Accepted
    });
    let cp = input.checkpoint().unwrap();
    let n_retry = input.str_name(0, "NativeRetryCert");
    let v_retry = build_cert_spine(&mut input, "NativeRetryCert", "retry", native_retry_ty);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_retry, params: vec![], ty: native_retry_ty },
            value: v_retry,
        })
        .unwrap();
    input.flush().unwrap();
    assert_eq!(retry_calls.load(std::sync::atomic::Ordering::SeqCst), 1);
    input.rollback(cp).unwrap();
}

#[test]
fn review_coverage_reordered_batch_cancellation_views_and_diagnostics() {
    // 1. Forced reordered batch (>256 jobs across 4 worker threads): verify every certified theorem
    //    calls `verify_claim` at most once (exactly once on accepted jobs) and preserves submission-order failure.
    let mut input = Input::new(NonZeroUsize::new(4).unwrap(), true);
    input
        .read(
            crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
            None,
        )
        .unwrap();
    input.flush().unwrap();
    {
        use crate::declaration::{Constructor, Inductive, InductiveBlock};
        let prop = input.node(Node::Sort(0));
        let nt = input.str_name(0, "True");
        let nti = input.str_name(nt, "intro");
        let et = input.node(Node::Const(nt, universe_args(&[])));
        input
            .declare(Declaration::Inductive(InductiveBlock {
                params: 0,
                types: vec![Inductive {
                    signature: Signature { name: nt, params: vec![], ty: prop },
                    indices: 0,
                    constructors: vec![Constructor {
                        signature: Signature { name: nti, params: vec![], ty: et },
                        fields: 0,
                        unsafe_: false,
                    }],
                    unsafe_: false,
                }],
            }))
            .unwrap();
        input.flush().unwrap();
    }
    install_vlean_core(&mut input).unwrap();
    let n_true = input.str_name(0, "True");
    let n_ti = input.str_name(n_true, "intro");
    let e_true = input.node(Node::Const(n_true, universe_args(&[])));
    let e_ti = input.node(Node::Const(n_ti, universe_args(&[])));

    let per_claim_calls =
        std::sync::Arc::new(std::sync::Mutex::new(rustc_hash::FxHashMap::<String, usize>::default()));
    let per_claim_c = per_claim_calls.clone();
    let _guard = verifier::test_hook::install(move |_addr, _info, _mask, claim| {
        let key = String::from_utf8_lossy(claim).into_owned();
        *per_claim_c.lock().unwrap().entry(key).or_insert(0) += 1;
        VerifyVerdict::Accepted
    });

    // Queue 270 declarations (exceeds 256 reorder threshold): 260 ordinary + 10 certified interleaved.
    let cp = input.checkpoint().unwrap();
    for i in 0..270usize {
        let name = input.str_name(0, &format!("BatchItem_{i:03}"));
        let val = if i % 27 == 0 {
            build_cert_spine(&mut input, &format!("BatchItem_{i:03}"), &format!("c{i}"), e_true)
        } else {
            e_ti
        };
        input
            .declare(Declaration::Theorem {
                signature: Signature { name, params: vec![], ty: e_true },
                value: val,
            })
            .unwrap();
    }
    input.flush().unwrap();
    {
        let map = per_claim_calls.lock().unwrap();
        assert_eq!(map.len(), 10);
        for (k, &count) in map.iter() {
            assert_eq!(count, 1, "claim {k} called {count} times");
        }
    }
    input.rollback(cp).unwrap();
    drop(_guard);

    // 1b. With one worker, namespace order starts with RecheckDefDep (job 0) and
    // RecheckLate (job 259). Its failure leaves RecheckUncovered (job 1) and the pad
    // jobs, including the certificate at 50, for recheck_run in submission order.
    {
        let mut single = Input::new(NonZeroUsize::MIN, true);
        single
            .read(
                crate::fixtures::text!("verification/counterexamples/string-ordinary").as_bytes(),
                None,
            )
            .unwrap();
        single.flush().unwrap();
        {
            use crate::declaration::{Constructor, Inductive, InductiveBlock};
            let s_prop = single.node(Node::Sort(0));
            let nt = single.str_name(0, "True");
            let nti = single.str_name(nt, "intro");
            let et = single.node(Node::Const(nt, universe_args(&[])));
            single
                .declare(Declaration::Inductive(InductiveBlock {
                    params: 0,
                    types: vec![Inductive {
                        signature: Signature { name: nt, params: vec![], ty: s_prop },
                        indices: 0,
                        constructors: vec![Constructor {
                            signature: Signature { name: nti, params: vec![], ty: et },
                            fields: 0,
                            unsafe_: false,
                        }],
                        unsafe_: false,
                    }],
                }))
                .unwrap();
            single.flush().unwrap();
        }
        install_vlean_core(&mut single).unwrap();
        let s_prop = single.node(Node::Sort(0));
        let s_true = single.str_name(0, "True");
        let s_ti = single.str_name(s_true, "intro");
        let se_true = single.node(Node::Const(s_true, universe_args(&[])));
        let se_ti = single.node(Node::Const(s_ti, universe_args(&[])));

        // Case A: uncovered `EarlyCert` fails in `recheck_run` -> trace MUST be `["c_late", "c_early"]`
        // (`c_mid` never called), reporting `EarlyCert` as earliest submission-order error.
        let trace_a = std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
        let trace_ac = trace_a.clone();
        let _recheck_a = verifier::test_hook::install(move |_addr, _info, _mask, claim| {
            let key = String::from_utf8_lossy(claim).into_owned();
            trace_ac.lock().unwrap().push(key.clone());
            if key == "c_early" {
                VerifyVerdict::Refused(RefusalReason::Unproven, "early failure in recheck".into())
            } else if key == "c_late" {
                VerifyVerdict::Refused(RefusalReason::Damaged, "late failure in worker".into())
            } else {
                VerifyVerdict::Accepted
            }
        });
        let cp = single.checkpoint().unwrap();
        let n_dep = single.str_name(0, "RecheckDefDepA");
        single
            .declare(Declaration::Definition {
                signature: Signature { name: n_dep, params: vec![], ty: s_prop },
                value: se_true,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            })
            .unwrap();
        let e_dep = single.node(Node::Const(n_dep, universe_args(&[])));
        let n_early = single.str_name(0, "RecheckUncoveredA");
        let v_early = build_cert_spine(&mut single, "RecheckUncoveredA", "c_early", se_true);
        single
            .declare(Declaration::Theorem {
                signature: Signature { name: n_early, params: vec![], ty: se_true },
                value: v_early,
            })
            .unwrap();
        for i in 2..259usize {
            let name = single.str_name(0, &format!("RecheckPadA_{i:03}"));
            let val = if i == 50 {
                build_cert_spine(&mut single, "RecheckMidA", "c_mid", se_true)
            } else {
                se_ti
            };
            single
                .declare(Declaration::Theorem {
                    signature: Signature { name, params: vec![], ty: se_true },
                    value: val,
                })
                .unwrap();
        }
        let n_late = single.str_name(0, "RecheckLateA");
        let v_late = build_cert_spine(&mut single, "RecheckLateA", "c_late", e_dep);
        single
            .declare(Declaration::Theorem {
                signature: Signature { name: n_late, params: vec![], ty: e_dep },
                value: v_late,
            })
            .unwrap();
        let err = single.flush().unwrap_err();
        let diag = err.vlean_refusal().unwrap();
        assert_eq!(diag.decl_name, n_early, "recheck_run must report uncovered earliest failure");
        assert_eq!(diag.reason, RefusalReason::Unproven);
        assert_eq!(
            *trace_a.lock().unwrap(),
            vec!["c_late".to_string(), "c_early".to_string()],
            "worker must fail on c_late first, then recheck_run must check uncovered c_early"
        );
        single.rollback(cp).unwrap();
        drop(_recheck_a);

        // Case B: uncovered `EarlyCert` and `MidCert` pass in `recheck_run` -> trace MUST be
        // `["c_late", "c_early", "c_mid"]` and `LateFail` stays earliest error without re-invoking `c_late`.
        let trace_b = std::sync::Arc::new(std::sync::Mutex::new(Vec::<String>::new()));
        let trace_bc = trace_b.clone();
        let _recheck_b = verifier::test_hook::install(move |_addr, _info, _mask, claim| {
            let key = String::from_utf8_lossy(claim).into_owned();
            trace_bc.lock().unwrap().push(key.clone());
            if key == "c_late" {
                VerifyVerdict::Refused(RefusalReason::Damaged, "late failure stays earliest".into())
            } else {
                VerifyVerdict::Accepted
            }
        });
        let cp = single.checkpoint().unwrap();
        let n_dep_b = single.str_name(0, "RecheckDefDepB");
        single
            .declare(Declaration::Definition {
                signature: Signature { name: n_dep_b, params: vec![], ty: s_prop },
                value: se_true,
                hints: Hints::Regular(1),
                safety: Safety::Safe,
            })
            .unwrap();
        let e_dep_b = single.node(Node::Const(n_dep_b, universe_args(&[])));
        let n_early_b = single.str_name(0, "RecheckUncoveredB");
        let v_early_b = build_cert_spine(&mut single, "RecheckUncoveredB", "c_early", se_true);
        single
            .declare(Declaration::Theorem {
                signature: Signature { name: n_early_b, params: vec![], ty: se_true },
                value: v_early_b,
            })
            .unwrap();
        for i in 2..259usize {
            let name = single.str_name(0, &format!("RecheckPadB_{i:03}"));
            let val = if i == 50 {
                build_cert_spine(&mut single, "RecheckMidB", "c_mid", se_true)
            } else {
                se_ti
            };
            single
                .declare(Declaration::Theorem {
                    signature: Signature { name, params: vec![], ty: se_true },
                    value: val,
                })
                .unwrap();
        }
        let n_late_b = single.str_name(0, "RecheckLateB");
        let v_late_b = build_cert_spine(&mut single, "RecheckLateB", "c_late", e_dep_b);
        single
            .declare(Declaration::Theorem {
                signature: Signature { name: n_late_b, params: vec![], ty: e_dep_b },
                value: v_late_b,
            })
            .unwrap();
        let err = single.flush().unwrap_err();
        let diag = err.vlean_refusal().unwrap();
        assert_eq!(diag.decl_name, n_late_b, "when earlier rechecked certs pass, late failure stands");
        assert_eq!(diag.reason, RefusalReason::Damaged);
        assert_eq!(
            *trace_b.lock().unwrap(),
            vec!["c_late".to_string(), "c_early".to_string(), "c_mid".to_string()],
            "recheck_run must check uncovered earlier certs in order without re-checking c_late"
        );
        single.rollback(cp).unwrap();
        drop(_recheck_b);
    }

    // 1c. Concurrent 4-worker batch with FailBatch4Late ordered before FailBatch4Uncovered:
    //     assert earliest submission-order failure and every claim called at most once.
    let fail_calls =
        std::sync::Arc::new(std::sync::Mutex::new(rustc_hash::FxHashMap::<String, usize>::default()));
    let fail_calls_c = fail_calls.clone();
    let _fail_guard = verifier::test_hook::install(move |_addr, _info, _mask, claim| {
        let key = String::from_utf8_lossy(claim).into_owned();
        *fail_calls_c.lock().unwrap().entry(key.clone()).or_insert(0) += 1;
        if key == "c_early" {
            VerifyVerdict::Refused(RefusalReason::Unproven, "earliest failure".into())
        } else if key == "c_late" {
            VerifyVerdict::Refused(RefusalReason::Damaged, "later failure".into())
        } else {
            VerifyVerdict::Accepted
        }
    });
    let cp = input.checkpoint().unwrap();
    let f_prop = input.node(Node::Sort(0));
    let n_dep4 = input.str_name(0, "FailBatch4Dep");
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_dep4, params: vec![], ty: f_prop },
            value: e_true,
            hints: Hints::Regular(1),
            safety: Safety::Safe,
        })
        .unwrap();
    let e_dep4 = input.node(Node::Const(n_dep4, universe_args(&[])));
    let earliest_fail_name = input.str_name(0, "FailBatch4Uncovered");
    let v_early4 = build_cert_spine(&mut input, "FailBatch4Uncovered", "c_early", e_true);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: earliest_fail_name, params: vec![], ty: e_true },
            value: v_early4,
        })
        .unwrap();
    for i in 2..269usize {
        let name = input.str_name(0, &format!("FailBatch4_{i:03}"));
        let val = if i % 27 == 0 {
            build_cert_spine(&mut input, &format!("FailBatch4_{i:03}"), &format!("c{i}"), e_true)
        } else {
            e_ti
        };
        input
            .declare(Declaration::Theorem {
                signature: Signature { name, params: vec![], ty: e_true },
                value: val,
            })
            .unwrap();
    }
    let n_late4 = input.str_name(0, "FailBatch4Late");
    let v_late4 = build_cert_spine(&mut input, "FailBatch4Late", "c_late", e_dep4);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_late4, params: vec![], ty: e_dep4 },
            value: v_late4,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    let diag = err.vlean_refusal().unwrap();
    assert_eq!(diag.decl_name, earliest_fail_name, "must report earliest submission-order failure");
    assert_eq!(diag.reason, RefusalReason::Unproven);
    {
        let map = fail_calls.lock().unwrap();
        assert_eq!(map.get("c_early").copied(), Some(1), "earliest failing claim called != 1");
        for (k, &count) in map.iter() {
            assert!(count <= 1, "claim {k} called {count} times (> 1) during reordered failure");
        }
    }
    input.rollback(cp).unwrap();
    drop(_fail_guard);

    // 2. Pre-cancelled flag stops certified capture/check with Cancelled without calling verifier.
    static CANCELLED_FLAG: std::sync::atomic::AtomicBool =
        std::sync::atomic::AtomicBool::new(true);
    let cancelled_calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let cancelled_c = cancelled_calls.clone();
    let _cancel_guard = verifier::test_hook::install(move |_addr, _info, _mask, _claim| {
        cancelled_c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        VerifyVerdict::Accepted
    });
    let cp = input.checkpoint().unwrap();
    let n_cancel = input.str_name(0, "CancelledCert");
    let v_cancel = build_cert_spine(&mut input, "CancelledCert", "never", e_true);
    let res = crate::limits::with_limits(0, 0, &CANCELLED_FLAG, || {
        input.declare(Declaration::Theorem {
            signature: Signature { name: n_cancel, params: vec![], ty: e_true },
            value: v_cancel,
        })?;
        input.flush()
    });
    assert!(res.is_err());
    assert_eq!(cancelled_calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    input.rollback(cp).unwrap();
    drop(_cancel_guard);

    // 3. Structured `HashError` diagnostics with human-readable display names (no raw Debug handles):
    //    partial dependency, custom axiom dependency, and renamed numeric/quoted/_private targets.
    let prop = input.node(Node::Sort(0));
    let n_partial = input.str_name(0, "MyPartialDef");
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_partial, params: vec![], ty: prop },
            value: e_true,
            hints: Hints::Opaque,
            safety: Safety::Partial,
        })
        .unwrap();
    let n_custom = input.str_name(0, "MyCustomAx");
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: n_custom, params: vec![], ty: prop },
            unsafe_: false,
        })
        .unwrap();
    input.flush().unwrap();

    let e_partial = input.node(Node::Const(n_partial, universe_args(&[])));
    let e_custom = input.node(Node::Const(n_custom, universe_args(&[])));

    let ok_calls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let ok_c = ok_calls.clone();
    let _ok_guard = verifier::test_hook::install(move |_a, _i, _m, _c| {
        ok_c.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        VerifyVerdict::Accepted
    });

    // 3a. Partial dependency in a safe theorem type is rejected fail-closed by ordinary `check_declaration`
    //     before the verifier is ever invoked; directly hashing `n_partial` also returns `HashError::UnsafeDeclaration`.
    let cp = input.checkpoint().unwrap();
    let n_use_partial = input.str_name(0, "UsePartialThm");
    let v_use_partial = build_cert_spine(&mut input, "UsePartialThm", "c", e_partial);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_use_partial, params: vec![], ty: e_partial },
            value: v_use_partial,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert!(err.vlean_refusal().is_none(), "ordinary typecheck should reject partial dep first: {err}");
    assert_eq!(ok_calls.load(std::sync::atomic::Ordering::SeqCst), 0);
    input.rollback(cp).unwrap();
    {
        let plan = TestPlan::from_input(&input);
        let mut h = plan.hasher(&input);
        let mut budget = crate::limits::Budget::from(crate::limits::Limits::none());
        assert_eq!(
            h.address_with_budget(n_partial, &mut budget),
            Err(HashError::UnsafeDeclaration(n_partial))
        );
    }

    // 3b. Custom axiom refusal carries typed HashError::ForbiddenAxiom and readable name.
    let cp = input.checkpoint().unwrap();
    let n_use_custom = input.str_name(0, "UseCustomThm");
    let v_use_custom = build_cert_spine(&mut input, "UseCustomThm", "c", e_custom);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_use_custom, params: vec![], ty: e_custom },
            value: v_use_custom,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    let diag = err.vlean_refusal().unwrap();
    assert_eq!(diag.reason, RefusalReason::HashError);
    assert_eq!(diag.hash_error, Some(HashError::ForbiddenAxiom(n_custom)));
    assert!(diag.detail.contains("`MyCustomAx`"), "detail: {}", diag.detail);
    assert!(!diag.detail.contains("ForbiddenAxiom("), "raw Debug leaked: {}", diag.detail);
    assert!(err.to_string().contains("the vlean certificate of `UseCustomThm` is refused:"));
    input.rollback(cp).unwrap();

    // 3b2. Claim name colliding with a reached declaration (`True`) carries typed HashError::NameCollision.
    let cp = input.checkpoint().unwrap();
    let n_collide = input.str_name(0, "CollideWithTrue");
    let v_collide = build_cert_spine(&mut input, "True", "c", e_true);
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_collide, params: vec![], ty: e_true },
            value: v_collide,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    let diag = err.vlean_refusal().unwrap();
    assert_eq!(diag.reason, RefusalReason::HashError);
    assert_eq!(diag.hash_error, Some(HashError::TargetNameCollision(n_true)));
    assert!(diag.detail.contains("collides with reached declaration `True`"), "detail: {}", diag.detail);
    input.rollback(cp).unwrap();

    // 3b3. Refusing the same duplicate/certified theorem twice (with checkpoint/rollback and again)
    //      followed by an ordinary theorem reusing `e_true` leaves input state intact.
    for round in 0..2usize {
        let cp = input.checkpoint().unwrap();
        let n_dup_ref = input.str_name(0, "RepeatedRefusedCert");
        let v_dup_ref = build_cert_spine(&mut input, "True", "c", e_true);
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_dup_ref, params: vec![], ty: e_true },
                value: v_dup_ref,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        assert_eq!(
            err.vlean_refusal().unwrap().hash_error,
            Some(HashError::TargetNameCollision(n_true)),
            "round {round}"
        );
        input.rollback(cp).unwrap();
    }
    {
        let cp = input.checkpoint().unwrap();
        let n_ord = input.str_name(0, "OrdinaryReuseAfterRefusal");
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_ord, params: vec![], ty: e_true },
                value: e_ti,
            })
            .unwrap();
        input.flush().unwrap();
        input.rollback(cp).unwrap();
    }

    // 3c. Renamed numeric, quoted, and `_private.M.0.bar` claim names compute exact addresses through check_certified_job.
    let seen_addrs = std::sync::Arc::new(std::sync::Mutex::new(Vec::<Digest>::new()));
    let seen_c = seen_addrs.clone();
    drop(_ok_guard);
    let _rec_guard = verifier::test_hook::install(move |addr, _info, _mask, _claim| {
        seen_c.lock().unwrap().push(addr);
        VerifyVerdict::Accepted
    });
    for (idx, claim_lit) in [
        "Foo.0.1",
        "Foo.«1».«a.b»",
        "_private.MyMod.0.secretThm",
    ]
    .iter()
    .enumerate()
    {
        let cp = input.checkpoint().unwrap();
        let n_r = input.str_name(0, &format!("RenamedTarget_{idx}"));
        let v_r = build_cert_spine(&mut input, claim_lit, "c", e_true);
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_r, params: vec![], ty: e_true },
                value: v_r,
            })
            .unwrap();
        input.flush().unwrap();
        input.rollback(cp).unwrap();
    }
    let addrs = seen_addrs.lock().unwrap().clone();
    assert_eq!(addrs.len(), 3);
    // Compare each captured address directly against reference encodings (not only distinctness).
    let true_addr = {
        let plan = TestPlan::from_input(&input);
        let mut h = plan.hasher(&input);
        h.address(n_true).unwrap()
    };
    let empty_ls = encoding::level_list(&[]).unwrap();
    let true_stmt = encoding::expr_const(&true_addr, &empty_ls);
    let anon = encoding::name_anon();
    let ref_name_0 = {
        let p1 = encoding::name_str(&anon, "Foo").unwrap();
        let p2 = encoding::name_num(&p1, &BigUint::from(0u32)).unwrap();
        encoding::name_num(&p2, &BigUint::from(1u32)).unwrap()
    };
    let ref_name_1 = {
        let p1 = encoding::name_str(&anon, "Foo").unwrap();
        let p2 = encoding::name_str(&p1, "1").unwrap();
        encoding::name_str(&p2, "a.b").unwrap()
    };
    let ref_name_2 = {
        let p1 = encoding::name_str(&anon, "_private").unwrap();
        let p2 = encoding::name_str(&p1, "MyMod").unwrap();
        let p3 = encoding::name_num(&p2, &BigUint::from(0u32)).unwrap();
        encoding::name_str(&p3, "secretThm").unwrap()
    };
    assert_eq!(addrs[0], encoding::theorem(0, &ref_name_0, &true_stmt).unwrap().address);
    assert_eq!(addrs[1], encoding::theorem(0, &ref_name_1, &true_stmt).unwrap().address);
    assert_eq!(addrs[2], encoding::theorem(0, &ref_name_2, &true_stmt).unwrap().address);
    drop(_rec_guard);

    // 4. Hidden / routed-copy view check:
    //    - A relocated copy of `VLean.sound` in a root view is NOT accepted as canonical `VLean.sound`.
    //    - A hidden canonical `VLean.sound` in raw `env.decls()` is still detected by `env_has_canonical_vlean_sound`.
    assert!(cert::env_has_canonical_vlean_sound(&input.env));
    let mut root = Input::new_root_default(NonZeroUsize::MIN);
    let one = root.level(crate::term::Univ::Succ(0));
    let type0 = root.node(Node::Sort(one));
    let r_prop = root.node(Node::Sort(0));
    let _rcp = root.checkpoint().unwrap();
    root.enter_root_view(0, "_leap_import_root_1", &[], &[], true, &[]).unwrap();
    let r_str_orig = root.str_name(0, "String");
    let r_str = root.declaration_name(r_str_orig);
    assert_ne!(r_str, r_str_orig, "root view relocates protected String");
    root.declare(Declaration::Axiom {
        signature: Signature { name: r_str, params: vec![], ty: type0 },
        unsafe_: false,
    })
    .unwrap();
    let r_vlean = root.str_name(0, "VLean");
    let r_sound_orig = root.str_name(r_vlean, "sound");
    let r_sound_copy = root.declaration_name(r_sound_orig);
    assert_ne!(r_sound_copy, r_sound_orig, "root view relocates protected VLean.sound");
    root.declare(Declaration::Axiom {
        signature: Signature { name: r_sound_copy, params: vec![], ty: r_prop },
        unsafe_: false,
    })
    .unwrap();
    root.flush().unwrap();
    assert!(!cert::is_canonical_vlean_sound(&root.env, r_sound_copy));
    assert!(!cert::env_has_canonical_vlean_sound(&root.env));
    assert!(root.spelling("String").is_none(), "relocated String copy must not be an implicit pin");

    // 4b. A canonical `VLean.sound` installed in module M1 but hidden in module M2 (which does not import M1)
    //     is still detected by `env_has_canonical_vlean_sound` (raw structural scan) while invisible to `spelling`.
    let mut hidden_input = Input::new(NonZeroUsize::MIN, true);
    let tc = [0u8; 32];
    hidden_input.name_native_module(0, "HiddenM0").unwrap();
    hidden_input.name_native_module(1, "HiddenM1").unwrap();
    hidden_input.name_native_module(2, "HiddenM2").unwrap();
    let m0 = crate::parse::artifact::Module {
        index: 0,
        name: "HiddenM0",
        toolchain: tc,
        imports: &[],
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    };
    let cp0 = hidden_input.begin_module_artifact(&m0).unwrap();
    let h_one = hidden_input.level(crate::term::Univ::Succ(0));
    let h_type0 = hidden_input.node(Node::Sort(h_one));
    let h_string = hidden_input.str_name(0, "String");
    hidden_input
        .declare(Declaration::Axiom {
            signature: Signature { name: h_string, params: vec![], ty: h_type0 },
            unsafe_: false,
        })
        .unwrap();
    hidden_input.flush().unwrap();
    let sec0 = hidden_input
        .commit_module_artifact(cp0, &m0, crate::parse::artifact::Provenance::Source)
        .unwrap();
    let imp0 = crate::parse::artifact::Import { module: 0, hash: sec0.hash };
    let m1 = crate::parse::artifact::Module {
        index: 1,
        name: "HiddenM1",
        toolchain: tc,
        imports: &[imp0],
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    };
    let cp1 = hidden_input.begin_module_artifact(&m1).unwrap();
    install_vlean_core(&mut hidden_input).unwrap();
    let _sec1 = hidden_input
        .commit_module_artifact(cp1, &m1, crate::parse::artifact::Provenance::Source)
        .unwrap();
    let m2 = crate::parse::artifact::Module {
        index: 2,
        name: "HiddenM2",
        toolchain: tc,
        imports: &[imp0],
        partial_axioms: &[],
        expose_all: true,
        expose_private_of: &[],
    };
    let _cp2 = hidden_input.begin_module_artifact(&m2).unwrap();
    assert!(
        hidden_input.spelling("VLean.sound").is_none(),
        "VLean.sound from non-imported module must be hidden from spelling"
    );
    assert!(
        cert::env_has_canonical_vlean_sound(&hidden_input.env),
        "raw structural scan must detect hidden canonical VLean.sound"
    );
}

#[test]
fn changed_437_pins_refused_with_pin_mismatch() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    let mut input = setup_vlean_env(true);
    install_vlean_core(&mut input).unwrap();

    // Declare all seven Lean 4.37-changed pins (`String`, `String.ofList`, `autoParam`, `Nat.gcd`,
    // `Nat.land`, `Nat.lor`, `Nat.xor`) with definitions that diverge from the verifier's Lean 4.36
    // embedded pins. (`String` is already declared as an axiom in `setup_vlean_env`, which diverges
    // from Lean 4.36's inductive `String`.)
    let prop = input.node(Node::Sort(0));
    let one = input.level(crate::term::Univ::Succ(0));
    let type0 = input.node(Node::Sort(one));
    let n_nat = input.spelling("Nat").unwrap();
    let e_nat = input.node(Node::Const(n_nat, universe_args(&[])));
    let n_true = input.spelling("True").unwrap();
    let e_true = input.node(Node::Const(n_true, universe_args(&[])));
    let n_string = input.spelling("String").unwrap();
    let e_string = input.node(Node::Const(n_string, universe_args(&[])));
    let b0 = input.node(Node::Bound(0));
    let b1 = input.node(Node::Bound(1));

    // `setup_vlean_env` already declares `String` and `String.ofList` with non-4.36 definitions.
    let n_string_of_list = input.spelling("String.ofList").unwrap();
    let nat_to_nat = input.node(Node::Pi(e_nat, e_nat));

    // `def autoParam (p : Prop) : Prop := p` (divergent from Lean 4.36's `autoParam`)
    let n_auto_param = input.str_name(0, "autoParam");
    let ap_ty = input.node(Node::Pi(prop, prop));
    let ap_val = input.node(Node::Lam(prop, b0));
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_auto_param, params: vec![], ty: ap_ty },
            value: ap_val,
            hints: crate::env::Hints::Regular(1),
            safety: crate::declaration::Safety::Safe,
        })
        .unwrap();

    // Divergent definitions for the four changed 4.37 `Nat` arithmetic pins: `gcd`, `land`, `lor`, `xor`.
    let nat_bin_ty = input.node(Node::Pi(e_nat, nat_to_nat));
    let nat_bin_inner = input.node(Node::Lam(e_nat, b1));
    let nat_bin_val = input.node(Node::Lam(e_nat, nat_bin_inner));
    let mut nat_op_names = Vec::new();
    for (op, pin) in [
        ("gcd", pins::PinId::NatGcd),
        ("land", pins::PinId::NatLand),
        ("lor", pins::PinId::NatLor),
        ("xor", pins::PinId::NatXor),
    ] {
        let n_op = input.str_name(n_nat, op);
        input
            .declare(Declaration::Definition {
                signature: Signature { name: n_op, params: vec![], ty: nat_bin_ty },
                value: nat_bin_val,
                hints: crate::env::Hints::Regular(1),
                safety: crate::declaration::Safety::Safe,
            })
            .unwrap();
        nat_op_names.push((op, n_op, pin));
    }
    input.flush().unwrap();

    let calls = Arc::new(AtomicUsize::new(0));
    let calls_c = Arc::clone(&calls);
    let _hook = verifier::test_hook::install(move |_, _, _, _| {
        calls_c.fetch_add(1, Ordering::SeqCst);
        VerifyVerdict::Accepted
    });

    let e_zero = input.node(Node::Nat(std::sync::Arc::new(BigUint::from(0u32))));

    // 1. Direct `String` reference -> `PinId::String`.
    {
        let cp = input.checkpoint().unwrap();
        let ty = input.node(Node::Pi(e_string, e_true));
        let val = build_cert_spine(&mut input, "thmPinString", "claim", ty);
        let n_thm = input.str_name(0, "thmPinString");
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_thm, params: vec![], ty },
                value: val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("vlean refusal diagnostic");
        assert_eq!(diag.reason, RefusalReason::HashError);
        assert_eq!(diag.hash_error, Some(HashError::PinMismatch(pins::PinId::String)));
        assert!(diag.hashes.is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        input.rollback(cp).unwrap();
    }

    // 2. Direct `String.ofList` reference -> refused with `PinMismatch` (hits `String.ofList` or
    //    its changed `String`/`Char`/`List` dependencies, matching stock Lean 4.37.0) and 0 verifier calls.
    {
        let cp = input.checkpoint().unwrap();
        let e_sol = input.node(Node::Const(n_string_of_list, universe_args(&[])));
        let sol_ty = input.env.get(n_string_of_list).unwrap().ty;
        let ty = input.node(Node::Let(sol_ty, e_sol, e_true));
        let val = build_cert_spine(&mut input, "thmPinStringOfList", "claim", ty);
        let n_thm = input.str_name(0, "thmPinStringOfList");
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_thm, params: vec![], ty },
                value: val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("vlean refusal diagnostic");
        assert_eq!(diag.reason, RefusalReason::HashError);
        assert!(
            matches!(
                diag.hash_error,
                Some(HashError::PinMismatch(
                    pins::PinId::StringOfList
                        | pins::PinId::String
                        | pins::PinId::Char
                        | pins::PinId::List
                ))
            ),
            "expected PinMismatch for String.ofList closure, got {:?}",
            diag.hash_error
        );
        assert!(diag.hashes.is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        input.rollback(cp).unwrap();
    }

    // 2b. Isolate `PinId::StringOfList` directly (without `String`/`List`/`Char` in its own type)
    //     so `HashError::PinMismatch(PinId::StringOfList)` itself is explicitly exercised.
    {
        let mut isolated = Input::new_default(NonZeroUsize::MIN);
        let i_prop = isolated.node(Node::Sort(0));
        let i_b0 = isolated.node(Node::Bound(0));
        let i_str = isolated.str_name(0, "String");
        let i_sol = isolated.str_name(i_str, "ofList");
        let i_sol_ty = isolated.node(Node::Pi(i_prop, i_prop));
        let i_sol_val = isolated.node(Node::Lam(i_prop, i_b0));
        isolated
            .declare(Declaration::Definition {
                signature: Signature { name: i_sol, params: vec![], ty: i_sol_ty },
                value: i_sol_val,
                hints: crate::env::Hints::Regular(1),
                safety: crate::declaration::Safety::Safe,
            })
            .unwrap();
        isolated.flush().unwrap();
        let e_sol = isolated.node(Node::Const(i_sol, universe_args(&[])));
        let ty_inner = isolated.node(Node::Pi(i_prop, i_b0));
        let ty = isolated.node(Node::App(e_sol, ty_inner));
        let plan = TestPlan::from_input(&isolated);
        let mut hasher = plan.hasher(&isolated);
        let mut budget = crate::limits::Budget::from(crate::limits::Limits::none());
        let cname = [hasher::NamePart::Str("thmOnlyStringOfList".to_owned())];
        let res = hasher.certify_theorem(&cname, &[], ty, 0, [None, None, None], plan.implicit_pins, &mut budget);
        assert_eq!(res.unwrap_err(), HashError::PinMismatch(pins::PinId::StringOfList));
    }

    // 3. Direct `autoParam` reference -> `PinId::AutoParam`.
    {
        let cp = input.checkpoint().unwrap();
        let e_ap = input.node(Node::Const(n_auto_param, universe_args(&[])));
        let ty = input.node(Node::App(e_ap, e_true));
        let val = build_cert_spine(&mut input, "thmPinAutoParam", "claim", ty);
        let n_thm = input.str_name(0, "thmPinAutoParam");
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_thm, params: vec![], ty },
                value: val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("vlean refusal diagnostic");
        assert_eq!(diag.reason, RefusalReason::HashError);
        assert_eq!(diag.hash_error, Some(HashError::PinMismatch(pins::PinId::AutoParam)));
        assert!(diag.hashes.is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        input.rollback(cp).unwrap();
    }

    // 4–7. Direct `Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor` references -> exact `PinId::Nat*`.
    for (op, n_op, expected_pin) in nat_op_names {
        let cp = input.checkpoint().unwrap();
        let e_op = input.node(Node::Const(n_op, universe_args(&[])));
        let op0 = input.node(Node::App(e_op, e_zero));
        let op00 = input.node(Node::App(op0, e_zero));
        let ty = input.node(Node::Let(e_nat, op00, e_true));
        let name = format!("thmPinNat_{op}");
        let val = build_cert_spine(&mut input, &name, "claim", ty);
        let n_thm = input.str_name(0, &name);
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_thm, params: vec![], ty },
                value: val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("vlean refusal diagnostic");
        assert_eq!(diag.reason, RefusalReason::HashError, "pin {op}");
        assert_eq!(diag.hash_error, Some(HashError::PinMismatch(expected_pin)), "pin {op}");
        assert!(diag.hashes.is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        input.rollback(cp).unwrap();
    }

    // 8. Statement reaching a `Node::Str` literal -> refused on the string-interface pin closure.
    {
        let cp = input.checkpoint().unwrap();
        let e_str_lit = input.node(Node::Str(std::sync::Arc::new(String::from("v437"))));
        let ty = input.node(Node::Let(e_string, e_str_lit, e_true));
        let val = build_cert_spine(&mut input, "thmPinStrLit", "claim", ty);
        let n_thm = input.str_name(0, "thmPinStrLit");
        input
            .declare(Declaration::Theorem {
                signature: Signature { name: n_thm, params: vec![], ty },
                value: val,
            })
            .unwrap();
        let err = input.flush().unwrap_err();
        let diag = err.vlean_refusal().expect("vlean refusal diagnostic");
        assert_eq!(diag.reason, RefusalReason::HashError);
        assert!(
            matches!(
                diag.hash_error,
                Some(HashError::PinMismatch(
                    pins::PinId::String
                        | pins::PinId::StringOfList
                        | pins::PinId::Char
                        | pins::PinId::CharOfNat
                        | pins::PinId::List
                        | pins::PinId::ListNil
                        | pins::PinId::ListCons
                ))
            ),
            "expected PinMismatch on string interface pin, got {:?}",
            diag.hash_error
        );
        assert!(diag.hashes.is_none());
        assert_eq!(calls.load(Ordering::SeqCst), 0);
        input.rollback(cp).unwrap();
    }

    // 9. Control: statement reaching no changed pin (`True`) succeeds and invokes the verifier once.
    let _ = type0;
    let val_ok = build_cert_spine(&mut input, "thmNoChangedPin", "claim", e_true);
    let n_thm_ok = input.str_name(0, "thmNoChangedPin");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_thm_ok, params: vec![], ty: e_true },
            value: val_ok,
        })
        .unwrap();
    input.flush().unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[test]
fn standalone_read_and_check_refuses_vlean_sound_and_certificates() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    let calls = Arc::new(AtomicUsize::new(0));
    let calls_c = Arc::clone(&calls);
    let _hook = verifier::test_hook::install(move |_, _, _, _| {
        calls_c.fetch_add(1, Ordering::SeqCst);
        VerifyVerdict::Accepted
    });

    // Build on `vlean-sample.ndjson` (Nat=38, Nat.zero=39, List=132, True=22, True.intro=23;
    // max in=140, il=8, ie=636) so the certificate streams below are genuinely admissible under
    // `Input::new(..., true).read(...)` and refused by standalone OFF `read_and_check`.
    let sample = std::fs::read_to_string(vlean_sample_export_path()).unwrap();
    let suffix_no_sound = "\
{\"il\":10001,\"succ\":0}\n\
{\"in\":10001,\"str\":{\"pre\":0,\"str\":\"String\"}}\n\
{\"in\":10002,\"str\":{\"pre\":0,\"str\":\"Char\"}}\n\
{\"in\":10003,\"str\":{\"pre\":10002,\"str\":\"ofNat\"}}\n\
{\"in\":10004,\"str\":{\"pre\":10001,\"str\":\"ofList\"}}\n\
{\"in\":10005,\"str\":{\"pre\":0,\"str\":\"VLean\"}}\n\
{\"in\":10006,\"str\":{\"pre\":10005,\"str\":\"Accepted\"}}\n\
{\"in\":10007,\"str\":{\"pre\":10005,\"str\":\"sound\"}}\n\
{\"in\":10008,\"str\":{\"pre\":0,\"str\":\"rec\"}}\n\
{\"in\":10009,\"str\":{\"pre\":0,\"str\":\"rec_x\"}}\n\
{\"in\":10010,\"num\":{\"pre\":0,\"i\":23}}\n\
{\"in\":10011,\"str\":{\"pre\":0,\"str\":\"certThm\"}}\n\
{\"ie\":10000,\"sort\":0}\n\
{\"ie\":10001,\"sort\":10001}\n\
{\"ie\":10002,\"const\":{\"name\":38,\"us\":[]}}\n\
{\"ie\":10003,\"const\":{\"name\":39,\"us\":[]}}\n\
{\"ie\":10004,\"const\":{\"name\":132,\"us\":[0]}}\n\
{\"ie\":10005,\"const\":{\"name\":22,\"us\":[]}}\n\
{\"ie\":10006,\"const\":{\"name\":23,\"us\":[]}}\n\
{\"ie\":10007,\"const\":{\"name\":10001,\"us\":[]}}\n\
{\"ie\":10008,\"const\":{\"name\":10002,\"us\":[]}}\n\
{\"ie\":10009,\"bvar\":0}\n\
{\"ie\":10010,\"bvar\":1}\n\
{\"ie\":10011,\"bvar\":2}\n\
{\"ie\":10012,\"forallE\":{\"name\":0,\"type\":10002,\"body\":10008,\"binderInfo\":\"default\"}}\n\
{\"ie\":10013,\"lam\":{\"name\":0,\"type\":10002,\"body\":10009,\"binderInfo\":\"default\"}}\n\
{\"ie\":10014,\"app\":{\"fn\":10004,\"arg\":10008}}\n\
{\"ie\":10015,\"forallE\":{\"name\":0,\"type\":10014,\"body\":10007,\"binderInfo\":\"default\"}}\n\
{\"ie\":10016,\"lam\":{\"name\":0,\"type\":10014,\"body\":10003,\"binderInfo\":\"default\"}}\n\
{\"ie\":10017,\"forallE\":{\"name\":0,\"type\":10000,\"body\":10000,\"binderInfo\":\"default\"}}\n\
{\"ie\":10018,\"forallE\":{\"name\":0,\"type\":10007,\"body\":10017,\"binderInfo\":\"default\"}}\n\
{\"ie\":10019,\"forallE\":{\"name\":0,\"type\":10007,\"body\":10018,\"binderInfo\":\"default\"}}\n\
{\"ie\":10020,\"lam\":{\"name\":0,\"type\":10000,\"body\":10009,\"binderInfo\":\"default\"}}\n\
{\"ie\":10021,\"lam\":{\"name\":0,\"type\":10007,\"body\":10020,\"binderInfo\":\"default\"}}\n\
{\"ie\":10022,\"lam\":{\"name\":0,\"type\":10007,\"body\":10021,\"binderInfo\":\"default\"}}\n\
{\"ie\":10023,\"const\":{\"name\":10006,\"us\":[]}}\n\
{\"ie\":10024,\"app\":{\"fn\":10023,\"arg\":10011}}\n\
{\"ie\":10025,\"app\":{\"fn\":10024,\"arg\":10010}}\n\
{\"ie\":10026,\"app\":{\"fn\":10025,\"arg\":10009}}\n\
{\"ie\":10027,\"forallE\":{\"name\":0,\"type\":10026,\"body\":10010,\"binderInfo\":\"default\"}}\n\
{\"ie\":10028,\"forallE\":{\"name\":0,\"type\":10000,\"body\":10027,\"binderInfo\":\"default\"}}\n\
{\"ie\":10029,\"forallE\":{\"name\":0,\"type\":10007,\"body\":10028,\"binderInfo\":\"default\"}}\n\
{\"ie\":10030,\"forallE\":{\"name\":0,\"type\":10007,\"body\":10029,\"binderInfo\":\"default\"}}\n\
{\"ie\":10031,\"const\":{\"name\":10007,\"us\":[]}}\n\
{\"ie\":10032,\"const\":{\"name\":10008,\"us\":[]}}\n\
{\"ie\":10033,\"const\":{\"name\":10009,\"us\":[]}}\n\
{\"ie\":10034,\"const\":{\"name\":10010,\"us\":[]}}\n\
{\"ie\":10035,\"strVal\":\"claim\"}\n\
{\"def\":{\"name\":10001,\"levelParams\":[],\"type\":10001,\"value\":10002,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10001]}}\n\
{\"def\":{\"name\":10002,\"levelParams\":[],\"type\":10001,\"value\":10002,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10002]}}\n\
{\"def\":{\"name\":10003,\"levelParams\":[],\"type\":10012,\"value\":10013,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10003]}}\n\
{\"def\":{\"name\":10004,\"levelParams\":[],\"type\":10015,\"value\":10016,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10004]}}\n\
{\"def\":{\"name\":10008,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10008]}}\n\
{\"def\":{\"name\":10009,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10009]}}\n\
{\"def\":{\"name\":10010,\"levelParams\":[],\"type\":10000,\"value\":10005,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[10010]}}\n\
{\"opaque\":{\"name\":10006,\"levelParams\":[],\"type\":10019,\"value\":10022,\"isUnsafe\":false,\"all\":[10006]}}\n";
    let prefix = format!("{sample}{suffix_no_sound}");

    // Sanity check: the prefix without `VLean.sound` (including `rec`, `rec_x`, `23`, and
    // `VLean.Accepted`) is accepted by standalone `read_and_check` in OFF mode.
    let (ok_res, _) = Input::new(NonZeroUsize::MIN, false).read_and_check(prefix.as_bytes(), None);
    ok_res.expect("prefix without VLean.sound must be accepted in standalone OFF mode");
    assert_eq!(calls.load(Ordering::SeqCst), 0);

    let base = format!(
        "{prefix}{{\"axiom\":{{\"name\":10007,\"levelParams\":[],\"type\":10030,\"isUnsafe\":false}}}}\n"
    );

    // 1. Export containing `VLean.sound` alone is refused by `read_and_check` in standalone OFF mode.
    let (res, _) = Input::new(NonZeroUsize::MIN, false).read_and_check(base.as_bytes(), None);
    let err = res.expect_err("standalone OFF read_and_check must refuse VLean.sound");
    assert!(err.to_string().contains("VLean.sound"), "unexpected error: {err}");
    assert_eq!(calls.load(Ordering::SeqCst), 0);

    // 2. Build genuinely admissible certificate streams over `rec`, `rec_x`, and numeric root `23`
    //    (using `True.intro` and `"all":[10011]`). Verify that `Input::new(..., true).read` accepts
    //    the distinct-claim certificate (invoking the verifier once), while standalone OFF
    //    `read_and_check` refuses every one of them at `VLean.sound` install with 0 verifier calls.
    for (label, prop_ie, claim_name_str, admissible_under_on_read) in [
        ("distinct_over_rec", 10032u32, "certThm", true),
        ("distinct_over_rec_x", 10033u32, "certThm", true),
        ("distinct_over_23", 10034u32, "certThm", true),
        ("colliding_rec", 10032u32, "rec", false),
        ("colliding_rec_x", 10033u32, "rec_x", false),
        ("colliding_23", 10034u32, "23", false),
    ] {
        let with_cert = format!(
            "{base}\
{{\"ie\":10036,\"strVal\":\"{claim_name_str}\"}}\n\
{{\"ie\":10037,\"app\":{{\"fn\":10031,\"arg\":10036}}}}\n\
{{\"ie\":10038,\"app\":{{\"fn\":10037,\"arg\":10035}}}}\n\
{{\"ie\":10039,\"app\":{{\"fn\":10038,\"arg\":{prop_ie}}}}}\n\
{{\"ie\":10040,\"app\":{{\"fn\":10039,\"arg\":10006}}}}\n\
{{\"thm\":{{\"name\":10011,\"levelParams\":[],\"type\":{prop_ie},\"value\":10040,\"all\":[10011]}}}}\n"
        );
        if admissible_under_on_read {
            calls.store(0, Ordering::SeqCst);
            let mut on_input = Input::new(NonZeroUsize::MIN, true);
            on_input.read(with_cert.as_bytes(), None).unwrap();
            on_input.flush().expect(&format!("ON read must accept valid certificate ({label})"));
            assert_eq!(calls.load(Ordering::SeqCst), 1, "ON read must call verifier once ({label})");
        }
        calls.store(0, Ordering::SeqCst);
        let (res, _) =
            Input::new(NonZeroUsize::MIN, false).read_and_check(with_cert.as_bytes(), None);
        let err = res.expect_err(&format!("standalone OFF must refuse certified export ({label})"));
        assert!(err.to_string().contains("VLean.sound"), "case {label}: {err}");
        assert_eq!(calls.load(Ordering::SeqCst), 0, "verifier must never be called ({label})");
    }
}

#[test]
fn append_node_unshared_handles_cert_and_hash_parity() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    // Build `VLean.Accepted` and `VLean.sound` entirely with `append_node` (unshared handles) in
    // OFF mode -> OFF guard still refuses canonical `VLean.sound` installation.
    {
        let mut off_input = setup_vlean_env(false);
        let prop = off_input.append_node(Node::Sort(0));
        let n_string = off_input.str_name(0, "String");
        let e_string_1 = off_input.append_node(Node::Const(n_string, universe_args(&[])));
        let e_string_2 = off_input.append_node(Node::Const(n_string, universe_args(&[])));
        assert_ne!(e_string_1, e_string_2);
        let n_vlean = off_input.str_name(0, "VLean");
        let n_acc = off_input.str_name(n_vlean, "Accepted");
        let n_sound = off_input.str_name(n_vlean, "sound");

        let b0 = off_input.append_node(Node::Bound(0));
        let b1 = off_input.append_node(Node::Bound(1));
        let b2 = off_input.append_node(Node::Bound(2));
        let acc_ty_2 = off_input.append_node(Node::Pi(prop, prop));
        let acc_ty_1 = off_input.append_node(Node::Pi(e_string_2, acc_ty_2));
        let acc_ty = off_input.append_node(Node::Pi(e_string_1, acc_ty_1));
        let acc_val_2 = off_input.append_node(Node::Lam(prop, b0));
        let acc_val_1 = off_input.append_node(Node::Lam(e_string_2, acc_val_2));
        let acc_val = off_input.append_node(Node::Lam(e_string_1, acc_val_1));
        off_input
            .declare(Declaration::Opaque {
                signature: Signature { name: n_acc, params: vec![], ty: acc_ty },
                value: acc_val,
                unsafe_: false,
            })
            .unwrap();
        let e_acc = off_input.append_node(Node::Const(n_acc, universe_args(&[])));
        let a1 = off_input.append_node(Node::App(e_acc, b2));
        let a2 = off_input.append_node(Node::App(a1, b1));
        let a3 = off_input.append_node(Node::App(a2, b0));
        let s4 = off_input.append_node(Node::Pi(a3, b1));
        let s3 = off_input.append_node(Node::Pi(prop, s4));
        let s2 = off_input.append_node(Node::Pi(e_string_2, s3));
        let sound_ty = off_input.append_node(Node::Pi(e_string_1, s2));
        let err = off_input
            .declare(Declaration::Axiom {
                signature: Signature { name: n_sound, params: vec![], ty: sound_ty },
                unsafe_: false,
            })
            .unwrap_err();
        assert!(err.to_string().contains("VLean.sound"), "unexpected OFF error: {err}");
    }

    // In ON mode on `vlean-sample.ndjson`, build `VLean.Core`, a compound statement `d.ty`, an
    // unshared copy `p_expr != d.ty`, unshared `VLean.sound`/`True.intro` handles, and unshared
    // permission `let` types & values with `append_node`; verify identical `(address, info, mask)`
    // to the `Input::node` path, plus refusal on loose let bvar and mismatched `p_expr`.
    let path = vlean_sample_export_path();
    let file = std::fs::File::open(&path).unwrap();
    let len = file.metadata().unwrap().len();
    let mut input = Input::new_default(NonZeroUsize::new(4).unwrap());
    input.read(std::io::BufReader::new(file), Some(len)).unwrap();
    input.flush().unwrap();

    // Install minimal String/Char literal support matching `classical_certificate_lets_and_hand_attacks`.
    let prop = input.append_node(Node::Sort(0));
    let one = input.level(crate::term::Univ::Succ(0));
    let type0 = input.append_node(Node::Sort(one));
    let b0 = input.append_node(Node::Bound(0));
    let n_nat = input.env.name("Nat");
    let n_nat_zero = input.env.name("Nat.zero");
    let n_list = input.env.name("List");
    let e_nat = input.append_node(Node::Const(n_nat, universe_args(&[])));
    let e_nat_zero = input.append_node(Node::Const(n_nat_zero, universe_args(&[])));
    let n_string = input.str_name(0, "String");
    let n_char = input.str_name(0, "Char");
    let n_char_of_nat = input.str_name(n_char, "ofNat");
    let n_string_of_list = input.str_name(n_string, "ofList");
    for name in [n_string, n_char] {
        input
            .declare(Declaration::Definition {
                signature: Signature { name, params: vec![], ty: type0 },
                value: e_nat,
                hints: Hints::Abbrev,
                safety: Safety::Safe,
            })
            .unwrap();
    }
    let e_char = input.append_node(Node::Const(n_char, universe_args(&[])));
    let e_string = input.append_node(Node::Const(n_string, universe_args(&[])));
    let char_of_nat_ty = input.append_node(Node::Pi(e_nat, e_char));
    let char_of_nat_val = input.append_node(Node::Lam(e_nat, b0));
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_char_of_nat, params: vec![], ty: char_of_nat_ty },
            value: char_of_nat_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();
    let e_list0 = input.append_node(Node::Const(n_list, universe_args(&[0])));
    let list_char = input.append_node(Node::App(e_list0, e_char));
    let sol_ty = input.append_node(Node::Pi(list_char, e_string));
    let sol_val = input.append_node(Node::Lam(list_char, e_nat_zero));
    input
        .declare(Declaration::Definition {
            signature: Signature { name: n_string_of_list, params: vec![], ty: sol_ty },
            value: sol_val,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        })
        .unwrap();

    // Install `VLean.Accepted` and `VLean.sound` using unshared `append_node` handles.
    let n_vlean = input.str_name(0, "VLean");
    let n_acc = input.str_name(n_vlean, "Accepted");
    let n_sound = input.str_name(n_vlean, "sound");
    let b1 = input.append_node(Node::Bound(1));
    let b2 = input.append_node(Node::Bound(2));
    let e_string_a = input.append_node(Node::Const(n_string, universe_args(&[])));
    let e_string_b = input.append_node(Node::Const(n_string, universe_args(&[])));
    assert_ne!(e_string_a, e_string_b);
    let acc_ty_2 = input.append_node(Node::Pi(prop, prop));
    let acc_ty_1 = input.append_node(Node::Pi(e_string_b, acc_ty_2));
    let acc_ty = input.append_node(Node::Pi(e_string_a, acc_ty_1));
    let acc_val_2 = input.append_node(Node::Lam(prop, b0));
    let acc_val_1 = input.append_node(Node::Lam(e_string_b, acc_val_2));
    let acc_val = input.append_node(Node::Lam(e_string_a, acc_val_1));
    input
        .declare(Declaration::Opaque {
            signature: Signature { name: n_acc, params: vec![], ty: acc_ty },
            value: acc_val,
            unsafe_: false,
        })
        .unwrap();
    let e_acc = input.append_node(Node::Const(n_acc, universe_args(&[])));
    let a1 = input.append_node(Node::App(e_acc, b2));
    let a2 = input.append_node(Node::App(a1, b1));
    let a3 = input.append_node(Node::App(a2, b0));
    let s4 = input.append_node(Node::Pi(a3, b1));
    let s3 = input.append_node(Node::Pi(prop, s4));
    let s2 = input.append_node(Node::Pi(e_string_b, s3));
    let sound_ty = input.append_node(Node::Pi(e_string_a, s2));
    input
        .declare(Declaration::Axiom {
            signature: Signature { name: n_sound, params: vec![], ty: sound_ty },
            unsafe_: false,
        })
        .unwrap();
    input.flush().unwrap();

    // Build two structurally identical `And True True` types: one via `node`, one via `append_node`
    // with distinct handles for every `And` and `True` occurrence.
    let n_and = input.env.name("And");
    let n_true = input.env.name("True");
    let n_ti = input.env.name("True.intro");
    let ty_dedup = {
        let e_and = input.node(Node::Const(n_and, universe_args(&[])));
        let e_t = input.node(Node::Const(n_true, universe_args(&[])));
        let a1 = input.node(Node::App(e_and, e_t));
        input.node(Node::App(a1, e_t))
    };
    let ty_unshared = {
        let e_and = input.append_node(Node::Const(n_and, universe_args(&[])));
        let e_t1 = input.append_node(Node::Const(n_true, universe_args(&[])));
        let e_t2 = input.append_node(Node::Const(n_true, universe_args(&[])));
        assert_ne!(e_t1, e_t2);
        let a1 = input.append_node(Node::App(e_and, e_t1));
        input.append_node(Node::App(a1, e_t2))
    };
    let p_expr_unshared = {
        let e_and = input.append_node(Node::Const(n_and, universe_args(&[])));
        let e_t1 = input.append_node(Node::Const(n_true, universe_args(&[])));
        let e_t2 = input.append_node(Node::Const(n_true, universe_args(&[])));
        let a1 = input.append_node(Node::App(e_and, e_t1));
        input.append_node(Node::App(a1, e_t2))
    };
    assert_ne!(ty_dedup, ty_unshared);
    assert_ne!(ty_unshared, p_expr_unshared);

    // Build unshared propext permission let (`append_node`) and unshared `VLean.sound` spine.
    let n_iff = input.env.name("Iff");
    let n_eq = input.env.name("Eq");
    let n_propext = input.env.name("propext");
    let e_iff = input.append_node(Node::Const(n_iff, universe_args(&[])));
    let e_eq1 = input.append_node(Node::Const(n_eq, universe_args(&[one])));
    let prop_2 = input.append_node(Node::Sort(0));
    assert_ne!(prop, prop_2);
    let iff_ab = {
        let x = input.append_node(Node::App(e_iff, b1));
        input.append_node(Node::App(x, b0))
    };
    let eq_prop_ab = {
        let x = input.append_node(Node::App(e_eq1, prop_2));
        let y = input.append_node(Node::App(x, b2));
        input.append_node(Node::App(y, b1))
    };
    let ty_propext_unshared = {
        let r2 = input.append_node(Node::Pi(iff_ab, eq_prop_ab));
        let r1 = input.append_node(Node::Pi(prop_2, r2));
        input.append_node(Node::Pi(prop, r1))
    };
    let val_propext_unshared = input.append_node(Node::Const(n_propext, universe_args(&[])));

    let make_unshared_spine = |inp: &mut Input, cname: &str, p_e: crate::term::Expr| {
        let head = inp.append_node(Node::Const(n_sound, universe_args(&[])));
        let name_lit = inp.append_node(Node::Str(Arc::new(cname.to_owned())));
        let claim_lit = inp.append_node(Node::Str(Arc::new("append-claim".to_owned())));
        let ev = inp.append_node(Node::Const(n_ti, universe_args(&[])));
        let f1 = inp.append_node(Node::App(head, name_lit));
        let f2 = inp.append_node(Node::App(f1, claim_lit));
        let f3 = inp.append_node(Node::App(f2, p_e));
        inp.append_node(Node::App(f3, ev))
    };

    let seen = Arc::new(Mutex::new(Vec::<(Digest, Digest, u8)>::new()));
    let seen_c = Arc::clone(&seen);
    let calls = Arc::new(AtomicUsize::new(0));
    let calls_c = Arc::clone(&calls);
    let _hook = verifier::test_hook::install(move |addr, info, mask, _| {
        calls_c.fetch_add(1, Ordering::SeqCst);
        seen_c.lock().unwrap().push((addr, info, mask));
        VerifyVerdict::Accepted
    });

    // 1. Deduplicated (`Input::node`) certificate with `propext` let.
    let (ty_propext_dedup, val_propext_dedup, _, _, _, _) = build_classical_axiom_lets(&mut input);
    assert_ne!(ty_propext_dedup, ty_propext_unshared);
    assert_ne!(val_propext_dedup, val_propext_unshared);
    let cp = input.checkpoint().unwrap();
    let spine_dedup = build_cert_spine(&mut input, "appendCert", "append-claim", ty_dedup);
    let val_dedup = input.node(Node::Let(ty_propext_dedup, val_propext_dedup, spine_dedup));
    let n_t1 = input.str_name(0, "appendCertDedup");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_t1, params: vec![], ty: ty_dedup },
            value: val_dedup,
        })
        .unwrap();
    input.flush().unwrap();
    input.rollback(cp).unwrap();

    // 2. Unshared (`Input::append_node`) certificate with `ty_unshared != p_expr_unshared`.
    let cp = input.checkpoint().unwrap();
    let spine_unshared = make_unshared_spine(&mut input, "appendCert", p_expr_unshared);
    let val_unshared =
        input.append_node(Node::Let(ty_propext_unshared, val_propext_unshared, spine_unshared));
    let n_t2 = input.str_name(0, "appendCertUnshared");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_t2, params: vec![], ty: ty_unshared },
            value: val_unshared,
        })
        .unwrap();
    input.flush().unwrap();
    input.rollback(cp).unwrap();

    let recorded = seen.lock().unwrap().clone();
    assert_eq!(recorded.len(), 2);
    assert_eq!(recorded[0], recorded[1], "append_node and node must yield identical (addr, info, mask)");
    assert_eq!(recorded[0].2, pins::AXIOM_PROPEXT);

    // 3. Unshared `append_node` certificate with loose let-bound variable (`b0`) is still refused.
    let cp = input.checkpoint().unwrap();
    let loose_spine = make_unshared_spine(&mut input, "appendCert", b0);
    let loose_val =
        input.append_node(Node::Let(ty_propext_unshared, val_propext_unshared, loose_spine));
    let n_t3 = input.str_name(0, "appendCertLoose");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_t3, params: vec![], ty: ty_unshared },
            value: loose_val,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    input.rollback(cp).unwrap();

    // 4. Unshared `append_node` certificate with mismatched `p_expr` (`True` vs `And True True`) is refused.
    let cp = input.checkpoint().unwrap();
    let e_true_unshared = input.append_node(Node::Const(n_true, universe_args(&[])));
    let mismatch_spine = make_unshared_spine(&mut input, "appendCert", e_true_unshared);
    let n_t4 = input.str_name(0, "appendCertMismatch");
    input
        .declare(Declaration::Theorem {
            signature: Signature { name: n_t4, params: vec![], ty: ty_unshared },
            value: mismatch_spine,
        })
        .unwrap();
    let err = input.flush().unwrap_err();
    assert_eq!(err.vlean_refusal().unwrap().reason, RefusalReason::InvalidCertificate);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    input.rollback(cp).unwrap();
}
