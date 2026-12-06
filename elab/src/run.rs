//! The corpus driver: elaborate each declaration of the term-elab corpus, write its result, and check it with the
//! gate (`crate::gate`). With `LEAP_RUN_FROM` set (by the gate's restart), it goes on from that corpus line, appending
//! to the results.
use crate::core::Core;
use crate::elab::Elab;
use crate::elab::decl::{AuxKind, DeclKind};
use crate::meta::Ex;
use crate::name::Name;
use crate::syntax;
use serde_json::{Value, json};
use std::io::{BufRead, Write};

pub struct Options {
    pub only: Option<Vec<usize>>,
    pub verbose: bool,
    /// Whether each declaration sees its module's environment (`Meta::enter_module`) rather than the snapshot's.
    pub module_env: bool,
}

pub fn run(e: &mut Elab<crate::meta::Meta>, corpus: &str, export: &str, out_dir: &str, opts: &Options) {
    std::fs::create_dir_all(out_dir).expect("out dir");
    let from: usize = std::env::var("LEAP_RUN_FROM").ok().map_or(0, |v| v.parse().expect("LEAP_RUN_FROM"));
    let mut gated = crate::gate::Gate::new(std::path::Path::new(export), std::path::Path::new(&format!("{out_dir}/gate.jsonl")), from > 0);
    crate::elab::lean_meta::preload::<crate::meta::Meta>();
    let lines: Vec<String> = std::io::BufReader::new(std::fs::File::open(corpus).expect("corpus")).lines().map(|l| l.unwrap()).collect();
    let results = format!("{out_dir}/elab.jsonl");
    let file = if from > 0 { std::fs::OpenOptions::new().append(true).open(&results) } else { std::fs::File::create(&results) };
    let mut res = std::io::BufWriter::new(file.expect("elab.jsonl"));
    let mut total_instr = 0u64;
    let mut ok = 0;
    let mut n = 0;
    let profiling = std::env::var_os("LEAP_PROFILE_BUILD").is_some();
    for (i, line) in lines.iter().enumerate() {
        if i < from || opts.only.as_ref().is_some_and(|only| !only.contains(&i)) {
            continue;
        }
        n += 1;
        // Syntax trees nest deeper than serde_json's default limit.
        let v: Value = crate::json::from_str_deep(line).unwrap();
        let target = syntax::name_of_json(&mut e.m.st().names, &v["name"]);
        let module = crate::info::name(&mut e.m.st().names, &Value::Array(
            v["module"].as_str().unwrap().split('.').map(|s| Value::String(s.into())).collect(),
        ));
        let preamble: Vec<syntax::Syntax> = v["preamble"].as_array().unwrap().iter().map(|p| syntax::of_json(&mut e.m.st().names, p)).collect();
        let decl = syntax::of_json(&mut e.m.st().names, &v["decl"]);
        let decl = strip_attributes(&decl);
        crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
        e.reset();
        // Each declaration is a command of the replay: its own heartbeat budget.
        e.m.begin_heartbeats();
        crate::stack::take_exceeded();
        if opts.module_env && e.module != module {
            e.m.enter_module(module);
            let (view, order) = (e.m.module_view(), e.m.module_import_order());
            crate::elab::lean_meta::enter_module(e, &view, &order);
            // Theorems made of constants under one module's entries.
            e.simp_const_thms.clear();
        }
        e.module = module;
        if crate::tactic_dump::enabled() {
            let source=std::path::Path::new(out_dir).parent().unwrap().join("syntax.txt");
            crate::elab::lean_meta::diagnostic_file(e,source.to_str().unwrap(),&std::fs::read_to_string(&source).unwrap()).expect("corpus source context");
        }
        let mut hidden = vec![target];
        if let Some(aux) = v["aux"].as_array() {
            hidden.extend(aux.iter().map(|a| syntax::name_of_json(&mut e.m.st().names, a)));
        }
        e.m.set_hidden(&hidden);
        // The instances the module declares from the declaration's position on, which the corpus replay hides from
        // instance search (`laterInstances`).
        e.m.hidden_instances = v["laterInstances"].as_array().expect("laterInstances").iter().map(|n| syntax::name_of_json(&mut e.m.st().names, n)).collect();
        e.decl_name = target;
        e.aux_name_base = target;
        e.aux_name_idx = 1;
        // Lean's `elabMutualDef`: a private declaration is elaborated outside the exporting context.
        e.set_exporting(e.m.st_ref().names.display(e.m.st_ref().names.root(target)) != "_private");
        e.module_file = v["moduleFile"].as_bool().unwrap_or(false);
        e.module_matchers.clear();
        e.module_matchers.extend(v["matchers"].as_array().into_iter().flatten()
            .map(|m| syntax::name_of_json(&mut e.m.st().names, m).into()));
        // The replay this line is checked against imports the module, whose `mkAuxLemma` cache is not in its
        // `.olean`: the declaration starts from an empty cache.
        e.module_aux_lemmas.clear();
        e.m.qlog_start(i);
        if opts.module_env { e.m.inst_trie.prepare_reads(); }
        // The preamble is elaborated before the count starts, as stock's replay elaborates it before reading its
        // counter (`TermElab.replayOne`).
        let pre = e.process_preamble(&preamble);
        if pre.is_ok() {
            e.scope.sync(&mut e.m);
        }
        // Stock's replay imports the module before reading its counter: the module's Lean environment, with its
        // imported realization context (`finalizeImport`), is made before the count starts.
        if pre.is_ok() { crate::elab::lean_meta::prepare_environment(e); }
        if profiling { profile_declaration(i, true); }
        let i0 = crate::instr::count();
        let r = pre.and_then(|vars| {
            if v["predefDev"].as_bool() == Some(true) {
                e.predef_dev(&hidden)
            } else {
                // Outside the header and body, on the command's name generator, as a file build elaborates it.
                e.command_aux_name_idx = 1;
                e.replay_declaration(&decl, &vars)
            }
        });
        // Errors Lean code logged while the declaration elaborated fail it, as a command whose log has errors fails;
        // they are the declaration's whether or not it failed otherwise (an abort's message is made of them).
        let r = match r {
            Err(ex) if ex.is_abort() || ex.is_abort_term() || ex.is_abort_tactic() => Err(ex),
            r => match (r, e.command_logged_errors()) {
                (Ok(_), errs) if !errs.is_empty() => Err(Ex::error(errs.join("\n"))),
                (r, _) => r,
            },
        };
        let i1 = crate::instr::count();
        if profiling { profile_declaration(i, false); }
        let instr = i1 - i0;
        total_instr += instr;
        let tname = e.m.st().names.display(target);
        let block = |error: Option<String>, steps: Vec<crate::gate::Step>| crate::gate::Block { index: i, target, aux: &hidden[1..], error, steps };
        match r {
            Ok(mut d) => {
                ok += 1;
                d.ty = e.m.st().strip_mdata(d.ty);
                d.value = e.m.st().strip_mdata(d.value);
                if crate::tactic_dump::enabled() {
                    crate::tactic_dump::terms(e);
                    let mut cs:Vec<_>=e.aux_decls.iter().map(|a|crate::gate::decl(a.name,&a.lparams,a.ty,a.value,match a.kind {
                        AuxKind::Thm | AuxKind::ExposedThm=>crate::gate::Part::Thm,
                        AuxKind::Def(_)=>crate::gate::Part::Def, AuxKind::Opaque=>crate::gate::Part::Opaque, AuxKind::Axiom=>crate::gate::Part::Axiom,
                    })).collect();
                    cs.push(crate::gate::decl(target,&d.lparams,d.ty,d.value,match d.kind {
                        DeclKind::Theorem=>crate::gate::Part::Thm,DeclKind::Opaque=>crate::gate::Part::Opaque,_=>crate::gate::Part::Def,
                    }));
                    let bytes=crate::build::write::Writer::module(&e.m.st,&cs.iter().collect::<Vec<_>>(),&e.m.env.structural);
                    std::fs::write(format!("{out_dir}/command.bin"),bytes).expect("corpus diagnostic terms");
                }
                let gate = e.m.st().names.of("leap.gate");
                let me = e.m.st().names.str(gate, &format!("d{i}"));
                let mut aux = e.aux_decls.take();
                for a in aux.iter_mut() {
                    a.ty = e.m.st().strip_mdata(a.ty);
                    a.value = e.m.st().strip_mdata(a.value);
                }
                use crate::gate::{Part, Step, decl};
                let mut steps = Vec::new();
                // Each auxiliary declaration under its gate name; the later parts mention it by its gate name, and the
                // target by its own once it is declared.
                let aux_steps = |e: &mut Elab<crate::meta::Meta>, steps: &mut Vec<Step>, k: usize| {
                    let a = &aux[k];
                    let an = e.m.st().names.str(me, &format!("aux{k}"));
                    steps.push(Step::Part("aux", Some(a.name)));
                    let kind = match a.kind {
                        AuxKind::Thm | AuxKind::ExposedThm => Part::Thm,
                        AuxKind::Def(_) => Part::Def,
                        AuxKind::Opaque => Part::Opaque,
                        AuxKind::Axiom => Part::Axiom,
                    };
                    steps.push(Step::Decl(decl(an, &a.lparams, a.ty, a.value, kind)));
                    steps.push(Step::Rename(a.name, an));
                };
                for k in 0..d.aux_before {
                    aux_steps(e, &mut steps, k);
                }
                steps.push(Step::Part("decl", None));
                let kind = match d.kind {
                    DeclKind::Theorem => Part::Thm,
                    DeclKind::Opaque => Part::Opaque,
                    _ => Part::Def,
                };
                steps.push(Step::Decl(decl(me, &d.lparams, d.ty, d.value, kind)));
                steps.push(Step::Rename(target, me));
                for k in d.aux_before..aux.len() {
                    aux_steps(e, &mut steps, k);
                }
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": true, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                gated.check(&e.m.st, &e.m.env, &block(None, steps));
                if opts.verbose {
                    eprintln!("[{i}] ok {tname} ({} M) : {}", instr / 1_000_000, crate::pp::pp(&e.m, d.ty, 40));
                }
            }
            Err(x) => {
                crate::tactic_dump::terms(e);
                let msg = if crate::stack::take_exceeded() { "declined: recursion depth".to_string() } else { e.failure_text(x) };
                let core = crate::elab::lean_meta::core_tactics_json(&crate::elab::lean_meta::take_core_tactics::<crate::meta::Meta>());
                let r = json!({"index": i, "name": tname, "ok": false, "error": msg, "instructions": instr, "coreTactics": core});
                writeln!(res, "{r}").unwrap();
                res.flush().unwrap();
                gated.check(&e.m.st, &e.m.env, &block(Some(msg.clone()), Vec::new()));
                if opts.verbose {
                    eprintln!("[{i}] FAIL {tname}: {}", msg.chars().take(300).collect::<String>());
                }
            }
        }
        if crate::tactic_dump::enabled() {
            let messages=e.take_module_messages();
            let module=e.m.st_ref().names.display(module);
            std::fs::write(format!("{out_dir}/{module}.messages"),messages.join("\n")).expect("corpus messages");
        }
    }
    crate::elab::lean_meta::end_declaration::<crate::meta::Meta>();
    crate::elab::lean_meta::finish_run::<crate::meta::Meta>();
    e.m.qlog_finish();
    res.flush().unwrap();
    eprintln!("elaborated {ok} of {n}; {:.3} G instructions", total_instr as f64 / 1e9);
}

fn profile_declaration(index: usize, entering: bool) {
    let mut clock = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    assert_eq!(unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut clock) }, 0);
    eprintln!("declaration profile: {}.{:09} {} {index}", clock.tv_sec, clock.tv_nsec, if entering { "begin" } else { "end" });
}

/// A name as the JSON array of its components, as the corpus writes names.
pub fn name_json(names: &crate::name::Names, n: Name) -> Value {
    let mut parts = Vec::new();
    let mut cur = n;
    while cur != Name::ANON {
        parts.push(match names.part(cur) {
            crate::name::Part::Str(s) => Value::String(names.sym_str(s).to_string()),
            crate::name::Part::Num(k) => json!(k),
        });
        cur = names.prefix(cur);
    }
    parts.reverse();
    Value::Array(parts)
}

/// The declaration as the replay elaborates it (`TermElab.stripForReplay`): without attributes.
fn strip_attributes(d: &syntax::Syntax) -> syntax::Syntax {
    if d.nargs() < 2 || d.arg(0).nargs() < 2 {
        return d.clone();
    }
    let mut mods = d.arg(0).args().to_vec();
    mods[1] = syntax::Syntax::node(crate::name::Name::ANON, vec![]);
    let mut args = d.args().to_vec();
    args[0] = syntax::Syntax::node(d.arg(0).kind(), mods);
    syntax::Syntax::node(d.kind(), args)
}
