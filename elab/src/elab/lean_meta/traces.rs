//! Native trace sites keep Lean's contextual messages until the enclosing command logs them.
use super::*;
use crate::expr::{BI, Expr};
use crate::name::Name;
use crate::syntax::Syntax;

pub(super) fn begin_profile<C: Core>(rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<()> {
    let f = super::fun(rt, "Leap.beginFrontendProfile");
    let opts = env::State(options::header(rt)?);
    let result = rt.call_borrowing(f, &[opts.0 as u64, bx(0) as u64])?;
    env::est_value(rt, result as O, "start the frontend profile").map(dec)
}

pub(crate) fn finish_profile<C: Core>(elab: &mut Elab<C>, name: &str) -> Result<(), String> {
    let Some(mut meta) = Meta::enter(elab) else { return Ok(()) };
    let rt = &mut meta.rt;
    // The server prints its URL before waiting for a request.
    let console = std::mem::replace(&mut rt.host.console_to_process, true);
    let result = (|| {
        let opts = env::State(options::caller(rt)?.into_raw());
        let name = env::State(mk_string(name));
        let f = super::fun(rt, "Leap.finishFrontendProfile");
        let result = rt.call_borrowing(f, &[name.0 as u64, opts.0 as u64, bx(0) as u64])?;
        env::est_value(rt, result as O, "export the frontend profile").map(dec)
    })();
    rt.host.console_to_process = console;
    drop(meta);
    result.map_err(|Trap(message)| message)
}

#[derive(Default)]
pub(in crate::elab) struct Traces(Option<Box<Captured>>);

/// The `TraceElem`s of the array `traces` (borrowed) a Lean run added, the current command's.
pub(super) fn retain_frame_traces<C: Core>(rt: &mut Rt<MetaHost<C>>, traces: O) -> lean_rt::interp::R<()> {
    let n = unsafe { array_size(traces) };
    if n == 0 { return Ok(()); }
    let mut captured = rt.elab().traces.0.take().unwrap_or_default();
    let mut result = Ok(());
    for i in 0..n {
        let t = unsafe { array_get(traces, i) };
        match captured.objects.copy(rt, unsafe { Ref::from_raw(t) }) {
            Ok(copy) => captured.entries.push(env::State(copy.into_raw())),
            Err(e) => { result = Err(e); break; }
        }
    }
    rt.elab().traces.0 = Some(captured);
    result
}

/// Traces from a declaration elaborator belong to the calling command's trace state.
pub(super) fn with_command_traces<C: Core, T>(
    rt: &mut Rt<MetaHost<C>>, state: O, f: impl FnOnce(&mut Rt<MetaHost<C>>) -> T,
) -> lean_rt::interp::R<T> {
    let outer = std::mem::take(&mut rt.elab().traces);
    let outer_floor = std::mem::replace(&mut rt.elab().trace_floor, 0);
    let result = f(rt);
    rt.elab().trace_floor = outer_floor;
    if let Some(traces) = std::mem::replace(&mut rt.elab().traces, outer).0 {
        if !traces.entries.is_empty() {
            let entries = env::State(lean_rt::prims::array::mk_array(
                &traces.entries.into_iter().map(env::State::into_object).collect::<Vec<_>>(),
            ));
            let state = unsafe { cell_val(state) };
            let append = fun(rt, "Leap.appendNativeCommandTraces");
            let out = rt.call_borrowing(append, &[unsafe { *state } as u64, entries.0 as u64])?;
            dec(unsafe { std::ptr::replace(state, out as O) });
        }
    }
    Ok(result)
}

#[derive(Default)]
struct Captured {
    entries: Vec<env::State>,
    objects: handles::Objects,
}

pub(in crate::elab) enum Field {
    Term(Syntax),
    Proj(Syntax, Name, Name),
    Source(Expr),
    Nested(Syntax, Vec<Expr>),
}

pub(in crate::elab) enum Node {
    Instance(Name, bool),
    Finalize,
    Field(Name, Expr),
    Defaults(Vec<(Name, bool)>),
}

pub(in crate::elab) trait TraceValue {
    fn expr(&self) -> Option<Expr>;
}
impl TraceValue for Expr { fn expr(&self) -> Option<Expr> { Some(*self) } }
impl TraceValue for () { fn expr(&self) -> Option<Expr> { None } }

pub(in crate::elab) struct TraceNode {
    class: &'static str,
    children: Vec<env::State>,
    value: Option<Expr>,
    failed: bool,
    start: u64,
    stop: u64,
}

impl TraceNode {
    /// Emit the parent in the current local context after collecting its children. Supply the
    /// returned expression for Lean's expression-specific `ExceptToTraceResult` instance.
    pub(in crate::elab) fn emit<C: Core>(mut self, el: &mut Elab<C>, parts: &[Part<'_>], value: Option<Expr>) -> crate::meta::R<()> {
        self.value = value;
        el.capture(self.class, parts, Some(self))
    }
}

pub(in crate::elab) enum Part<'a> {
    Text(&'a str),
    Name(Name),
    ConstName(Name),
    Names(&'a [Name]),
    Indent(Expr),
    Syntax(&'a Syntax),
    Binder(BI),
    Defaults(Vec<(Name, bool, Expr)>),
    Expr(Expr),
    Nest(Expr),
    InlineTrailing(Expr),
    View(&'a Syntax, Vec<Expr>),
    Expanded(Vec<(Name, Field)>),
    Values(&'a rustc_hash::FxHashMap<Name, Expr>),
    Default(Expr, &'a [Name]),
    Exception(&'a crate::meta::Ex),
    Syntaxes(&'a [Syntax]),
    Goal(u32),
}

impl Part<'_> {
    fn object<C: Core>(&self, rt: &mut Rt<MetaHost<C>>) -> lean_rt::interp::R<O> {
        let host = &mut rt.host;
        let arr = lean_rt::prims::array::mk_array;
        let (tag, field) = match *self {
            Self::Text(s) => (0, mk_string(s)),
            Self::Name(n) => (1, syntax::lean_name(host, n)),
            Self::ConstName(n) => (2, syntax::lean_name(host, n)),
            Self::Names(ns) => (3, arr(&ns.iter().map(|&n| syntax::lean_name(host, n)).collect::<Vec<_>>())),
            Self::Indent(e) => (4, handles::expr(host, e).into_raw()),
            Self::Syntax(s) => (5, syntax::to_lean(host, s)),
            Self::Binder(bi) => {
                let o = unsafe { alloc_ctor(6, 0, 1) };
                unsafe { *ctor_scalar(o, 0, 0) = bi as u8; }
                return Ok(o);
            }
            Self::Defaults(ref ds) => {
                let ds = ds.iter().map(|&(n, tactic, e)| {
                    let value = syntax::mk(u8::from(tactic), &[handles::expr(host, e).into_raw()]);
                    syntax::mk(0, &[syntax::lean_name(host, n), value])
                }).collect::<Vec<_>>();
                (7, arr(&ds))
            }
            Self::Expr(e) => (8, handles::expr(host, e).into_raw()),
            Self::Nest(e) => (9, handles::expr(host, e).into_raw()),
            Self::InlineTrailing(e) => (10, handles::expr(host, e).into_raw()),
            Self::View(stx, ref sources) => {
                let sources = arr(&sources.iter().map(|e| handles::expr(host, *e).into_raw()).collect::<Vec<_>>());
                return Ok(syntax::mk(11, &[syntax::to_lean(host, stx), sources]));
            }
            Self::Expanded(ref fields) => {
                let fs = fields.iter().map(|(name, field)| {
                    let v = match field {
                        Field::Term(stx) => syntax::mk(0, &[syntax::to_lean(host, stx)]),
                        Field::Proj(stx, parent, field) => syntax::mk(1, &[syntax::to_lean(host, stx), syntax::lean_name(host, *parent), syntax::lean_name(host, *field)]),
                        Field::Source(e) => syntax::mk(2, &[handles::expr(host, *e).into_raw()]),
                        Field::Nested(stx, es) => {
                            let es = arr(&es.iter().map(|e| handles::expr(host, *e).into_raw()).collect::<Vec<_>>());
                            syntax::mk(3, &[syntax::to_lean(host, stx), es])
                        }
                    };
                    syntax::mk(0, &[syntax::lean_name(host, *name), v])
                }).collect::<Vec<_>>();
                (12, arr(&fs))
            }
            Self::Values(values) => (13, arr(&values.iter().map(|(&n, &e)| syntax::mk(0, &[syntax::lean_name(host, n), handles::expr(host, e).into_raw()])).collect::<Vec<_>>())),
            Self::Default(e, deps) => {
                let ns = arr(&deps.iter().map(|n| syntax::lean_name(host, *n)).collect::<Vec<_>>());
                return Ok(syntax::mk(14, &[handles::expr(host, e).into_raw(), ns]));
            }
            Self::Exception(e) => {
                let except = env::State(boundary::ex_error(rt, e.clone())? as O);
                let ex = unsafe { ctor_get(except.0, 0) };
                inc(ex);
                (15, ex)
            }
            Self::Syntaxes(ss) => (16, arr(&ss.iter().map(|s| syntax::to_lean(host, s)).collect::<Vec<_>>())),
            Self::Goal(g) => {
                let mvar = rt.elab().m.st().mvar(g);
                (17, handles::expr(&mut rt.host, mvar).into_raw())
            }
        };
        Ok(syntax::mk(tag, &[field]))
    }
}

fn meta_entry<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: &Syntax, event: crate::meta::trace::Event,
) -> lean_rt::interp::R<env::State> {
    event.message.bind(rt, reference)?;
    let data = event.message.data(rt)?;
    let children = event.children.into_iter().map(|child| meta_entry(rt, reference, child))
        .collect::<lean_rt::interp::R<Vec<_>>>()?;
    let children = env::State(lean_rt::prims::array::mk_array(&children.into_iter().map(env::State::into_object).collect::<Vec<_>>()));
    let class = env::State(mk_name(event.class.name()));
    let reference = env::State(syntax::to_lean(&mut rt.host, reference));
    let start = env::State(lean_rt::prims::num::mk_nat_u64(event.start));
    let stop = env::State(lean_rt::prims::num::mk_nat_u64(event.stop));
    let f = fun(rt, "Leap.nativeMetaTrace");
    let entry = rt.call_borrowing(f, &[
        reference.0 as u64, class.0 as u64, data.0 as u64, bx(event.outcome as usize) as u64,
        start.0 as u64, stop.0 as u64, u64::from(event.heartbeats), children.0 as u64,
    ])?;
    let entry = env::State(entry as O);
    env::retain_value(rt, entry.ref_handle()).map(|value| env::State(value.into_raw()))
}

pub(super) fn emit_meta<C: Core>(
    rt: &mut Rt<MetaHost<C>>, reference: &Syntax, events: Vec<crate::meta::trace::Event>,
) -> lean_rt::interp::R<()> {
    if events.is_empty() { return Ok(()); }
    let entries = events.into_iter().map(|event| meta_entry(rt, reference, event))
        .collect::<lean_rt::interp::R<Vec<_>>>()?;
    if let Some(messages::Caller::Core(cell)) = rt.host.message_scope {
        let entries = env::State(lean_rt::prims::array::mk_array(&entries.into_iter().map(env::State::into_object).collect::<Vec<_>>()));
        let f = fun(rt, "Leap.appendNativeMetaTraces");
        let state = unsafe { *cell_val(cell) };
        let updated = rt.call_borrowing(f, &[state as u64, entries.0 as u64])? as O;
        unsafe { *cell_val(cell) = updated; }
        dec(state);
    } else {
        let captured = rt.elab().traces.0.get_or_insert_with(Default::default);
        captured.entries.extend(entries);
    }
    Ok(())
}

impl<C: Core> Elab<C> {
    pub(in crate::elab) fn trace_enabled(&mut self, class: &str) -> crate::meta::R<bool> {
        let name = self.m.n(class);
        let Some(mut meta) = Meta::enter(self) else { return Ok(false) };
        let rt = &mut meta.rt;
        let result = (|| {
            let opts = env::State(options::caller(rt)?.into_raw());
            let name = env::State(syntax::lean_name(&mut rt.host, name));
            let f = fun(rt, "Leap.nativeTraceEnabled");
            let result = rt.call_borrowing(f, &[opts.0 as u64, name.0 as u64, bx(0) as u64])?;
            let value = env::State(env::est_value(rt, result as O, "read trace option")?);
            Ok(unbx(value.0) != 0)
        })();
        drop(meta);
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(in crate::elab) fn retain_meta_traces(&mut self) -> crate::meta::R<()> {
        let events = self.m.take_meta_traces();
        if events.is_empty() { return Ok(()); }
        let reference = self.get_ref().clone();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tracing requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = emit_meta(rt, &reference, events);
        drop(meta);
        result.map_err(|Trap(s)| crate::meta::Ex::error(s))
    }

    pub(in crate::elab) fn structure_trace(&mut self, parts: &[Part<'_>]) -> crate::meta::R<()> {
        if !self.m.opts().trace_structure { return Ok(()); }
        self.capture_trace("Elab.structure", parts)
    }

    pub(in crate::elab) fn capture_trace(&mut self, class: &str, parts: &[Part<'_>]) -> crate::meta::R<()> {
        self.capture(class, parts, None)
    }

    pub(in crate::elab) fn inst_trace(&mut self, parts: &[Part<'_>]) -> crate::meta::R<()> {
        if !self.m.opts().trace_struct_inst { return Ok(()); }
        self.capture_trace("Elab.structInst", parts)
    }

    pub(in crate::elab) fn with_trace_node<T>(
        &mut self, class: &'static str, enabled: bool,
        body: impl FnOnce(&mut Self) -> crate::meta::R<T>,
        message: impl FnOnce(&mut Self, TraceNode, &crate::meta::R<T>) -> crate::meta::R<()>,
    ) -> crate::meta::R<T> {
        let opts = *self.m.opts();
        if !enabled && !opts.trace_profiler { return body(self); }
        let measure = |e: &mut Self| {
            if !opts.trace_profiler { 0 } else if opts.trace_profiler_heartbeats { e.m.heartbeats() }
            else { lean_rt::prims::sys::nanos() }
        };
        self.retain_meta_traces()?;
        let from = self.traces.0.as_ref().map_or(0, |t| t.entries.len());
        let floor = std::mem::replace(&mut self.trace_floor, from);
        let start = measure(self);
        let result = body(self);
        let stop = measure(self);
        self.trace_floor = floor;
        self.retain_meta_traces()?;
        let unit = if opts.trace_profiler_heartbeats { 1 } else { 1_000_000 };
        if !enabled && stop.saturating_sub(start) <= opts.trace_profiler_threshold.saturating_mul(unit) { return result; }
        let children = self.traces.0.as_mut().map_or_else(Vec::new, |t| t.entries.split_off(from));
        let node = TraceNode { class, children, value: None, failed: result.is_err(), start, stop };
        message(self, node, &result)?;
        result
    }

    pub(in crate::elab) fn with_inst_node<T: TraceValue>(&mut self, node: Node, body: impl FnOnce(&mut Self) -> crate::meta::R<T>) -> crate::meta::R<T> {
        self.with_trace_node("Elab.structInst", self.m.opts().trace_struct_inst, body, |me, trace, result| {
            let value = result.as_ref().ok().and_then(TraceValue::expr);
            let mut parts = Vec::new();
            match node {
                Node::Instance(name, default) => {
                    parts.extend([Part::Text(if default { "default value elaboration for `" } else { "structure instance elaboration for `" }), Part::ConstName(name)]);
                    if let Some(e) = value {
                        parts.extend([Part::Text("`:"), Part::Indent(e)]);
                    } else if let Err(ex) = result {
                        parts.extend([Part::Text("` failed: "), Part::Exception(ex)]);
                    }
                }
                Node::Finalize => {
                    if let Some(e) = value { parts.extend([Part::Text("finalized: "), Part::Expr(e)]); }
                    else if let Err(ex) = result { parts.extend([Part::Text("finalization failure: "), Part::Exception(ex)]); }
                }
                Node::Field(n, ty) => parts.extend([Part::Text("elaborating field `"), Part::Name(n), Part::Text("` : "), Part::Expr(ty)]),
                Node::Defaults(fields) => {
                    parts.push(Part::Text("default value synthesis for "));
                    for (i, (n, required)) in fields.into_iter().enumerate() {
                        parts.extend([Part::Text(if i == 0 { "`" } else { ", `" }), Part::Name(n), Part::Text(if required { "`" } else { "` (not required)" })]);
                    }
                }
            }
            trace.emit(me, &parts, value)
        })
    }

    fn capture(&mut self, class: &str, parts: &[Part<'_>], node: Option<TraceNode>) -> crate::meta::R<()> {
        let name = self.m.n(class);
        let reference = self.get_ref().clone();
        let ctx = self.m.lctx();
        let mut roots = Vec::new();
        for p in parts {
            match p {
                Part::Indent(e) | Part::Nest(e) | Part::Expr(e) | Part::InlineTrailing(e) | Part::Default(e, _) => roots.push(*e),
                Part::View(_, es) => roots.extend(es),
                Part::Expanded(fs) => for (_, f) in fs {
                    match f { Field::Source(e) => roots.push(*e), Field::Nested(_, es) => roots.extend(es), _ => {} }
                },
                Part::Values(vs) => roots.extend(vs.values()),
                Part::Defaults(ds) => roots.extend(ds.iter().map(|d| d.2)),
                Part::Goal(g) => roots.push(self.m.st().mvar(*g)),
                _ => {}
            }
        }
        roots.extend(node.as_ref().and_then(|n| n.value));
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("tracing requires the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, ctx, &roots, |rt, spec| {
            let parts = parts.iter().map(|p| p.object(rt).map(env::State)).collect::<lean_rt::interp::R<Vec<_>>>()?;
            let parts = parts.into_iter().map(env::State::into_object).collect::<Vec<_>>();
            let parts = env::State(lean_rt::prims::array::mk_array(&parts));
            let f = fun(rt, "Leap.structureTrace");
            let name = env::State(syntax::lean_name(&mut rt.host, name));
            let node = env::State(node.map_or(bx(0), |n| unsafe {
                let obj = alloc_ctor(0, 4, 1);
                ctor_set(obj, 0, n.value.map_or(bx(0), |e| env::some(handles::expr(&mut rt.host, e).into_raw())));
                ctor_set(obj, 1, lean_rt::prims::num::mk_nat(n.start.into()));
                ctor_set(obj, 2, lean_rt::prims::num::mk_nat(n.stop.into()));
                let children = n.children.into_iter().map(env::State::into_object).collect::<Vec<_>>();
                ctor_set(obj, 3, lean_rt::prims::array::mk_array(&children));
                *ctor_scalar(obj, 4, 0) = u8::from(n.failed);
                env::some(obj)
            }));
            rt.call_borrowing(f, &[spec.raw() as u64, name.0 as u64, parts.0 as u64, node.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        }).and_then(|value| {
            let mut captured = rt.elab().traces.0.take().unwrap_or_default();
            let copied = captured.objects.copy(rt, unsafe { Ref::from_raw(value.0) })
                .map(|copy| captured.entries.push(env::State(copy.into_raw())));
            rt.elab().traces.0 = Some(captured);
            copied.map_err(crate::meta::Ex::trap)
        });
        drop(meta);
        result
    }

    /// Lean's `addTraceAsMessages` at the end of an `elabCommand`: the traces of the innermost open trace node's
    /// body (all of them outside one) become messages.
    pub(in crate::elab) fn add_traces_as_messages(&mut self, reference: &Syntax) -> crate::meta::R<()> {
        self.retain_meta_traces()?;
        let floor = self.trace_floor;
        let Some(captured) = self.traces.0.as_mut() else { return Ok(()) };
        if captured.entries.len() <= floor {
            return Ok(());
        }
        let entries = captured.entries.split_off(floor);
        self.flush_traces(reference, Traces(Some(Box::new(Captured { entries, objects: Default::default() }))))
    }

    pub(in crate::elab) fn flush_traces(&mut self, reference: &Syntax, traces: Traces) -> crate::meta::R<()> {
        let Some(traces) = traces.0 else { return Ok(()) };
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).expect("the layer that captured the traces");
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, reference, lctx, &[], |rt, spec| {
            let entries = traces.entries.into_iter().map(env::State::into_object).collect::<Vec<_>>();
            let entries = env::State(lean_rt::prims::array::mk_array(&entries));
            let f = fun(rt, "Leap.flushNativeTraces");
            rt.call_borrowing(f, &[spec.raw() as u64, entries.0 as u64, bx(0) as u64]).map(|o| unsafe { Obj::from_raw(o as O) })
        });
        drop(meta);
        result.map(drop)
    }
}
