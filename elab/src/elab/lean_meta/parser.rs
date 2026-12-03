//! Parsers written in Lean (Mathlib's superscripts and subscripts, its cross-reference identifiers), which leap's
//! parser (`crate::parse`) runs from IR. [`eval_parser`] gives a declaration's `Parser`, kept by the layer under a
//! handle; [`run_parser_fn`] runs its function from the parser's context and state; a parser the Lean code takes as
//! an argument is [`native_parser`], whose function calls back [`NativeParsers::run`] with the context the Lean code
//! gives, possibly on a new input string, and the elaborator the primitive lends. `ParserContext` and `ParserState` are built and read by `LeapMeta`'s
//! helpers (their constructors are private); syntax, source information, syntax stacks and errors here.
//!
//! Lean parsers receive the token trie of the active parser scope. Native callbacks recover the scope from the
//! enclosing parse and the cacheable fields from the context supplied by Lean.
use super::lend::Lend;
use super::env::State;
use super::syntax::{lean_name, native_name};
use super::{Meta, MetaHost};
use crate::core::Core;
use crate::elab::Elab;
use crate::name::Name;
use crate::parse::engine::{Ctx, Error, First, LeanParser, PInfo, St};
use crate::parse::parsers::AliasInfo;
use crate::parse::stx::{Info, Stx};
use crate::parse::tokens::TokenTable;
use lean_rt::interp::{Host, R, Rt, Trap, trap};
use lean_rt::obj::*;
use lean_rt::prims::array::mk_array;
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// The parser's native parsers, which Lean code calls back.
pub trait NativeParsers<C: Core> {
    /// Run native parser `id` on `input` (named `file`) in context `ctx` from state `st`, in elaborator `e`.
    fn run(&mut self, e: &mut Elab<C>, id: u32, input: &str, file: &str, ctx: &Ctx, st: &mut St);
}

/// The parsing calls in progress: their native parsers and the parser contexts token tables refer to.
pub struct Parsing<C: Core> {
    native: Vec<*mut dyn NativeParsers<C>>,
    ctxs: Vec<(State, Ctx)>,
    tokens: Option<(TokenTable, State)>,
    aliases: Option<State>,
}

impl<C: Core> Default for Parsing<C> {
    fn default() -> Self {
        Parsing { native: Vec::new(), ctxs: Vec::new(), tokens: None, aliases: None }
    }
}

/// `LeapMeta`'s helpers.
#[derive(Clone, Copy, Default)]
pub struct Fns {
    run: u32,
    tokens: u32,
    state: u32,
    state_parts: u32,
    context_parts: u32,
    cacheable: u32,
    cacheable_parts: u32,
    info_parts: u32,
    native: u32,
    alias_ref: u32,
    alias_entries: u32,
    apply_alias: u32,
}

lean_rt::prim! {
    /// `Leap.nativeParserFn (id : @&) (c : @&) (s : @&)`.
    fn native_parser_fn[C: Core](rt: H<C>, id: Ref, c: Ref, s: Ref) -> Obj {
        super::owned(native_parser_fn_in(rt, &[id.raw() as u64, c.raw() as u64, s.raw() as u64]))
    }
}

pub fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.nativeParserFn", native_parser_fn::<C>());
}

pub fn fns<C: Core>(rt: &mut Rt<H<C>>) -> Fns {
    let mut f = |n: &str| super::fun(rt, n);
    Fns {
        run: f("Leap.runParserFn"),
        tokens: f("Leap.parserTokens"),
        state: f("Leap.parserState"),
        state_parts: f("Leap.parserStateParts"),
        context_parts: f("Leap.parserContextParts"),
        cacheable: f("Leap.cacheableContext"),
        cacheable_parts: f("Leap.cacheableContextParts"),
        info_parts: f("Leap.parserInfoParts"),
        native: f("Leap.nativeParser"),
        alias_ref: f("Lean.Parser.parserAliasesRef"),
        alias_entries: f("Leap.parserAliasEntries"),
        apply_alias: f("Leap.applyParserAlias"),
    }
}

/// The meta layer, working for `e`.
fn meta<C: Core>(e: &mut Elab<C>) -> Result<super::lend::Entered<'_, C>, String> {
    let m = Meta::enter(e).ok_or("the meta layer is not available")?;
    if let Some(e) = &m.rt.host.exts.module_error {
        return Err(e.clone());
    }
    Ok(m)
}
fn msg(t: Trap) -> String {
    format!("meta layer: {}", t.0)
}

/// Call `f`, consuming all `args` (the ones it borrows are released after the call).
fn call<C: Core>(rt: &mut Rt<H<C>>, f: u32, args: &[u64]) -> R<O> {
    let borrowed: Vec<bool> = rt.fns[f as usize].head.as_ref().map(|h| h.params.iter().map(|p| p.borrow && p.ty.is_obj()).collect()).unwrap_or_default();
    let r = rt.call(f, args)?;
    for (i, &b) in borrowed.iter().enumerate() {
        if b {
            dec(args[i] as O);
        }
    }
    Ok(r as O)
}

/// Read the process-wide alias table when an initializer has changed it.
pub fn registered_aliases<C: Core>(e: &mut Elab<C>) -> Result<Vec<(Name, AliasInfo)>, String> {
    let Some(mut meta) = Meta::enter(e) else { return Ok(Vec::new()) };
    let rt = &mut meta.rt;
    let fs = rt.host.parsing_fns;
    let aliases = State::reference_value(rt.call(fs.alias_ref, &[]).map_err(msg)? as O);
    if rt.host.parsing.aliases.as_ref() == Some(&aliases) {
        return Ok(Vec::new());
    }
    let out = rt.call(fs.alias_entries, &[aliases.argument(rt, fs.alias_entries, 0), bx(0) as u64]).map_err(msg)?;
    let entries = State(super::env::est_value(rt, out as O, "the parser aliases").map_err(msg)?);
    let result = unsafe {
        (0..array_size(entries.0)).map(|i| {
            let pair = array_get(entries.0, i);
            let (name, pair) = (ctor_get(pair, 0), ctor_get(pair, 1));
            let (arity, pair) = (unbx(ctor_get(pair, 0)), ctor_get(pair, 1));
            let (decl, pair) = (ctor_get(pair, 0), ctor_get(pair, 1));
            let (kind, pair) = (ctor_get(pair, 0), ctor_get(pair, 1));
            let (stack, auto_group) = (ctor_get(pair, 0), unbx(ctor_get(pair, 1)) != 0);
            let name = native_name(&mut rt.host, name);
            let decl = native_name(&mut rt.host, decl);
            let kind = (!is_scalar(kind)).then(|| native_name(&mut rt.host, ctor_get(kind, 0)));
            let stack_sz = (!is_scalar(stack)).then(|| unbx(ctor_get(stack, 0)) as u32);
            (name, AliasInfo { decl, stack_sz, auto_group, arity, kind, resolves_name: false })
        }).collect()
    };
    rt.host.parsing.aliases = Some(aliases);
    Ok(result)
}

/// Keep the Lean parser produced by a declaration or alias applied to the supplied parsers.
pub fn eval_parser<C: Core>(e: &mut Elab<C>, parser: LeanParser, args: &[Obj]) -> Result<(u32, PInfo), String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    let obj = match parser {
        LeanParser::Declaration(decl) => {
            let n = lean_name(&mut rt.host, decl);
            let f = rt.fun_id(n);
            if rt.arity(f).is_none() && !H::<C>::resolve(rt, f).map_err(msg)? {
                return Err(format!("no IR for parser {}", lean_rt::name::name_string(n)));
            }
            let arguments: Vec<_> = args.iter().enumerate()
                .map(|(i, arg)| super::env::borrowed_argument(rt, f, i, arg.borrow().raw()))
                .collect();
            let obj = rt.call(f, &arguments).map_err(msg)? as O;
            // A nullary declaration's value is held by the runtime.
            if args.is_empty() { inc(obj); }
            obj
        }
        LeanParser::Alias(name) => {
            let f = rt.host.parsing_fns.apply_alias;
            let name = State::retain(lean_name(&mut rt.host, name));
            let args = State(Obj::array(args.iter().cloned()).into_raw());
            let out = rt.call(f, &[name.argument(rt, f, 0), args.argument(rt, f, 1), bx(0) as u64]).map_err(msg)?;
            super::env::est_value(rt, out as O, "applying a parser alias").map_err(msg)?
        }
    };
    mark_persistent(obj);
    let fs = rt.host.parsing_fns;
    inc(obj);
    let parts = call(rt, fs.info_parts, &[obj as u64]).map_err(msg)?;
    let info = unsafe {
        let ft = ctor_get(parts, 0);
        let first = if is_scalar(ft) {
            if unbx(ft) == 0 { First::Epsilon } else { First::Unknown }
        } else if tag(ft) == 2 {
            First::Tokens(strings(ctor_get(ft, 0)))
        } else {
            First::Opt(strings(ctor_get(ft, 0)))
        };
        let tail = ctor_get(parts, 1);
        let tokens = strings(ctor_get(tail, 0));
        let ks = ctor_get(tail, 1);
        let kinds = (0..array_size(ks)).map(|i| native_name(&mut rt.host, array_get(ks, i))).collect();
        PInfo { first, tokens, kinds }
    };
    dec(parts);
    rt.host.lean_parsers.push(obj);
    Ok(((rt.host.lean_parsers.len() - 1) as u32, info))
}

/// The `Parser` whose function runs native parser `id`.
pub fn native_parser<C: Core>(e: &mut Elab<C>, id: u32, info: Option<&PInfo>) -> Result<Obj, String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    let f = rt.host.parsing_fns.native;
    let parts = info.map_or_else(|| Obj::scalar(0), |info| {
        let strings = |tokens: &[Rc<str>]| tokens.iter().rev().fold(Obj::scalar(0), |tail, token| {
            Obj::ctor(1, [Obj::string(token), tail], 0)
        });
        let first = match &info.first {
            First::Epsilon => Obj::scalar(0),
            First::Unknown => Obj::scalar(1),
            First::Tokens(tokens) => Obj::ctor(2, [strings(tokens)], 0),
            First::Opt(tokens) => Obj::ctor(3, [strings(tokens)], 0),
        };
        let kinds = Obj::array(info.kinds.iter().map(|&kind| super::syntax::lean_name_owned(&mut rt.host, kind).erase()));
        let parts = Obj::ctor(0, [first, Obj::ctor(0, [strings(&info.tokens), kinds], 0)], 0);
        Obj::ctor(1, [parts], 0)
    });
    let out = rt.call(f, &[bx(id as usize) as u64, super::env::borrowed_argument(rt, f, 1, parts.borrow().raw())])
        .map_err(msg)?;
    Ok(unsafe { Obj::from_raw(out as O) })
}

/// Run the function of the parser with handle `h` on `input` (named `file`) in context `ctx` from state `st`, with
/// `native` running the native parsers the Lean code calls.
pub fn run_parser_fn<C: Core>(e: &mut Elab<C>, h: u32, input: &str, file: &str, ctx: &Ctx, st: &mut St, native: &mut dyn NativeParsers<C>) -> Result<(), String> {
    let mut m = meta(e)?;
    let rt = &mut m.rt;
    let p = rt.host.lean_parsers[h as usize];
    // The callbacks run while `native` is borrowed here.
    let native: *mut (dyn NativeParsers<C> + '_) = native;
    rt.host.parsing.native.push(unsafe { std::mem::transmute::<*mut (dyn NativeParsers<C> + '_), *mut dyn NativeParsers<C>>(native) });
    let r = tokens(rt, &ctx.scope.tokens).and_then(|tokens| {
        rt.host.parsing.ctxs.push((tokens.clone(), ctx.clone()));
        let r = run_go(rt, p, input, file, ctx, tokens, st);
        rt.host.parsing.ctxs.pop();
        r
    });
    rt.host.parsing.native.pop();
    r.map_err(msg)
}

fn run_go<C: Core>(rt: &mut Rt<H<C>>, p: O, input: &str, file: &str, ctx: &Ctx, tokens: State, st: &mut St) -> R<()> {
    let fs = rt.host.parsing_fns;
    let f = unsafe { ctor_get(p, 1) };
    inc(f);
    let inp = mk_string(input);
    let cc = cacheable(rt, ctx)?;
    let s = encode_state(rt, inp, st)?;
    let module = rt.elab().module;
    let env_root = super::env::environment(rt, module)?;
    let env = env_root.into_object();
    let opts = super::options::caller(rt)?.into_raw() as u64;
    let ns = rt.elab().scope.ns;
    let ns = lean_name(&mut rt.host, ns);
    inc(inp);
    let r = call(rt, fs.run, &[f as u64, inp as u64, mk_string(file) as u64, env as u64, opts, ns as u64, tokens.into_object() as u64, cc as u64, s as u64])?;
    decode_state(rt, r, st)?;
    dec(inp);
    Ok(())
}

/// Share the interpreted trie across parser invocations until the token scope changes.
fn tokens<C: Core>(rt: &mut Rt<H<C>>, table: &TokenTable) -> R<State> {
    if let Some((old, trie)) = &rt.host.parsing.tokens && old.shares_root(table) {
        return Ok(trie.clone());
    }
    let names = table.iter().map(mk_string).collect::<Vec<_>>();
    let trie = State(call(rt, rt.host.parsing_fns.tokens, &[mk_array(&names) as u64])?);
    rt.host.parsing.tokens = Some((table.clone(), trie.clone()));
    Ok(trie)
}

/// The `CacheableParserContext` of `ctx` (owned).
fn cacheable<C: Core>(rt: &mut Rt<H<C>>, ctx: &Ctx) -> R<O> {
    let fs = rt.host.parsing_fns;
    let saved = match ctx.saved_pos {
        Some(p) => some(bx(p as usize)),
        None => bx(0),
    };
    let forbidden: Vec<O> = ctx.forbidden.iter().map(|t| mk_string(t)).collect();
    call(rt, fs.cacheable, &[bx(ctx.prec as usize) as u64, bx(ctx.quot_depth as usize) as u64, ctx.suppress_inside_quot as u64, saved as u64, mk_array(&forbidden) as u64])
}

fn some(v: O) -> O {
    unsafe {
        let o = alloc_ctor(1, 1, 0);
        ctor_set(o, 0, v);
        o
    }
}

/// A `ParserState` on input `inp` (borrowed) with `st`'s stack, precedence, position and errors (owned).
fn encode_state<C: Core>(rt: &mut Rt<H<C>>, inp: O, st: &St) -> R<O> {
    let fs = rt.host.parsing_fns;
    let stack = syntax_stack(&mut rt.host, inp, &st.stack, st.drop);
    let err = match &st.err {
        Some(e) => some(error(&mut rt.host, inp, e)),
        None => bx(0),
    };
    let recovered: Vec<O> = st
        .recovered
        .iter()
        .map(|(p, trailing, e)| {
            // The stack Lean keeps with a recovered error is read only for its `lastTrailing`: an empty atom ending
            // where that whitespace starts carries it.
            let tail: Vec<Stx> = trailing.iter().map(|&(end, trail)| Stx::Atom(Info::Orig { lead: end, pos: end, trail, end }, "".into())).collect();
            let stack = syntax_stack(&mut rt.host, inp, &tail, 0);
            let e = error(&mut rt.host, inp, e);
            pair(bx(*p as usize), pair(stack, e))
        })
        .collect();
    inc(inp);
    call(rt, fs.state, &[inp as u64, stack as u64, bx(st.lhs_prec as usize) as u64, bx(st.pos as usize) as u64, err as u64, mk_array(&recovered) as u64])
}

/// Read `ParserState` `s` (consumed) into `st`: its stack, precedence, position and errors.
fn decode_state<C: Core>(rt: &mut Rt<H<C>>, s: O, st: &mut St) -> R<()> {
    let fs = rt.host.parsing_fns;
    let parts = State(call(rt, fs.state_parts, &[s as u64])?);
    unsafe {
        let (stack, rest) = (ctor_get(parts.0, 0), ctor_get(parts.0, 1));
        let (lhs, rest) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let (pos, rest) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let (err, recovered) = (ctor_get(rest, 0), ctor_get(rest, 1));
        let raw = ctor_get(stack, 0);
        st.stack = (0..array_size(raw)).map(|i| decode_stx(&mut rt.host, array_get(raw, i))).collect::<R<_>>()?;
        st.drop = nat(ctor_get(stack, 1))?;
        st.lhs_prec = nat(lhs)?;
        st.pos = nat(pos)?;
        st.err = if is_scalar(err) { None } else { Some(decode_error(&mut rt.host, ctor_get(err, 0))?) };
        st.recovered = (0..array_size(recovered))
            .map(|i| {
                let r = array_get(recovered, i);
                let (stack, e) = (ctor_get(ctor_get(r, 1), 0), ctor_get(ctor_get(r, 1), 1));
                // The stack's `lastTrailing`, which is all `mkErrorMessage` reads of it.
                let mut at = St::new(0, 0);
                let raw = ctor_get(stack, 0);
                at.stack = (0..array_size(raw)).map(|i| decode_stx(&mut rt.host, array_get(raw, i))).collect::<R<_>>()?;
                at.drop = nat(ctor_get(stack, 1))?;
                Ok((nat(ctor_get(r, 0))?, at.last_trailing(), decode_error(&mut rt.host, e)?))
            })
            .collect::<R<_>>()?;
    }
    Ok(())
}

// `nativeParserFn (id) (c) (s)`: run native parser `id` in the context Lean code gives, on its input.
fn native_parser_fn_in<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let fs = rt.host.parsing_fns;
    let id = nat(a[0] as O)?;
    let Some(&native) = rt.host.parsing.native.last() else {
        return trap("a native parser outside of a parsing call");
    };
    inc(a[1] as O);
    let parts = State(call(rt, fs.context_parts, &[a[1]])?);
    let (input, file, cc, tokens) = unsafe {
        let rest = ctor_get(parts.0, 1);
        let rest2 = ctor_get(rest, 1);
        (str_ref(ctor_get(parts.0, 0)).to_string(), str_ref(ctor_get(rest, 0)).to_string(), ctor_get(rest2, 0), ctor_get(rest2, 1))
    };
    let Some((_, ctx)) = rt.host.parsing.ctxs.iter().rev().find(|(trie, _)| trie.0 == tokens) else {
        return trap("a native parser called with an unknown token table");
    };
    let mut ctx = ctx.clone();
    inc(cc);
    let ccp = State(call(rt, fs.cacheable_parts, &[cc as u64])?);
    unsafe {
        let r1 = ctor_get(ccp.0, 1);
        let r2 = ctor_get(r1, 1);
        let r3 = ctor_get(r2, 1);
        ctx.prec = nat(ctor_get(ccp.0, 0))?;
        ctx.quot_depth = nat(ctor_get(r1, 0))?;
        ctx.suppress_inside_quot = unbx(ctor_get(r2, 0)) != 0;
        let sp = ctor_get(r3, 0);
        ctx.saved_pos = if is_scalar(sp) { None } else { Some(nat(ctor_get(sp, 0))?) };
        let f = ctor_get(r3, 1);
        ctx.forbidden = Rc::new((0..array_size(f)).map(|i| Rc::from(str_ref(array_get(f, i)))).collect());
    }
    let mut st = St::new(input.len(), 0);
    inc(a[2] as O);
    decode_state(rt, a[2] as O, &mut st)?;
    // The native parser runs in the elaborator this primitive lends: Lean parsers it runs in turn enter the layer
    // through the lend.
    unsafe { (*native).run(rt.elab(), id, &input, &file, &ctx, &mut st) };
    let inp = mk_string(&input);
    let r = encode_state(rt, inp, &st)?;
    dec(inp);
    Ok(r as u64)
}

fn nat<T: TryFrom<u64>>(o: O) -> R<T> {
    super::nat(o, "parser position or count out of range")
}
fn pair(a: O, b: O) -> O {
    unsafe {
        let o = alloc_ctor(0, 2, 0);
        ctor_set(o, 0, a);
        ctor_set(o, 1, b);
        o
    }
}
/// The strings of a `List String` (borrowed).
fn strings(mut l: O) -> Vec<Rc<str>> {
    let mut v = Vec::new();
    unsafe {
        while !is_scalar(l) {
            v.push(Rc::from(str_ref(ctor_get(l, 0))));
            l = ctor_get(l, 1);
        }
    }
    v
}
fn string_list(xs: &[Rc<str>]) -> O {
    xs.iter().rev().fold(bx(0), |l, s| pair_tag(1, mk_string(s), l))
}
fn pair_tag(t: u8, a: O, b: O) -> O {
    unsafe {
        let o = alloc_ctor(t, 2, 0);
        ctor_set(o, 0, a);
        ctor_set(o, 1, b);
        o
    }
}

/// `SyntaxStack`: `raw` and `drop`.
fn syntax_stack<C: Core>(h: &mut H<C>, inp: O, raw: &[Stx], drop: usize) -> O {
    let xs: Vec<O> = raw.iter().map(|s| encode_stx(h, inp, s)).collect();
    pair(mk_array(&xs), bx(drop))
}

/// `Parser.Error`: `unexpectedTk`, `unexpected`, `expected`.
fn error<C: Core>(h: &mut H<C>, inp: O, e: &Error) -> O {
    unsafe {
        let o = alloc_ctor(0, 3, 0);
        ctor_set(o, 0, encode_stx(h, inp, &e.unexpected_tk));
        ctor_set(o, 1, mk_string(&e.unexpected));
        ctor_set(o, 2, string_list(&e.expected));
        o
    }
}
fn decode_error<C: Core>(h: &mut H<C>, o: O) -> R<Error> {
    unsafe { Ok(Error { unexpected_tk: decode_stx(h, ctor_get(o, 0))?, unexpected: Rc::from(str_ref(ctor_get(o, 1))), expected: strings(ctor_get(o, 2)) }) }
}

/// `Substring.Raw` of input `inp` (borrowed) from `a` to `b`.
pub(super) fn substring(inp: O, a: u32, b: u32) -> O {
    inc(inp);
    unsafe {
        let o = alloc_ctor(0, 3, 0);
        ctor_set(o, 0, inp);
        ctor_set(o, 1, bx(a as usize));
        ctor_set(o, 2, bx(b as usize));
        o
    }
}

/// `SourceInfo`: `original` (leading, pos, trailing, endPos), `synthetic` (pos, endPos; canonical), `none`.
pub(super) fn encode_info(inp: O, i: Info) -> O {
    unsafe {
        match i {
            Info::None => bx(2),
            Info::Orig { lead, pos, trail, end } => {
                let o = alloc_ctor(0, 4, 0);
                ctor_set(o, 0, substring(inp, lead, pos));
                ctor_set(o, 1, bx(pos as usize));
                ctor_set(o, 2, substring(inp, end, trail));
                ctor_set(o, 3, bx(end as usize));
                o
            }
            Info::Synth { pos, end, canonical } => {
                let o = alloc_ctor(1, 2, 1);
                ctor_set(o, 0, bx(pos as usize));
                ctor_set(o, 1, bx(end as usize));
                *ctor_scalar(o, 2, 0) = canonical as u8;
                o
            }
        }
    }
}
/// `Syntax`: `missing`, `node` (info, kind, args), `atom` (info, val), `ident` (info, rawVal, val, preresolved).
pub(super) fn encode_stx<C: Core>(h: &mut H<C>, inp: O, s: &Stx) -> O {
    unsafe {
        match s {
            Stx::Missing => bx(0),
            Stx::Node(i, k, args) => {
                let xs: Vec<O> = args.iter().map(|a| encode_stx(h, inp, a)).collect();
                let o = alloc_ctor(1, 3, 0);
                ctor_set(o, 0, encode_info(inp, *i));
                ctor_set(o, 1, lean_name(h, *k));
                ctor_set(o, 2, mk_array(&xs));
                o
            }
            Stx::Atom(i, v) => {
                let o = alloc_ctor(2, 2, 0);
                ctor_set(o, 0, encode_info(inp, *i));
                ctor_set(o, 1, mk_string(v));
                o
            }
            Stx::Ident(i, (a, b), n, pre) => {
                let o = alloc_ctor(3, 4, 0);
                ctor_set(o, 0, encode_info(inp, *i));
                ctor_set(o, 1, substring(inp, *a, *b));
                ctor_set(o, 2, lean_name(h, *n));
                ctor_set(o, 3, encode_preresolved(h, pre));
                o
            }
        }
    }
}
/// An identifier's preresolved names as Lean's `List Syntax.Preresolved`.
pub(super) fn encode_preresolved<C: Core>(h: &mut H<C>, pre: &[crate::syntax::Pre]) -> O {
    unsafe {
        // `List Syntax.Preresolved`: `namespace ns` (tag 0) and `decl n fields` (tag 1).
        let mut l = bx(0);
        for p in pre.iter().rev() {
            let x = match p {
                crate::syntax::Pre::Namespace(ns) => {
                    let x = alloc_ctor(0, 1, 0);
                    ctor_set(x, 0, lean_name(h, *ns));
                    x
                }
                crate::syntax::Pre::Decl(d, fs) => {
                    let mut fl = bx(0);
                    for f in fs.iter().rev() {
                        let c = alloc_ctor(1, 2, 0);
                        ctor_set(c, 0, mk_string(f));
                        ctor_set(c, 1, fl);
                        fl = c;
                    }
                    let x = alloc_ctor(1, 2, 0);
                    ctor_set(x, 0, lean_name(h, *d));
                    ctor_set(x, 1, fl);
                    x
                }
            };
            let c = alloc_ctor(1, 2, 0);
            ctor_set(c, 0, x);
            ctor_set(c, 1, l);
            l = c;
        }
        l
    }
}
pub(super) fn decode_stx<C: Core>(h: &mut H<C>, o: O) -> R<Stx> {
    if is_scalar(o) {
        return Ok(Stx::Missing);
    }
    unsafe {
        let info = super::syntax::info_of_lean(ctor_get(o, 0))?;
        Ok(match tag(o) {
            1 => {
                let args = ctor_get(o, 2);
                let xs: Vec<Stx> = (0..array_size(args)).map(|i| decode_stx(h, array_get(args, i))).collect::<R<_>>()?;
                Stx::Node(info, native_name(h, ctor_get(o, 1)), xs.into())
            }
            2 => Stx::Atom(info, Rc::from(str_ref(ctor_get(o, 1)))),
            3 => {
                let raw = ctor_get(o, 1);
                let mut pre = Vec::new();
                let mut l = ctor_get(o, 3);
                while !is_scalar(l) {
                    let x = ctor_get(l, 0);
                    pre.push(if tag(x) == 0 {
                        crate::syntax::Pre::Namespace(native_name(h, ctor_get(x, 0)))
                    } else {
                        let mut fs = Vec::new();
                        let mut fl = ctor_get(x, 1);
                        while !is_scalar(fl) {
                            fs.push(Rc::from(str_ref(ctor_get(fl, 0))));
                            fl = ctor_get(fl, 1);
                        }
                        crate::syntax::Pre::Decl(native_name(h, ctor_get(x, 0)), fs)
                    });
                    l = ctor_get(l, 1);
                }
                Stx::Ident(info, (nat(ctor_get(raw, 1))?, nat(ctor_get(raw, 2))?), native_name(h, ctor_get(o, 2)), pre)
            }
            t => return trap(format!("syntax with tag {t}")),
        })
    }
}
