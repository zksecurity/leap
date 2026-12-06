//! Syntax-valued expression annotations keep the substrings which Lean code can inspect after the source file changes.
use super::*;
use crate::expr::syntax_value::{
    Resolved, Source, Substring, SyntaxName, SyntaxValue, Tree, intern_source,
};
use rustc_hash::FxHashMap;

pub(in crate::elab::lean_meta) fn metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: Ref<'_>,
) -> R<SyntaxValue> {
    type Current = Option<(usize, Rc<str>)>;
    fn name<C: Core>(h: &mut MetaHost<C>, n: Ref<'_, lean::Name>) -> SyntaxName {
        let n = native_name_ref(h, n);
        SyntaxName::capture(&h.elab_held().m.st_ref().names, n)
    }
    fn at<T: TryFrom<u64>>(n: Ref<'_>) -> R<T> {
        let n = n.downcast::<Nat>().map_err(Trap)?;
        n.to_machine().ok_or_else(|| Trap("syntax position out of range".into()))
    }
    /// `Substring { str, startPos, stopPos }` `o`.
    fn span(o: Ref<'_>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Rc<str>>, current: &Current) -> R<Substring> {
        let text = o.field(0);
        let source = *indexes.entry(text.addr()).or_insert_with(|| {
            let string = match current {
                Some((p, shared)) if *p == text.addr() && &**shared == text.str() => shared.clone(),
                _ => text.str().into(),
            };
            intern_source(sources, &string)
        });
        Ok(Substring { source, start: at(o.field(1))?, end: at(o.field(2))? })
    }
    fn info(i: Ref<'_, lean::SourceInfo>, indexes: &mut FxHashMap<usize, usize>, sources: &mut Vec<Rc<str>>, current: &Current) -> R<Source> {
        Ok(match i.view() {
            SourceInfoView::None => Source::None,
            SourceInfoView::Original(x) => Source::Original(
                span(x.leading().erase(), indexes, sources, current)?,
                at(x.pos().erase())?,
                span(x.trailing().erase(), indexes, sources, current)?,
                at(x.end_pos().erase())?,
            ),
            SourceInfoView::Synthetic(x) => Source::Synthetic(
                super::synth_pos_of_lean(x.pos().raw())? as usize,
                super::synth_pos_of_lean(x.end_pos().raw())? as usize,
                x.canonical() != 0,
            ),
        })
    }
    fn tree<C: Core>(
        h: &mut MetaHost<C>,
        s: Ref<'_, lean::Syntax>,
        indexes: &mut FxHashMap<usize, usize>,
        sources: &mut Vec<Rc<str>>,
        current: &Current,
    ) -> R<Tree> {
        Ok(match s.view() {
            SyntaxView::Missing => Tree::Missing,
            SyntaxView::Node(n) => {
                let i = info(n.info(), indexes, sources, current)?;
                let kind = name(h, n.kind());
                let args = n.args().iter().map(|x| tree(h, x, indexes, sources, current)).collect::<R<_>>()?;
                Tree::Node(i, kind, args)
            }
            SyntaxView::Atom(a) => Tree::Atom(info(a.info(), indexes, sources, current)?, a.val().as_str().into()),
            SyntaxView::Ident(x) => {
                let i = info(x.info(), indexes, sources, current)?;
                let ps = x.preresolved().iter().map(|p| match p.view() {
                    PreresolvedView::Namespace(ns) => Resolved::Namespace(name(h, ns.ns())),
                    PreresolvedView::Decl(d) => {
                        let n = name(h, d.n());
                        Resolved::Decl(n, d.fields().iter().map(|f| f.as_str().into()).collect())
                    }
                }).collect();
                let raw = span(x.raw_val().erase(), indexes, sources, current)?;
                Tree::Ident(i, raw, name(h, x.val()), ps)
            }
        })
    }
    let stx = stx.downcast::<lean::Syntax>().map_err(Trap)?;
    let mut indexes = FxHashMap::default();
    let mut sources = Vec::new();
    let source = h.source.borrow().addr();
    let current = h
        .elab_held()
        .parser_view
        .as_ref()
        .map(|v| (source, v.src.clone()));
    let tree = tree(h, stx, &mut indexes, &mut sources, &current)?;
    Ok(SyntaxValue { sources, tree })
}

pub(in crate::elab::lean_meta) fn lean_metadata_syntax<C: Core>(
    h: &mut MetaHost<C>,
    stx: &SyntaxValue,
) -> O {
    fn name<C: Core>(h: &mut MetaHost<C>, n: &SyntaxName) -> O {
        let n = n.intern(&mut h.elab_held().m.st().names);
        lean_name(h, n)
    }
    fn span(s: &Substring, strings: &[O]) -> O {
        let text = strings[s.source];
        inc(text);
        mk(0, &[text, bx(s.start), bx(s.end)])
    }
    fn info(i: &Source, strings: &[O]) -> O {
        match i {
            Source::None => bx(NO_INFO),
            Source::Original(lead, pos, trail, end) => mk(
                0,
                &[
                    span(lead, strings),
                    bx(*pos),
                    span(trail, strings),
                    bx(*end),
                ],
            ),
            Source::Synthetic(pos, end, canonical) => unsafe {
                let o = alloc_ctor(1, 2, 1);
                ctor_set(o, 0, super::synth_pos_to_lean(*pos as u32));
                ctor_set(o, 1, super::synth_pos_to_lean(*end as u32));
                *ctor_scalar(o, 2, 0) = *canonical as u8;
                o
            },
        }
    }
    fn tree<C: Core>(h: &mut MetaHost<C>, s: &Tree, strings: &[O]) -> O {
        match s {
            Tree::Missing => bx(0),
            Tree::Atom(i, a) => mk(2, &[info(i, strings), mk_string(a)]),
            Tree::Node(i, k, args) => {
                let args: Vec<_> = args.iter().map(|s| tree(h, s, strings)).collect();
                mk(
                    1,
                    &[
                        info(i, strings),
                        name(h, k),
                        lean_rt::prims::array::mk_array(&args),
                    ],
                )
            }
            Tree::Ident(i, raw, n, ps) => {
                let ps = ps
                    .iter()
                    .map(|p| match p {
                        Resolved::Namespace(n) => mk(0, &[name(h, n)]),
                        Resolved::Decl(n, fs) => mk(
                            1,
                            &[name(h, n), list(fs.iter().map(|s| mk_string(s)).collect())],
                        ),
                    })
                    .collect();
                mk(
                    3,
                    &[info(i, strings), span(raw, strings), name(h, n), list(ps)],
                )
            }
        }
    }
    let strings: Vec<O> = stx.sources.iter().map(|s| mk_string(s)).collect();
    let out = tree(h, &stx.tree, &strings);
    for s in strings {
        dec(s);
    }
    out
}
