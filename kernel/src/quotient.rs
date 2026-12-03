use crate::{
    check::{Checker, Result},
    env::*,
    ingest::exactly,
    json::Value,
    parse::*,
    term::*,
};
pub fn add(input: &mut Input, v: Value<'_>) -> Result<()> {
    exactly(v, &["name", "levelParams", "type", "kind"])?;
    let kind = v.field("kind")?.as_str()?;
    let kind = &*kind;
    let d = input.base_decl(v, Kind::Quot(Box::new(kind.into())))?;
    declare(input, d, kind)
}
/// Declare quotient primitive `d` of kind `kind`. An import root's input reads the primitive's name and its
/// prerequisites `Quot`, `Quot.mk` and `Eq` through its view, where its own declarations of them are copies: stock's
/// `quotDecl` takes whichever `Eq` its environment has, of the primitive shape.
pub(crate) fn declare(input: &mut Input, d: Decl, kind: &str) -> Result<()> {
    input.check_closed(d.name, d.ty)?;
    let expected = match kind {
        "type" => "Quot",
        "ctor" => "Quot.mk",
        "lift" => "Quot.lift",
        "ind" => "Quot.ind",
        _ => return Err("unknown quotient kind".into()),
    };
    let display = if input.is_root() { input.display_name(d.name) } else { d.name };
    if input.env.names()[display as usize].as_ref() != expected {
        return Err("invalid quotient name".into());
    }
    // Quotient package types are built from the primitive dependent type operations.
    let count = if kind == "lift" { 2 } else { 1 };
    if d.params.len() != count {
        return Err("quotient universe arity".into());
    }
    let u = input.t.level(Univ::Param(d.params[0]));
    let v = if count == 2 {
        input.t.level(Univ::Param(d.params[1]))
    } else {
        0
    };
    let quot = prerequisite(input, "Quot");
    let mk = prerequisite(input, "Quot.mk");
    // The later primitives build on the earlier ones: `Quot.mk` needs the
    // quotient type, and the eliminators need the type and its constructor,
    // each declared as that primitive and not as any other constant.
    if kind != "type" {
        let quotient = input.get_dependency(quot)?;
        if !matches!(&quotient.kind, Kind::Quot(k) if k.as_str() == "type") || quotient.unsafe_ || quotient.partial {
            return Err("quotient package requires the primitive Quot type".into());
        }
    }
    if matches!(kind, "lift" | "ind") {
        let constructor = input.get_dependency(mk)?;
        if !matches!(&constructor.kind, Kind::Quot(k) if k.as_str() == "ctor") || constructor.unsafe_ || constructor.partial {
            return Err("quotient eliminators require the primitive Quot.mk constructor".into());
        }
    }
    let eq = prerequisite(input, "Eq");
    input.check_dependency_visibility(eq)?;
    let eq_info = input.env.get(eq)?;
    let Kind::Inductive(eq_ind) = &eq_info.kind else {
        return Err("quotient package requires the primitive Eq inductive".into());
    };
    if eq_ind.params != 2 || eq_ind.indices != 1 {
        return Err("quotient package requires the primitive Eq inductive".into());
    }
    let (ctors, all, nested) = (&eq_ind.ctors, &eq_ind.all, &eq_ind.nested);
    // `Eq` alone in its block, not nested, as the reserved `Eq` of a file is: the calculus's quotient rule rests on an
    // inductive entry whose block is exactly `Eq`'s. Stock does not look at the block.
    if all.as_slice() != [eq] || *nested != 0 {
        return Err("quotient package requires Eq to be an inductive of its own block".into());
    }
    if eq_info.params.len() != 1 || ctors.len() != 1 {
        return Err("quotient package requires the primitive Eq signature".into());
    }
    input.check_dependency_visibility(ctors[0])?;
    let eq_ctor = input.env.get(ctors[0])?;
    if !matches!(eq_ctor.kind, Kind::Constructor { induct, params: 2, fields: 0, .. } if induct == eq) {
        return Err("quotient package requires Eq's constructor of no fields".into());
    }
    if eq_info.unsafe_ || eq_info.partial || eq_ctor.unsafe_ || eq_ctor.partial {
        return Err("quotient package requires a safe Eq".into());
    }
    let eu = input.t.level(Univ::Param(eq_info.params[0]));
    let mut eqcheck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
        std::mem::take(&mut input.checks),
        eq_info.params.to_vec(),
    );
    let r = check_eq(&mut eqcheck, eq, eu, eq_info, eq_ctor);
    (input.t, input.checks) = eqcheck.into_parts();
    r?;
    let mut ck = Checker::new(
        std::mem::take(&mut input.t),
        &input.env,
        &crate::synthetic::Context::LIVE,
        std::mem::take(&mut input.checks),
        d.params.to_vec(),
    );
    let r = check_quotient_type(&mut ck, &d, kind, quot, mk, eq, u, v);
    (input.t, input.checks) = ck.into_parts();
    r?;
    crate::builtins::validate(&mut input.t, &input.env, &crate::synthetic::Context::LIVE, &d)?;
    input.env.insert(d)
}
/// The declaration a quotient primitive's prerequisite `text` names: in an import root's input the one its view routes
/// `text` to, else the exact name.
fn prerequisite(input: &mut Input, text: &str) -> Name {
    let n = input.env.name(text);
    if input.is_root() { input.visible_constant(n) } else { n }
}
/// [`prerequisite`] of a name already interned: none when no name is spelled `text`.
pub(crate) fn prerequisite_of(input: &Input, text: &str) -> Option<Name> {
    let &n = input.env.name_map().get(text)?;
    Some(if input.is_root() { input.visible_constant(n) } else { n })
}
/// Check that `Eq`, at universe `eu`, and its constructor have their
/// primitive types.
fn check_eq(
    ck: &mut Checker<'_>,
    eq: Name,
    eu: Level,
    eq_info: &Decl,
    eq_ctor: &Decl,
) -> Result<()> {
    let sort = ck.en.t.node(Node::Sort(eu));
    let prop = ck.en.t.node(Node::Sort(0));
    let a = ck.local(sort, None, None);
    let x = ck.local(a, None, None);
    let y = ck.local(a, None, None);
    let expected_eq = ck.bind(&[a, x, y], prop, false);
    if !ck.en.t.same_structure(expected_eq, eq_info.ty) {
        return Err("quotient package Eq type mismatch".into());
    }
    let ef = ck.en.t.constant(eq, &[eu]);
    let et = ck.en.t.apps(ef, &[a, x, x]);
    let expected_ctor = ck.bind(&[a, x], et, false);
    let actual_ctor = ck
        .en
        .t
        .instantiate_levels(eq_ctor.ty, &eq_ctor.params, &[eu]);
    if !ck.en.t.same_structure(expected_ctor, actual_ctor) {
        return Err("quotient package Eq constructor type mismatch".into());
    }
    Ok(())
}
/// Check that quotient declaration `d` of kind `kind`, at universes `u` and
/// `v`, has its primitive type, given the names of `Quot`, `Quot.mk` and `Eq`.
#[allow(clippy::too_many_arguments)]
fn check_quotient_type(
    ck: &mut Checker<'_>,
    d: &Decl,
    kind: &str,
    quot: Name,
    mk: Name,
    eq: Name,
    u: Level,
    v: Level,
) -> Result<()> {
    let su = ck.en.t.node(Node::Sort(u));
    let prop = ck.en.t.node(Node::Sort(0));
    let alpha = ck.local(su, None, None);
    let a = ck.local(alpha, None, None);
    let b = ck.local(alpha, None, None);
    let rt = ck.bind(&[a, b], prop, false);
    let rel = ck.local(rt, None, None);
    let q = ck.en.t.constant(quot, &[u]);
    let q = ck.en.t.apps(q, &[alpha, rel]);
    let expected = match kind {
        "type" => ck.bind(&[alpha, rel], su, false),
        "ctor" => ck.bind(&[alpha, rel, a], q, false),
        "lift" => {
            let sv = ck.en.t.node(Node::Sort(v));
            let beta = ck.local(sv, None, None);
            let ft = ck.bind(&[a], beta, false);
            let f = ck.local(ft, None, None);
            let rab = ck.en.t.apps(rel, &[a, b]);
            let h = ck.local(rab, None, None);
            let fa = ck.en.t.app(f, a);
            let fb = ck.en.t.app(f, b);
            let eq = ck.en.t.constant(eq, &[v]);
            let eq = ck.en.t.apps(eq, &[beta, fa, fb]);
            let ht = ck.bind(&[a, b, h], eq, false);
            let h = ck.local(ht, None, None);
            let x = ck.local(q, None, None);
            ck.bind(&[alpha, rel, beta, f, h, x], beta, false)
        }
        "ind" => {
            let x = ck.local(q, None, None);
            let bt = ck.bind(&[x], prop, false);
            let beta = ck.local(bt, None, None);
            let ctor = ck.en.t.constant(mk, &[u]);
            let ctor = ck.en.t.apps(ctor, &[alpha, rel, a]);
            let ba = ck.en.t.app(beta, ctor);
            let ht = ck.bind(&[a], ba, false);
            let h = ck.local(ht, None, None);
            let x = ck.local(q, None, None);
            let bx = ck.en.t.app(beta, x);
            ck.bind(&[alpha, rel, beta, h, x], bx, false)
        }
        _ => unreachable!(),
    };
    if !ck.en.t.same_structure(d.ty, expected) {
        return Err("quotient declaration type mismatch".into());
    }
    // `d.ty` is the canonical signature up to binder names: its sort is the
    // typing fact the installed declaration carries.
    ck.infer_sort(d.ty, true)?;
    Ok(())
}
