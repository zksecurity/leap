//! Release-time comparison of the toolchain a program is elaborated against with
//! the one its C code will link to. Compare by owner and exact Lean name. A jump
//! has no callers outside its function, but a lifted lambda does, so its capture
//! slots must stay in order even when their representations agree.
#![forbid(unsafe_code)]
use super::super::{Meta, core_module, env::SPEC_CACHE_EXT, runtime_search_path, set_imports, toolchain_images};
use super::{Sym, same};
use lean_rt::images::Images;
use lean_rt::obj::{Obj, Ref};
use lean_rt::region::{Region, module_data};
use lean_rt::views::LcnfSignature;
use rustc_hash::FxHashMap;
use std::collections::BTreeSet;

type Entries = FxHashMap<String, Vec<Ref<'static>>>;

fn entries(private: Region, cold: Option<Region>, ir: Region) -> Entries {
    let mut result = Entries::default();
    for part in [Some(private), cold, Some(ir)].into_iter().flatten() {
        for (ext, rows) in Images::index_entries(part.root().field(module_data::ENTRIES)) {
            result.entry(ext).or_default().push(rows);
        }
    }
    result
}

fn by_name(entries: &Entries, ext: &str, field: usize) -> FxHashMap<Sym<'static>, Ref<'static>> {
    let mut result = FxHashMap::default();
    for &xs in entries.get(ext).into_iter().flatten() {
        for i in 0..xs.array_size() {
            let item = xs.array_get(i);
            let name = Sym::of(item.field(field));
            // LCNF.findExtEntry? gives entries in the IR priority over
            // private entries of the same name. The two can differ.
            result.insert(name, item);
        }
    }
    result
}

fn same_signature(a: Ref<'_>, b: Ref<'_>) -> bool {
    let a = a.downcast::<LcnfSignature>().expect("impure signature");
    let b = b.downcast::<LcnfSignature>().expect("impure signature");
    same(a.type_().erase(), b.type_().erase())
        && a.params().len() == b.params().len()
        && a.params()
            .iter()
            .zip(b.params().iter())
            .all(|(x, y)| x.borrow() == y.borrow() && same(x.type_().erase(), y.type_().erase()))
}

pub fn compare(stock: &std::path::Path) {
    let path = runtime_search_path().expect("LEAP_TOOLCHAIN");
    let names: Vec<_> = toolchain_images(&path).into_iter().map(|(name, _)| name).collect();
    set_imports(&names);
    // Expression equality can consult the elaborator for universe levels.
    let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
        crate::env::Store::empty(),
        crate::env::Env::new(Vec::new()),
        crate::info::Info::default(),
    ));
    let mut layer = Meta::enter(&mut elab).expect("compiler");
    let rt = &mut layer.rt;
    let images = rt.host.im.clone();
    let kit = Images::new(vec![stock.join("lib/lean")]);
    let canon = rt.find_str("Leap.canonIRDecl").expect("Leap.canonIRDecl");
    let mangle = rt.find_str("Lean.Name.mangle").expect("Lean.Name.mangle");
    let mut mismatches = BTreeSet::new();
    let mut checked = 0;
    for (i, module) in images.modules().iter().enumerate() {
        let owner = lean_rt::name::to_string(module.name);
        if !core_module(&owner) {
            continue;
        }
        let private = images.olean(i).unwrap()[2];
        let ours = entries(private, images.cold_olean(i).map(|p| p[2]), module.ir);
        let private = kit
            .find_olean(&owner)
            .unwrap()
            .unwrap_or_else(|| panic!("no stock module {owner}"))[2];
        let stock = entries(private, None, kit.find_ir(&owner).unwrap().unwrap_or(private));
        for (ext, reason, field) in [
            ("Lean.Compiler.LCNF.impureSigExt", "signature", 0),
            ("Lean.IR.declMapExt", "body", 0),
            (SPEC_CACHE_EXT, "specialization", 1),
            ("Lean.regularInitAttr", "init", 0),
            ("Lean.builtinInitAttr", "builtin-init", 0),
            ("Lean.exportAttr", "export", 0),
            ("Lean.externAttr", "extern", 0),
        ] {
            let left = by_name(&ours, ext, field);
            let right = by_name(&stock, ext, field);
            if reason == "signature" {
                checked += left.len();
            }
            for &name in right.keys().filter(|n| !left.contains_key(*n)) {
                let symbol = rt
                    .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
                    .expect("symbol");
                mismatches.insert(format!("{owner}\t{}\tstock-only-{reason}", symbol.borrow().str()));
            }
            for (&name, &a) in &left {
                let why = if let Some(&b) = right.get(&name) {
                    if reason == "signature" {
                        if same_signature(a, b) {
                            continue;
                        }
                    } else if ext == SPEC_CACHE_EXT {
                        // Specialize.Cache uses Lean's BEq Expr. Binder labels
                        // and binder info are not part of a specialization key.
                        let key = |entry: Ref<'static>| entry.field(0).downcast().expect("specialization key");
                        if super::super::terms::expr_eq(rt, key(a), key(b), false).expect("compare keys") {
                            continue;
                        }
                    } else if same(a, b) {
                        continue;
                    } else if reason == "body" {
                        let mut normalize = |d: Ref<'_>| rt.call_objs(canon, vec![d.to_owned()]).expect("canonical IR");
                        if same(normalize(a).borrow(), normalize(b).borrow()) {
                            continue;
                        }
                    }
                    reason.to_owned()
                } else {
                    format!("missing-{reason}")
                };
                let symbol = rt
                    .call_objs(mangle, vec![name.0.erase().to_owned(), Obj::string("l_")])
                    .expect("symbol");
                mismatches.insert(format!("{owner}\t{}\t{why}", symbol.borrow().str()));
            }
        }
    }
    assert!(checked > 0, "no core signatures");
    eprintln!("checked {checked} signatures");
    for row in mismatches {
        println!("{row}");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::view::{Array, List};
    use lean_rt::views::{Expr, LcnfParam, Name};

    #[test]
    fn a_borrow_bit_is_part_of_the_calling_convention() {
        let signature = |borrow| {
            let name = Obj::<Name>::of_str("value");
            let ty = Obj::<Expr>::const_impl(
                0,
                Obj::<Name>::of_str("object"),
                Obj::<List<_>>::list_of(std::iter::empty()),
            );
            let param = Obj::<LcnfParam>::new(name.clone(), name.clone(), ty.clone(), borrow);
            Obj::<LcnfSignature>::new(
                name,
                Obj::<List<_>>::list_of(std::iter::empty()),
                ty,
                Obj::<Array<_>>::array_of(std::iter::once(param)),
                true,
            )
            .erase()
        };
        let owned = signature(false);
        assert!(same_signature(owned.borrow(), signature(false).borrow()));
        assert!(!same_signature(owned.borrow(), signature(true).borrow()));
    }
}
