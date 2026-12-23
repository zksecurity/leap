use super::*;

struct DependencyWalk<'a> {
    terms: &'a Terms,
    byte_array_names: [Option<Name>; 12],
    string_names: [Option<Name>; 3],
    character_names: [Option<Name>; 2],
    seen: FxHashSet<Expr>,
    terms_todo: Vec<Expr>,
    names: Vec<Name>,
}

fn append_known_name(names: &mut Vec<Name>, slot: Option<Name>) {
    if let Some(name) = slot {
        names.push(name);
    }
}

fn append_known_names(names: &mut Vec<Name>, slots: &[Option<Name>]) {
    let mut i = 0;
    while i < slots.len() {
        append_known_name(names, slots[i]);
        i += 1;
    }
}

fn resolve(needed: &mut FxHashSet<Name>, missing: usize, name: Name) -> usize {
    if needed.remove(&name) {
        missing - 1
    } else {
        missing
    }
}

fn resolve_known_name(needed: &mut FxHashSet<Name>, missing: usize, slot: Option<Name>) -> usize {
    match slot {
        Some(name) => resolve(needed, missing, name),
        None => missing,
    }
}

fn record_name(
    walk_names: &mut Vec<Name>,
    seen_names: &mut FxHashSet<Name>,
    needed: &mut FxHashSet<Name>,
    missing: &mut usize,
    name: Name,
) {
    if seen_names.insert(name) {
        *missing = resolve(needed, *missing, name);
        walk_names.push(name);
    }
}

fn record_known_name(
    walk_names: &mut Vec<Name>,
    seen_names: &mut FxHashSet<Name>,
    needed: &mut FxHashSet<Name>,
    missing: &mut usize,
    slot: Option<Name>,
) {
    if let Some(name) = slot {
        record_name(walk_names, seen_names, needed, missing, name);
    }
}

fn record_known_names(
    walk_names: &mut Vec<Name>,
    seen_names: &mut FxHashSet<Name>,
    needed: &mut FxHashSet<Name>,
    missing: &mut usize,
    slots: &[Option<Name>],
) {
    let mut i = 0;
    while i < slots.len() && *missing != 0 {
        record_known_name(walk_names, seen_names, needed, missing, slots[i]);
        i += 1;
    }
}

impl DependencyWalk<'_> {
    /// Append names used by the queued expressions, visiting shared nodes once.
    fn expressions(&mut self) {
        while let Some(e) = self.terms_todo.pop() {
            if !self.seen.insert(e) {
                continue;
            }
            match self.terms.view_node(e) {
                NodeView::Const(n, _) => self.names.push(n),
                NodeView::Proj(n, _, a) => {
                    self.names.push(n);
                    self.terms_todo.push(a);
                }
                NodeView::App(a, b) | NodeView::Pi(a, b) | NodeView::Lam(a, b) => {
                    self.terms_todo.push(a);
                    self.terms_todo.push(b);
                }
                NodeView::Let(a, b, c) => {
                    self.terms_todo.push(a);
                    self.terms_todo.push(b);
                    self.terms_todo.push(c);
                }
                NodeView::ByteArray => append_known_names(&mut self.names, &self.byte_array_names),
                NodeView::Str => {
                    append_known_names(&mut self.names, &self.byte_array_names);
                    append_known_names(&mut self.names, &self.string_names);
                    if !self.terms.str_literal(e).is_empty() {
                        append_known_names(&mut self.names, &self.character_names);
                    }
                }
                // The numeral expansion uses only the allowed native names.
                _ => {}
            }
        }
    }

    /// Walk queued expressions, resolving needed names on discovery and stopping
    /// as soon as every required dependency is accounted for.
    fn expressions_resolving(
        &mut self,
        seen_names: &mut FxHashSet<Name>,
        needed: &mut FxHashSet<Name>,
        missing: &mut usize,
    ) {
        while *missing != 0 && let Some(e) = self.terms_todo.pop() {
            if !self.seen.insert(e) {
                continue;
            }
            match self.terms.view_node(e) {
                NodeView::Const(n, _) => {
                    record_name(&mut self.names, seen_names, needed, missing, n);
                }
                NodeView::Proj(n, _, a) => {
                    record_name(&mut self.names, seen_names, needed, missing, n);
                    self.terms_todo.push(a);
                }
                NodeView::App(a, b) | NodeView::Pi(a, b) | NodeView::Lam(a, b) => {
                    self.terms_todo.push(a);
                    self.terms_todo.push(b);
                }
                NodeView::Let(a, b, c) => {
                    self.terms_todo.push(a);
                    self.terms_todo.push(b);
                    self.terms_todo.push(c);
                }
                NodeView::ByteArray => {
                    record_known_names(&mut self.names, seen_names, needed, missing, &self.byte_array_names);
                }
                NodeView::Str => {
                    record_known_names(&mut self.names, seen_names, needed, missing, &self.byte_array_names);
                    record_known_names(&mut self.names, seen_names, needed, missing, &self.string_names);
                    if *missing != 0 && !self.terms.str_literal(e).is_empty() {
                        record_known_names(&mut self.names, seen_names, needed, missing, &self.character_names);
                    }
                }
                // The numeral expansion uses only the allowed native names.
                _ => {}
            }
        }
    }

    fn recursor_syntax(&mut self, d: &Decl) {
        self.terms_todo.push(d.ty);
        if let Kind::Recursor { rules, .. } = &d.kind {
            let mut i = 0;
            while i < rules.len() {
                self.terms_todo.push(rules[i].rhs);
                i += 1;
            }
        }
    }

    fn declaration_resolving(
        &mut self,
        input: &Input,
        d: &Decl,
        seen_names: &mut FxHashSet<Name>,
        needed: &mut FxHashSet<Name>,
        missing: &mut usize,
    ) {
        self.terms_todo.push(d.ty);
        match &d.kind {
            Kind::Definition { value, .. } => self.terms_todo.push(*value),
            Kind::Inductive { ctors, all, .. } => {
                let mut i = 0;
                while i < ctors.len() && *missing != 0 {
                    record_name(&mut self.names, seen_names, needed, missing, ctors[i]);
                    i += 1;
                }
                i = 0;
                while i < all.len() && *missing != 0 {
                    record_name(&mut self.names, seen_names, needed, missing, all[i]);
                    i += 1;
                }
            }
            Kind::Constructor { induct, .. } => {
                record_name(&mut self.names, seen_names, needed, missing, *induct);
            }
            Kind::Recursor { induct, rules, .. } => {
                record_name(&mut self.names, seen_names, needed, missing, *induct);
                let mut i = 0;
                while i < rules.len() && *missing != 0 {
                    record_name(&mut self.names, seen_names, needed, missing, rules[i].ctor);
                    self.terms_todo.push(rules[i].rhs);
                    i += 1;
                }
            }
            // A quotient primitive rests on `Eq` and, an eliminator, reduces through `Quot.mk`: those `quotient::declare`
            // checked it against, which an import root's view routes.
            Kind::Quot(kind) => {
                if let Some(name) = crate::quotient::prerequisite_of(input, "Eq") {
                    record_name(&mut self.names, seen_names, needed, missing, name);
                }
                if *missing != 0 && matches!(kind.as_str(), "lift" | "ind") {
                    if let Some(name) = crate::quotient::prerequisite_of(input, "Quot.mk") {
                        record_name(&mut self.names, seen_names, needed, missing, name);
                    }
                }
            }
            Kind::Axiom | Kind::Opaque => {}
        }
    }
}

/// Generated recursors may use their block, siblings, native result names,
/// and declarations reachable from the block's formers and constructors.
pub(super) fn check(input: &Input, known: crate::nbe::Known, inds: &[Ind], ctors: &[Ctor], recursors: &[Decl]) -> Result<()> {
    let (native_names, string_names, character_names) = crate::nbe::recursor_dependency_names(known);
    let mut walk = DependencyWalk {
        terms: &input.t, byte_array_names: known.byte_array_names(), string_names, character_names,
        seen: FxHashSet::default(), terms_todo: Vec::new(), names: Vec::new(),
    };
    let mut i = 0;
    while i < recursors.len() {
        walk.recursor_syntax(&recursors[i]);
        i += 1;
    }
    walk.expressions();
    let mut needed = FxHashSet::default();
    let mut missing = 0usize;
    let names = std::mem::take(&mut walk.names);
    i = 0;
    while i < names.len() {
        if needed.insert(names[i]) {
            missing += 1;
        }
        i += 1;
    }
    i = 0;
    while i < native_names.len() {
        missing = resolve_known_name(&mut needed, missing, native_names[i]);
        i += 1;
    }
    i = 0;
    while i < recursors.len() {
        missing = resolve(&mut needed, missing, recursors[i].name);
        i += 1;
    }
    i = 0;
    while i < inds.len() {
        missing = resolve(&mut needed, missing, inds[i].d.name);
        i += 1;
    }
    i = 0;
    while i < ctors.len() {
        missing = resolve(&mut needed, missing, ctors[i].d.name);
        i += 1;
    }
    if missing == 0 {
        return Ok(());
    }
    walk.seen.clear();
    let mut seen_names = FxHashSet::default();
    i = 0;
    while i < inds.len() {
        let name = inds[i].d.name;
        if seen_names.insert(name) {
            walk.names.push(name);
        }
        i += 1;
    }
    i = 0;
    while i < ctors.len() {
        let name = ctors[i].d.name;
        if seen_names.insert(name) {
            walk.names.push(name);
        }
        i += 1;
    }
    let mut next = 0;
    // Expand only as far as necessary to find every generated dependency,
    // resolving each discovered name immediately so we stop as soon as
    // `missing` reaches zero.
    while missing != 0 && next < walk.names.len() {
        let name = walk.names[next];
        next += 1;
        if let Some(d) = input.env.decls().get(&name) {
            walk.declaration_resolving(input, d, &mut seen_names, &mut needed, &mut missing);
            if missing == 0 {
                return Ok(());
            }
            walk.expressions_resolving(&mut seen_names, &mut needed, &mut missing);
        }
    }
    if missing == 0 {
        return Ok(());
    }
    i = 0;
    while i < names.len() {
        let name = names[i];
        if needed.contains(&name) {
            return Err(format!("generated recursor for {} uses {} outside its block dependency closure",
                input.env.names()[inds[0].d.name as usize], input.env.names()[name as usize]).into());
        }
        i += 1;
    }
    Err("generated recursor dependencies are unresolved".into())
}

