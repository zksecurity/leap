use super::*;

struct DependencyWalk<'a> {
    terms: &'a Terms,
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

impl DependencyWalk<'_> {
    /// Append names used by the queued expressions, visiting shared nodes once.
    fn expressions(&mut self) {
        while let Some(e) = self.terms_todo.pop() {
            if !self.seen.insert(e) {
                continue;
            }
            match &self.terms.nodes[e as usize] {
                Node::Const(n, _) => self.names.push(*n),
                Node::Proj(n, _, a) => {
                    self.names.push(*n);
                    self.terms_todo.push(*a);
                }
                Node::App(a, b) | Node::Pi(a, b) | Node::Lam(a, b) => {
                    self.terms_todo.push(*a);
                    self.terms_todo.push(*b);
                }
                Node::Let(a, b, c) => {
                    self.terms_todo.push(*a);
                    self.terms_todo.push(*b);
                    self.terms_todo.push(*c);
                }
                Node::Str(s) => {
                    append_known_names(&mut self.names, &self.string_names);
                    if s.as_str().len() != 0 {
                        append_known_names(&mut self.names, &self.character_names);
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

    fn declaration(&mut self, input: &Input, d: &Decl) {
        self.terms_todo.push(d.ty);
        match &d.kind {
            Kind::Definition { value, .. } => self.terms_todo.push(*value),
            Kind::Inductive { ctors, all, .. } => {
                self.names.extend_from_slice(ctors);
                self.names.extend_from_slice(all);
            }
            Kind::Constructor { induct, .. } => self.names.push(*induct),
            Kind::Recursor { induct, rules, .. } => {
                self.names.push(*induct);
                let mut i = 0;
                while i < rules.len() {
                    self.names.push(rules[i].ctor);
                    self.terms_todo.push(rules[i].rhs);
                    i += 1;
                }
            }
            // A quotient primitive rests on `Eq` and, an eliminator, reduces through `Quot.mk`: those `quotient::declare`
            // checked it against, which an import root's view routes.
            Kind::Quot(kind) => {
                if let Some(name) = crate::quotient::prerequisite_of(input, "Eq") {
                    self.names.push(name);
                }
                if matches!(kind.as_str(), "lift" | "ind") {
                    if let Some(name) = crate::quotient::prerequisite_of(input, "Quot.mk") {
                        self.names.push(name);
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
        terms: &input.t, string_names, character_names,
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
    walk.seen = FxHashSet::default();
    i = 0;
    while i < inds.len() {
        walk.names.push(inds[i].d.name);
        i += 1;
    }
    i = 0;
    while i < ctors.len() {
        walk.names.push(ctors[i].d.name);
        i += 1;
    }
    let mut seen_names = FxHashSet::default();
    let mut next = 0;
    // Expand only as far as necessary to find every generated dependency.
    while missing != 0 && next < walk.names.len() {
        let name = walk.names[next];
        next += 1;
        missing = resolve(&mut needed, missing, name);
        if seen_names.insert(name) {
            if let Some(d) = input.env.decls().get(&name) {
                walk.declaration(input, d);
                walk.expressions();
            }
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

