use crate::storage::{Base, Map, StableHash, mix};
use crate::term::*;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use crate::verified_exclusive::arc_exclusive_mut;
use std::sync::Arc;
#[derive(Clone, Debug)]
pub struct Rule {
    pub ctor: Name,
    pub nfields: usize,
    pub rhs: Expr,
}
#[derive(Clone, Copy, Debug)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[derive(Clone, Debug)]
pub struct InductiveKind {
    pub params: usize,
    pub indices: usize,
    pub ctors: Vec<Name>,
    pub recursive: bool,
    pub reflexive: bool,
    pub nested: usize,
    pub all: Vec<Name>,
    /// The level of the former's result sort, as its block's former check found it.
    pub result: Level,
    /// The level of the former's index sorts (their maximum, `0` without indices), as its block's former check found it.
    pub index: Level,
}
#[derive(Clone, Debug)]
pub struct RecursorKind {
    pub params: usize,
    pub indices: usize,
    pub motives: usize,
    pub minors: usize,
    pub rules: Vec<Rule>,
    pub k: bool,
    pub induct: Name,
}
#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    Definition {
        value: Expr,
        hints: Hints,
    },
    Opaque,
    Inductive(Box<InductiveKind>),
    Constructor {
        induct: Name,
        params: u32,
        fields: u32,
    },
    Recursor(Box<RecursorKind>),
    Quot(Box<String>),
}
/// Source data erased or normalized by the evaluator, retained for exact redeclaration checks.
#[derive(Clone, Debug)]
pub(crate) struct InductiveIdentity {
    pub(crate) params: usize,
    pub(crate) indices: usize,
    pub(crate) ctors: Vec<Name>,
    pub(crate) all: Vec<Name>,
    pub(crate) nested: usize,
    pub(crate) recursive: bool,
    pub(crate) reflexive: bool,
    pub(crate) unsafe_: bool,
}
#[derive(Clone, Debug)]
pub(crate) enum Identity {
    Body {
        value: Expr,
        theorem: bool,
    },
    /// A theorem's structural value fingerprint (`[lo, hi]` for 8-byte alignment).
    Theorem {
        fingerprint: [u64; 2],
    },
    Inductive(Box<InductiveIdentity>),
    Constructor {
        induct: Name,
        params: u32,
        fields: u32,
        unsafe_: bool,
    },
}
impl Identity {
    #[inline]
    pub(crate) fn theorem(fingerprint: u128) -> Self {
        Self::Theorem { fingerprint: [fingerprint as u64, (fingerprint >> 64) as u64] }
    }
    #[inline]
    pub(crate) fn fingerprint_u128(words: [u64; 2]) -> u128 {
        u128::from(words[0]) | (u128::from(words[1]) << 64)
    }
}
#[derive(Clone, Debug)]
pub struct Decl {
    pub name: Name,
    pub params: crate::expr_ast::UniverseArgs,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
    pub partial: bool,
    pub(crate) identity: Option<Arc<Identity>>,
}
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub enum NameKey {
    Root,
    Str(Name, Arc<str>),
    Num(Name, BigUint),
}
/// Compact per-name metadata cached on checking snapshots for O(1) class,
/// delta-rank, and structure queries without hashing or dereferencing `Arc<Decl>`.
#[derive(Clone, Copy, Default)]
pub(crate) struct DeclMeta {
    /// 0=Opaque, 1=Definition, 2=Recursor, 3=Constructor, 4=Inductive,
    /// 5=QuotLift, 6=QuotInd, 7=QuotMk.
    pub(crate) class: u8,
    /// bit 0: declared; bit 1: nonrec_structure; bits 2..4: hints kind (0=opaque, 1=regular, 2=abbrev).
    pub(crate) flags: u8,
    pub(crate) height: u32,
}

/// Snapshot-bound dense declaration and metadata tables, for the maps as they were built from: every write to either
/// map drops them.
pub(crate) struct CheckingCache {
    pub(crate) dense_decls: Option<Vec<Option<Arc<Decl>>>>,
    pub(crate) decl_meta: Option<Vec<DeclMeta>>,
}

/// The leases of a checking snapshot: of its name arenas, and its holds on the two maps under their labels, which the
/// environment counts until they are retired.
#[must_use]
pub(crate) struct SnapshotLease {
    names: crate::verified_arena::ArenaLease,
    name_keys: crate::verified_arena::ArenaLease,
    decls: u64,
    name_map: u64,
}

/// The declarations as a nested generation found them, held under their label until restored or discarded.
#[must_use]
pub(crate) struct SavedDecls {
    map: Arc<Map<Name, Arc<Decl>>>,
    label: u64,
}

#[derive(Default)]
pub struct Environment {
    /// The number of installations of a declaration a spelling can resolve to (`synthetic::is_spelling`).
    pub(crate) synthetic_installs: u64,
    decls: Arc<Map<Name, Arc<Decl>>>,
    names: crate::arena::Arena<Arc<str>>,
    name_map: Arc<Map<Arc<str>, Name>>,
    name_keys: crate::arena::Arena<NameKey>,
    pub(crate) name_intern: Map<NameKey, Name>,
    pub(crate) checking_cache: Option<Arc<CheckingCache>>,
    /// The holders of `decls`' allocations and its current label.
    decls_ledger: MapLedger,
    /// The holders of `name_map`'s allocations and its current label.
    names_ledger: MapLedger,
    /// The last label given to a map of this environment.
    last_label: u64,
    /// The names of the rows written while a record is read ([`Environment::log_writes`]), none otherwise.
    written: Option<Vec<Name>>,
}

/// One map's current label and the holders of its allocations by label: the families an environment issued that
/// share the map as it was under that label. A label with no holder has no entry.
#[derive(Default)]
struct MapLedger {
    label: u64,
    holders: Vec<(u64, usize)>,
}

impl MapLedger {
    /// Whether a family holds the map's current allocation.
    fn held(&self) -> bool {
        self.entry(self.label).is_some()
    }
    /// The position of `label`'s entry.
    fn entry(&self, label: u64) -> Option<usize> {
        let mut i = 0;
        while i < self.holders.len() {
            if self.holders[i].0 == label {
                return Some(i);
            }
            i += 1;
        }
        None
    }
    /// A holder of the current allocation: its label.
    fn hold(&mut self) -> u64 {
        let label = self.label;
        match self.entry(label) {
            Some(i) => self.holders[i].1 = self.holders[i].1.checked_add(1).expect("map holders exhausted"),
            None => self.holders.push((label, 1)),
        }
        label
    }
    /// Release a holder of the allocation under `label`.
    fn release(&mut self, label: u64) {
        let i = self.entry(label).expect("a holder of this map");
        self.holders[i].1 -= 1;
        if self.holders[i].1 == 0 {
            self.holders.swap_remove(i);
        }
    }
}
/// The checking metadata `(class, flags, height)` of a declaration of kind `kind` (`DeclMeta`).
fn classify_decl_meta(kind: &Kind) -> (u8, u8, u32) {
    match kind {
        Kind::Definition { hints, .. } => match *hints {
            Hints::Abbrev => (1, 1 | (2 << 2), 0),
            Hints::Opaque => (1, 1, 0),
            Hints::Regular(h) => (1, 1 | (1 << 2), h),
        },
        Kind::Recursor(_) => (2, 1, 0),
        Kind::Constructor { .. } => (3, 1, 0),
        Kind::Inductive(ind) => {
            if ind.indices == 0 && !ind.recursive && ind.ctors.len() == 1 {
                (4, 1 | 2, 0)
            } else {
                (4, 1, 0)
            }
        }
        Kind::Quot(kind) => {
            let s = kind.as_str();
            if s == "lift" { (5, 1, 0) }
            else if s == "ind" { (6, 1, 0) }
            else if s == "ctor" { (7, 1, 0) }
            else { (0, 1, 0) }
        }
        _ => (0, 1, 0),
    }
}

impl Environment {
    #[inline(always)]
    pub(crate) fn checking_cache(&self) -> Option<&CheckingCache> {
        self.checking_cache.as_deref()
    }
    pub(crate) fn begin_transaction(&mut self) -> crate::check::Result<usize> {
        self.checking_cache = None;
        if self.decls_ledger.held() || self.names_ledger.held() {
            return Err("checkpoint requires exclusive environment maps".into());
        }
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        arc_exclusive_mut(&mut self.decls).begin();
        arc_exclusive_mut(&mut self.name_map).begin();
        self.name_intern.begin();
        Ok(self.names.len())
    }
    pub(crate) fn commit_transaction(&mut self) {
        assert!(!self.decls_ledger.held(), "shared transaction environment");
        arc_exclusive_mut(&mut self.decls).commit();
        assert!(!self.names_ledger.held(), "shared transaction names");
        arc_exclusive_mut(&mut self.name_map).commit();
        self.name_intern.commit();
    }
    pub(crate) fn rollback_transaction(&mut self, names: usize) {
        self.checking_cache = None;
        assert!(!self.decls_ledger.held(), "shared transaction environment");
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.decls).rollback();
        assert!(!self.names_ledger.held(), "shared transaction names");
        self.names_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.name_map).rollback();
        self.name_intern.rollback();
        assert!(
            self.names.freeze() && self.name_keys.freeze(),
            "cannot freeze names"
        );
        assert!(
            self.names.truncate(names) && self.name_keys.truncate(names),
            "cannot rewind names"
        );
    }
    /// The current label of the declarations: a write gives a fresh one.
    #[cfg(test)]
    pub(crate) fn decls_label(&self) -> u64 {
        self.decls_ledger.label
    }
    /// The declarations by name.
    pub fn decls(&self) -> &Map<Name, Arc<Decl>> {
        &self.decls
    }
    /// The display text of each name.
    pub fn names(&self) -> &crate::arena::Arena<Arc<str>> {
        &self.names
    }
    /// The name each display text spells.
    pub fn name_map(&self) -> &Map<Arc<str>, Name> {
        &self.name_map
    }
    /// The structural key of each name.
    pub(crate) fn name_keys(&self) -> &crate::arena::Arena<NameKey> {
        &self.name_keys
    }
    /// One pass of the decoded-page trim over this environment's tables: each table goes to `budget`'s visitor, the
    /// maps as the allocations they are, without a write.
    pub(crate) fn trim_pass(&mut self, budget: &mut crate::parse::pages::Budget) {
        budget.visit(&mut self.names);
        budget.visit(&mut self.name_keys);
        budget.visit(&mut self.name_map);
        budget.visit(&mut self.name_intern);
        budget.visit(&mut self.decls);
    }
    /// Whether `freeze_tables` would refuse: a family holds a map or the name arenas are forked.
    pub(crate) fn held(&self) -> bool {
        self.decls_ledger.held() || self.names_ledger.held() || self.names.leased() || self.name_keys.leased()
    }
    /// The tables a frozen base keeps (`snapshot::freeze`): the name arenas sealed and shared, the maps as they are.
    /// `None` when an arena is forked or a family holds a map: the environment is not quiescent.
    #[allow(clippy::type_complexity)]
    pub(crate) fn freeze_tables(
        &mut self,
    ) -> Option<(Base<Arc<str>>, Base<NameKey>, Map<Arc<str>, Name>, Map<NameKey, Name>, Map<Name, Arc<Decl>>)> {
        if self.decls_ledger.held() || self.names_ledger.held() {
            return None;
        }
        let names = self.names.seal_shared()?;
        let name_keys = self.name_keys.seal_shared()?;
        Some((names, name_keys, (*self.name_map).clone(), self.name_intern.clone(), (*self.decls).clone()))
    }
    /// An environment of tables loaded from a snapshot image: a fresh owner, which no family holds.
    pub(crate) fn from_loaded(
        names: crate::arena::Arena<Arc<str>>,
        name_keys: crate::arena::Arena<NameKey>,
        name_map: Map<Arc<str>, Name>,
        name_intern: Map<NameKey, Name>,
        decls: Map<Name, Arc<Decl>>,
    ) -> Self {
        Self { names, name_keys, name_map: Arc::new(name_map), name_intern, decls: Arc::new(decls), ..Self::default() }
    }
    pub fn new() -> Self {
        let mut e = Self::default();
        e.names.push(Arc::from(""));
        e.name_keys.push(NameKey::Root);
        e.name_intern.insert(NameKey::Root, 0);
        e.name_map_mut().insert(Arc::from(""), 0);
        e
    }
    /// Pre-size name and declaration tables for a fresh export of `nodes` expressions.
    pub(crate) fn reserve_for_export(&mut self, nodes: usize) {
        if self.names.len() > 1 || self.decls.len() > 0 {
            return;
        }
        let names_est = (nodes / 64).max(64);
        let decls_est = (nodes / 128).max(64);
        self.names.reserve(names_est);
        self.name_keys.reserve(names_est);
        self.name_intern.reserve(names_est);
        self.name_map_mut().reserve(names_est);
        self.decls_mut().reserve(decls_est);
    }

    /// Immutable checker view. Structural name records are shared through
    /// the same append-only arena as expressions. Only the parser interns names.
    ///
    /// The snapshot shares the name arenas' bases, which this environment counts until `retire_snapshot` takes the
    /// lease back, once the snapshot and every clone of it are gone.
    pub(crate) fn snapshot_for_checking(&mut self) -> (Arc<Self>, SnapshotLease) {
        assert!(self.names.freeze(), "cannot freeze displayed names");
        assert!(self.name_keys.freeze(), "cannot freeze structural names");
        let checking_cache = Some(self.checking_tables());
        let decls = Arc::clone(&self.decls);
        let name_map = Arc::clone(&self.name_map);
        let (names, names_lease) = self.names.fork_leased();
        let (name_keys, name_keys_lease) = self.name_keys.fork_leased();
        let snapshot = Self {
            synthetic_installs: self.synthetic_installs,
            decls,
            names,
            name_map,
            name_keys,
            name_intern: Map::default(),
            checking_cache,
            decls_ledger: MapLedger { label: self.decls_ledger.label, holders: Vec::new() },
            names_ledger: MapLedger { label: self.names_ledger.label, holders: Vec::new() },
            last_label: self.last_label,
            written: None,
        };
        let lease = SnapshotLease {
            names: names_lease,
            name_keys: name_keys_lease,
            decls: self.decls_ledger.hold(),
            name_map: self.names_ledger.hold(),
        };
        (Arc::new(snapshot), lease)
    }
    /// The dense declaration and metadata tables of the maps as they are now.
    fn checking_tables(&self) -> Arc<CheckingCache> {
        let (dense_decls, decl_meta) = if self.decls.is_local_only() {
            let n_names = self.names.len();
            let mut dense = vec![None; n_names];
            let mut meta = vec![DeclMeta::default(); n_names];
            let mut rows = self.decls.local_entries();
            while let Some((&name, decl)) = rows.next() {
                let idx = name as usize;
                if idx < n_names {
                    let (class, flags, height) = classify_decl_meta(&decl.kind);
                    meta[idx] = DeclMeta {
                        class,
                        flags,
                        height,
                    };
                    dense[idx] = Some(Arc::clone(decl));
                }
            }
            (Some(dense), Some(meta))
        } else {
            (None, None)
        };
        Arc::new(CheckingCache {
            dense_decls,
            decl_meta,
        })
    }
    /// An independent copy of this environment, a fresh owner with its own maps and name arenas under fresh labels,
    /// for tests that write to a copy while the original lives; it has its own checking tables.
    #[cfg(test)]
    pub(crate) fn detached(&self) -> Self {
        let mut names = crate::arena::Arena::default();
        let mut name_keys = crate::arena::Arena::default();
        for i in 0..self.names.len() {
            names.push(self.names[i].clone());
            name_keys.push(self.name_keys[i].clone());
        }
        assert!(names.freeze() && name_keys.freeze());
        let mut copy = Self {
            synthetic_installs: self.synthetic_installs,
            decls: Arc::new((*self.decls).clone()),
            names,
            name_map: Arc::new((*self.name_map).clone()),
            name_keys,
            name_intern: self.name_intern.clone(),
            ..Self::default()
        };
        copy.checking_cache = Some(copy.checking_tables());
        copy
    }
    /// Retire a snapshot whose holders are all gone.
    pub(crate) fn retire_snapshot(&mut self, lease: SnapshotLease) {
        self.names.retire(lease.names);
        self.name_keys.retire(lease.name_keys);
        self.decls_ledger.release(lease.decls);
        self.names_ledger.release(lease.name_map);
    }
    pub fn name(&mut self, s: &str) -> Name {
        if let Some(&n) = self.name_map.get(s) {
            return n;
        }
        let bytes = s.as_bytes();
        let mut n = 0;
        let mut start = 0;
        let mut i = 0;
        while i <= bytes.len() {
            if i == bytes.len() || bytes[i] == b'.' {
                if i > start {
                    n = self.str_name(n, &s[start..i]);
                }
                start = i + 1;
            }
            i += 1;
        }
        n
    }
    pub fn str_name(&mut self, pre: Name, part: &str) -> Name {
        self.intern_name(NameKey::Str(pre, part.into()))
    }
    pub fn num_name(&mut self, pre: Name, num: BigUint) -> Name {
        self.intern_name(NameKey::Num(pre, num))
    }
    /// The structural form of `n`: its prefix and last component.
    pub fn name_key(&self, n: Name) -> &NameKey {
        &self.name_keys[n as usize]
    }
    fn intern_name(&mut self, key: NameKey) -> Name {
        let n = Name::try_from(self.names.len()).expect("name arena exhausted its index type");
        let entry = match self.name_intern.entry(key) {
            crate::storage::Entry::Occupied(found) => return found,
            crate::storage::Entry::Vacant(entry) => entry,
        };
        let (key, entry) = entry.with_key();
        let (pre, part) = match &key {
            NameKey::Root => return 0,
            NameKey::Str(pre, part) => (
                *pre,
                if needs_escape(part) {
                    let mut text = String::new();
                    text.push_str("«");
                    text.push_str(part);
                    text.push_str("»");
                    Arc::<str>::from(text)
                } else {
                    part.clone()
                },
            ),
            NameKey::Num(pre, i) => {
                let mut text = String::from("#");
                push_big_decimal(&mut text, i);
                (*pre, Arc::<str>::from(text))
            }
        };
        let display: Arc<str> = if pre == 0 {
            part
        } else {
            let prefix = &self.names[pre as usize];
            let mut text = String::with_capacity(prefix.len() + 1 + part.len());
            text.push_str(prefix);
            text.push('.');
            text.push_str(&part);
            text.into()
        };
        entry.insert(n);
        self.name_keys.push(key);
        self.names.push(display.clone());
        self.checking_cache = None;
        // A display string names the first structural name interned with it: `«»` quoting does not escape `«` and `»`
        // inside a part, so two names can share a display, and a later one never takes over a spelling.
        if !self.name_map.contains_key(&display) {
            self.name_map_mut().insert(display, n);
        }
        n
    }
    pub fn replace_prefix(&mut self, n: Name, old: Name, new: Name) -> Option<Name> {
        if n == old {
            return Some(new);
        }
        match self.name_keys[n as usize].clone() {
            NameKey::Root => None,
            NameKey::Str(pre, s) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.str_name(pre, &s))
            }
            NameKey::Num(pre, i) => {
                let pre = self.replace_prefix(pre, old, new)?;
                Some(self.num_name(pre, i))
            }
        }
    }
    /// Lean's `Name.appendAfter` extends the base of a macro-scoped name.
    pub fn append_after(&mut self, n: Name, suffix: &str) -> Name {
        let mut tail = n;
        while let NameKey::Num(pre, _) = self.name_key(tail) {
            tail = *pre;
        }
        let mut base = n;
        if let NameKey::Str(pre, s) = self.name_key(tail)
            && s.as_ref() == "_hyg"
        {
            let mut p = *pre;
            loop {
                match self.name_key(p) {
                    NameKey::Str(pre, s) if s.as_ref() == "_@" => {
                        base = *pre;
                        break;
                    }
                    NameKey::Str(pre, _) | NameKey::Num(pre, _) => p = *pre,
                    NameKey::Root => break,
                }
            }
        }
        let out = match self.name_key(base).clone() {
            NameKey::Str(pre, s) => {
                let mut text = String::with_capacity(s.len() + suffix.len());
                text.push_str(&s);
                text.push_str(suffix);
                self.str_name(pre, &text)
            }
            _ => self.str_name(base, suffix),
        };
        if base == n || tail == n {
            return out;
        }
        self.replace_prefix(n, base, out).expect("macro scope prefix")
    }
    /// The installed family whose block generates a recursor named `n`: `I` for `I.rec`, and for `I.rec_k` the
    /// block's first family `I` when `k` is at most its number of nested auxiliaries. The name belongs to that
    /// block's package also when an export omits the recursor, so [`Environment::taken`] counts it.
    pub(crate) fn recursor_family(&self, n: Name) -> Option<Name> {
        let NameKey::Str(family, part) = &self.name_keys[n as usize] else {
            return None;
        };
        let bytes = part.as_bytes();
        if bytes.len() < 3 || bytes[0] != b'r' || bytes[1] != b'e' || bytes[2] != b'c' {
            return None;
        }
        let slot = if bytes.len() == 3 {
            0
        } else {
            if bytes[3] != b'_' || bytes.len() == 4 || bytes[4] == b'0' {
                return None;
            }
            let mut val = 0usize;
            let mut bi = 4;
            while bi < bytes.len() {
                let b = bytes[bi];
                if !b.is_ascii_digit() {
                    return None;
                }
                val = val.checked_mul(10)?.checked_add((b - b'0') as usize)?;
                bi += 1;
            }
            val
        };
        let Kind::Inductive(ind) = &self.decls.get(family)?.kind else {
            return None;
        };
        (slot == 0 || (ind.all.first() == Some(family) && slot <= ind.nested)).then_some(*family)
    }
    /// Whether a fresh declaration cannot have name `n`: a declaration has it, or it is a generated recursor name
    /// of an installed block ([`Environment::recursor_family`]).
    pub(crate) fn taken(&self, n: Name) -> bool {
        self.decls.contains_key(&n) || self.recursor_family(n).is_some()
    }
    pub fn has_root(&self, mut n: Name, root: &str) -> bool {
        loop {
            match &self.name_keys[n as usize] {
                NameKey::Str(0, s) => return s.as_ref() == root,
                NameKey::Str(pre, _) | NameKey::Num(pre, _) => n = *pre,
                NameKey::Root => return false,
            }
        }
    }
    pub fn same_name(&self, n: Name, other: &Self, m: Name) -> bool {
        match (&self.name_keys[n as usize], &other.name_keys[m as usize]) {
            (NameKey::Root, NameKey::Root) => true,
            (NameKey::Str(p, a), NameKey::Str(q, b)) => a == b && self.same_name(*p, other, *q),
            (NameKey::Num(p, a), NameKey::Num(q, b)) => a == b && self.same_name(*p, other, *q),
            _ => false,
        }
    }
    #[inline(always)]
    pub fn get(&self, n: Name) -> crate::check::Result<&Decl> {
        if let Some(dense) = self.checking_cache().and_then(|c| c.dense_decls.as_deref()) {
            return dense
                .get(n as usize)
                .and_then(|d| d.as_deref())
                .ok_or_else(|| self.unknown_constant(n));
        }
        self.decls
            .get(&n)
            .map(Arc::as_ref)
            .ok_or_else(|| self.unknown_constant(n))
    }
    #[inline(always)]
    pub(crate) fn contains_decl(&self, n: Name) -> bool {
        if let Some(meta) = self.checking_cache().and_then(|c| c.decl_meta.as_deref()) {
            return meta.get(n as usize).is_some_and(|m| m.flags & 1 != 0);
        }
        self.decls.contains_key(&n)
    }
    pub(crate) fn unknown_constant(&self, n: Name) -> crate::error::Error {
        let message = match self.names.try_get(n as usize) {
            Some(name) => format!("unknown constant {name}"),
            None => format!("unknown constant handle {n}"),
        };
        crate::error::Error::structured(crate::error::KernelException::UnknownConstant { name: n }, message)
    }
    pub fn insert(&mut self, d: Decl) -> crate::check::Result<()> {
        self.insert_arc(Arc::new(d))
    }
    pub(crate) fn insert_arc(&mut self, d: Arc<Decl>) -> crate::check::Result<()> {
        if d.name == 0 {
            return Err("a declaration cannot have the anonymous name".into());
        }
        if self.decls.contains_key(&d.name) {
            return Err(crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.names[d.name as usize])));
        }
        self.checking_cache = None;
        if crate::synthetic::is_spelling(self, d.name) {
            self.synthetic_installs += 1;
        }
        self.put(d);
        Ok(())
    }
    /// Write row `d`, new or in place of the row of its name.
    pub(crate) fn put(&mut self, d: Arc<Decl>) {
        if let Some(written) = &mut self.written {
            written.push(d.name);
        }
        self.decls_mut().insert(d.name, d);
    }
    /// Note the names of the rows written from now on, until [`Environment::take_writes`].
    pub(crate) fn log_writes(&mut self) {
        assert!(self.written.replace(Vec::new()).is_none(), "nested write logs");
    }
    /// The names of the rows written since [`Environment::log_writes`], which stops noting them.
    pub(crate) fn take_writes(&mut self) -> Vec<Name> {
        self.written.take().expect("a write log")
    }
    /// Release the ingest-only name interning table once no more names will be
    /// interned into this environment (used by one-shot CLI checking before workers start).
    pub(crate) fn drop_intern_for_checking(&mut self) {
        self.name_intern = Map::default();
    }
    pub(crate) fn replace_view_declaration(&mut self, d: Arc<Decl>) {
        self.checking_cache = None;
        assert!(!self.decls_ledger.held(), "shared module environment");
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        arc_exclusive_mut(&mut self.decls).insert(d.name, d);
    }
    /// The declarations for a write: under a fresh label, so the checking cache and the holders of the map as it was
    /// keep to it; when a holder still shares the allocation, the write goes to a copy.
    pub(crate) fn decls_mut(&mut self) -> &mut Map<Name, Arc<Decl>> {
        self.checking_cache = None;
        self.decls_ledger.label = fresh_label(&mut self.last_label);
        Arc::make_mut(&mut self.decls)
    }
    /// The display-name map for a write, as `decls_mut`.
    pub(crate) fn name_map_mut(&mut self) -> &mut Map<Arc<str>, Name> {
        self.checking_cache = None;
        self.names_ledger.label = fresh_label(&mut self.last_label);
        Arc::make_mut(&mut self.name_map)
    }
    /// The declarations as they are, kept while a nested generation writes its own (`restore_decls`, `discard_decls`).
    pub(crate) fn save_decls(&mut self) -> SavedDecls {
        let label = self.decls_ledger.hold();
        SavedDecls { map: Arc::clone(&self.decls), label }
    }
    /// Make the saved declarations current again, under their own label, and release the save.
    pub(crate) fn restore_decls(&mut self, saved: SavedDecls) {
        let SavedDecls { map, label } = saved;
        self.checking_cache = None;
        self.decls = map;
        self.decls_ledger.label = label;
        self.decls_ledger.release(label);
    }
    /// Release a save, keeping the declarations as they are now.
    pub(crate) fn discard_decls(&mut self, saved: SavedDecls) {
        let SavedDecls { map, label } = saved;
        drop(map);
        self.decls_ledger.release(label);
    }
}

/// Append the canonical decimal digits of a 64-bit unsigned integer.
pub fn push_decimal(text: &mut String, n: u64) {
    if n >= 10 {
        push_decimal(text, n / 10);
    }
    push_digit(text, (n % 10) as usize);
}

/// Append the canonical decimal digits of an arbitrary-size name component.
fn push_big_decimal(text: &mut String, n: &BigUint) {
    if let Some(small) = n.to_u64() {
        push_decimal(text, small);
        return;
    }
    let mut n = n.clone();
    let mut digits = Vec::new();
    let ten = BigUint::from(10u32);
    while n >= ten {
        let digit = (n.clone() % ten.clone()).to_u32().unwrap() as u8;
        digits.push(digit);
        n = n / ten.clone();
    }
    push_digit(text, n.to_u32().unwrap() as usize);
    push_reversed_digits(text, digits);
}

fn push_reversed_digits(text: &mut String, digits: Vec<u8>) {
    for digit in digits.into_iter().rev() {
        push_digit(text, digit as usize);
    }
}

fn push_digit(text: &mut String, digit: usize) {
    text.push_str(&"0123456789"[digit..digit + 1]);
}

/// Whether a name component is displayed between « and »: when it is empty,
/// starts with `#`, or contains `.`, `«` or `»`. UTF-8 encodes « as C2 AB and
/// » as C2 BB, and C2 starts a character wherever it occurs.
fn needs_escape(part: &str) -> bool {
    let b = part.as_bytes();
    if b.is_empty() || b[0] == b'#' {
        return true;
    }
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'.'
            || (b[i] == 0xC2 && i + 1 < b.len() && (b[i + 1] == 0xAB || b[i + 1] == 0xBB))
        {
            return true;
        }
        i += 1;
    }
    false
}

/// A label not given before by the environment whose last label is `last`.
fn fresh_label(last: &mut u64) -> u64 {
    *last = last.checked_add(1).expect("map labels exhausted");
    *last
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn declarations_cannot_have_the_anonymous_name() {
        let mut env = Environment::new();
        let error = env
            .insert(Decl {
                name: 0,
                params: crate::expr_ast::UniverseArgs::new(Vec::new()),
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap_err();
        assert!(error.to_string().contains("anonymous name"), "{error}");
    }
    #[test]
    fn checking_snapshots_share_maps_until_a_writer_needs_them() {
        let mut env = Environment::new();
        let first = env.name("first");
        env.insert(Decl {
            name: first,
            params: crate::expr_ast::UniverseArgs::new(Vec::new()),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        assert!(Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        let second = env.name("second");
        env.insert(Decl {
            name: second,
            params: crate::expr_ast::UniverseArgs::new(Vec::new()),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert!(!Arc::ptr_eq(&env.decls, &snapshot.decls));
        assert!(!Arc::ptr_eq(&env.name_map, &snapshot.name_map));
        assert!(snapshot.decls.get(&second).is_none());
        assert!(snapshot.name_map.get("second").is_none());
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
        let decls = Arc::as_ptr(&env.decls);
        let names = Arc::as_ptr(&env.name_map);
        let third = env.name("third");
        env.insert(Decl {
            name: third,
            params: crate::expr_ast::UniverseArgs::new(Vec::new()),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        assert_eq!(Arc::as_ptr(&env.decls), decls);
        assert_eq!(Arc::as_ptr(&env.name_map), names);
    }
    #[test]
    fn decimal_name_components_preserve_display_and_lookup() {
        let mut env = Environment::new();
        let prefix = env.name("prefix");
        for n in [0, 1, 9, 10, 99, 100, u64::MAX] {
            let mut text = String::from("suffix");
            push_decimal(&mut text, n);
            assert_eq!(text, format!("suffix{n}"));
        }
        for digits in [
            "0",
            "9",
            "10",
            "18446744073709551615",
            "18446744073709551616",
            "12345678901234567890123456789012345678901234567890",
        ] {
            let number = BigUint::parse_bytes(digits.as_bytes(), 10).unwrap();
            let name = env.num_name(prefix, number);
            let display = format!("prefix.#{digits}");
            assert_eq!(env.names[name as usize].as_ref(), display);
            assert_eq!(env.name_map.get(display.as_str()), Some(&name));
        }
        for component in ["", "#0", "a.b", "«x»", "α"] {
            let name = env.str_name(prefix, component);
            let display = if needs_escape(component) {
                format!("prefix.«{component}»")
            } else {
                format!("prefix.{component}")
            };
            assert_eq!(env.names[name as usize].as_ref(), display);
            let appended = env.append_after(name, "42");
            assert_eq!(appended, env.str_name(prefix, &format!("{component}42")));
        }
    }
    #[test]
    fn append_after_preserves_macro_scope_components() {
        let mut env = Environment::new();
        let field = env.name("a");
        let hypothesis = env.name("a_ih");
        let scoped = |env: &mut Environment, base| {
            let at = env.str_name(base, "_@");
            let imported = env.str_name(at, "Imported");
            let imported = env.num_name(imported, 42u8.into());
            let context = env.str_name(imported, "_internal");
            let marker = env.str_name(context, "_hyg");
            env.num_name(marker, 0u8.into())
        };
        let name = scoped(&mut env, field);
        let expected = scoped(&mut env, hypothesis);
        assert_eq!(env.append_after(name, "_ih"), expected);
        let ordinary = env.name("a._@.field");
        let ordinary_expected = env.name("a._@.field_ih");
        assert_eq!(env.append_after(ordinary, "_ih"), ordinary_expected);
    }
    #[test]
    fn immutable_name_snapshots_preserve_structural_identity() {
        let mut env = Environment::new();
        let a = env.name("a");
        let text = env.str_name(a, "#0");
        let numeric = env.num_name(a, 0u8.into());
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        let _new = env.name("later.added");
        assert!(snapshot.same_name(text, &env, text));
        assert!(snapshot.same_name(numeric, &env, numeric));
        assert!(!snapshot.same_name(text, &env, numeric));
        assert_eq!(snapshot.names.len(), 4);
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
        let (snapshot, snapshot_lease) = env.snapshot_for_checking();
        assert_eq!(
            snapshot.name_map.get("later.added"),
            env.name_map.get("later.added")
        );
        drop(snapshot);
        env.retire_snapshot(snapshot_lease);
    }
    #[test]
    fn name_components_are_distinct() {
        let mut e = Environment::new();
        let flat = e.str_name(0, "a.b");
        let path = e.name("a.b");
        assert_ne!(flat, path);
        let a = e.name("a");
        let number = e.num_name(a, 0u8.into());
        let text = e.str_name(a, "#0");
        assert_ne!(number, text);
        assert_eq!(path, e.str_name(a, "b"));
    }
    /// The label supply is checked: a write that would need a label past the last one panics.
    #[test]
    #[should_panic(expected = "map labels exhausted")]
    fn map_labels_are_checked_when_exhausted() {
        let mut env = Environment::new();
        env.last_label = u64::MAX;
        env.decls_mut();
    }

    /// A checking snapshot keeps its tables and its declarations while the environment it was taken from writes: the
    /// write goes to a copy under a fresh label, which the snapshot's lease does not hold.
    #[test]
    fn a_checking_snapshot_keeps_its_tables_across_writes_of_its_environment() {
        let mut env = Environment::new();
        let (a, b) = (env.name("A"), env.name("B"));
        let axiom = |name| Decl { name, params: crate::expr_ast::UniverseArgs::new(Vec::new()), ty: 0, kind: Kind::Axiom, unsafe_: false, partial: false, identity: None };
        env.insert(axiom(a)).unwrap();
        let (snapshot, lease) = env.snapshot_for_checking();
        env.insert(axiom(b)).unwrap();
        assert!(snapshot.checking_cache().is_some());
        assert!(snapshot.contains_decl(a) && !snapshot.contains_decl(b));
        assert!(env.contains_decl(a) && env.contains_decl(b));
        // The declarations went to a copy, but the snapshot still shares the name map: a checkpoint refuses until the
        // snapshot is gone and retired.
        assert!(env.begin_transaction().is_err());
        drop(snapshot);
        env.retire_snapshot(lease);
        assert!(env.begin_transaction().is_ok());
    }
    #[test]
    fn snapshot_cache_invalidates_when_decls_are_mutated() {
        let mut env = Environment::new();
        let a = env.name("A");
        let b = env.name("B");
        env.insert(Decl {
            name: a,
            params: crate::expr_ast::UniverseArgs::new(Vec::new()),
            ty: 0,
            kind: Kind::Axiom,
            unsafe_: false,
            partial: false,
            identity: None,
        })
        .unwrap();
        let mut snap = env.detached();
        assert!(snap.checking_cache().is_some());
        assert!(snap.contains_decl(a) && !snap.contains_decl(b));
        // A write that replaces the declarations invalidates the copy's cache.
        *snap.decls_mut() = Map::default();
        assert!(snap.checking_cache().is_none());
        assert!(!snap.contains_decl(a) && snap.get(a).is_err());
        // `insert` on a snapshot invalidates the snapshot cache too.
        let mut snap2 = env.detached();
        snap2
            .insert(Decl {
                name: b,
                params: crate::expr_ast::UniverseArgs::new(Vec::new()),
                ty: 0,
                kind: Kind::Axiom,
                unsafe_: false,
                partial: false,
                identity: None,
            })
            .unwrap();
        assert!(snap2.checking_cache().is_none());
        assert!(snap2.contains_decl(a) && snap2.contains_decl(b));
        drop((snap, snap2));

        // `replace_view_declaration` inside a transaction and rollback keep snapshots consistent.
        let cp = env.begin_transaction().unwrap();
        let replaced = Arc::new(Decl {
            name: a,
            params: crate::expr_ast::UniverseArgs::new(Vec::new()),
            ty: 0,
            kind: Kind::Opaque,
            unsafe_: true,
            partial: false,
            identity: None,
        });
        env.replace_view_declaration(replaced);
        let (snap_tx, snap_tx_lease) = env.snapshot_for_checking();
        assert!(snap_tx.get(a).unwrap().unsafe_);
        assert!(matches!(snap_tx.get(a).unwrap().kind, Kind::Opaque));
        drop(snap_tx);
        env.retire_snapshot(snap_tx_lease);
        env.rollback_transaction(cp);
        let (snap_rb, snap_rb_lease) = env.snapshot_for_checking();
        assert!(!snap_rb.get(a).unwrap().unsafe_);
        assert!(matches!(snap_rb.get(a).unwrap().kind, Kind::Axiom));
        drop(snap_rb);
        env.retire_snapshot(snap_rb_lease);
    }
    #[test]
    fn a_display_keeps_the_first_name_interned_with_it() {
        let mut env = Environment::new();
        let a = env.str_name(0, "«a");
        let first = env.str_name(a, "b»");
        let second = env.str_name(0, "«a».«b»");
        assert_ne!(first, second);
        assert_eq!(env.names()[first as usize], env.names()[second as usize]);
        assert_eq!(env.name_map()[&env.names()[second as usize]], first);
    }
    #[test]
    fn decl_and_identity_layouts_stay_compact() {
        assert!(std::mem::size_of::<Kind>() <= 16, "Kind={}", std::mem::size_of::<Kind>());
        assert!(std::mem::size_of::<Decl>() <= 48, "Decl={}", std::mem::size_of::<Decl>());
        assert!(std::mem::size_of::<Identity>() <= 24, "Identity={}", std::mem::size_of::<Identity>());
    }
}

impl StableHash for NameKey {
    fn stable_hash(&self) -> u32 {
        let mut h = match self {
            Self::Root => return 0,
            Self::Str(pre, _) => mix(1, *pre as u64),
            Self::Num(pre, _) => mix(2, *pre as u64),
        };
        match self {
            Self::Str(_, s) => {
                for &b in s.as_bytes() {
                    h = mix(h, b as u64);
                }
            }
            Self::Num(_, n) => {
                for word in n.to_u32_digits() {
                    h = mix(h, word as u64);
                }
            }
            Self::Root => unreachable!(),
        }
        (h >> 32) as u32
    }
}
