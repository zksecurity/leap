//! Interned universe levels and level lists.
use crate::name::{MapPrefix, MapVec, Name, Names, Part};
use rustc_hash::FxHashMap;

/// The order of universe metavariables `Level.normLt` sorts by: Lean compares their names.
pub type MVarLt<'a> = &'a dyn Fn(u32, u32) -> bool;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Level(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LNode {
    Zero,
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
    Param(Name),
    MVar(u32),
}

/// An interned list of levels; 0 is the empty list.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Levels(pub u32);

pub const HAS_MVAR: u8 = 1;
pub const HAS_PARAM: u8 = 2;

type LevelVec<T> = MapVec<T, { u32::MAX as usize + 1 }>;

struct LevelPrefix {
    nodes: MapPrefix<LNode>,
    flags: MapPrefix<u8>,
    lists: MapPrefix<(u32, u32)>,
    list_data: MapPrefix<Level>,
    list_flags: MapPrefix<u8>,
}

impl LevelPrefix {
    fn level(&self, index: usize) -> Option<(LNode, u8)> {
        Some((*self.nodes.as_slice().get(index)?, self.flags.as_slice()[index]))
    }

    fn list(&self, index: usize) -> Option<(&[Level], u8)> {
        let (start, len) = *self.lists.as_slice().get(index)?;
        Some((&self.list_data.as_slice()[start as usize..(start + len) as usize], self.list_flags.as_slice()[index]))
    }
}

/// Stable levels and level lists at one compiler input boundary.
pub(crate) struct PublishedLevels {
    base: LevelPrefix,
    persisted: LevelPrefix,
}

impl PublishedLevels {
    pub(crate) fn level(&self, level: Level) -> Option<(LNode, u8)> {
        if level.0 < PERSIST_BASE {
            self.base.level(level.0 as usize)
        } else {
            self.persisted.level((level.0 - PERSIST_BASE) as usize)
        }
    }

    pub(crate) fn list(&self, levels: Levels) -> Option<(&[Level], u8)> {
        if levels.0 < PERSIST_BASE {
            self.base.list(levels.0 as usize)
        } else {
            self.persisted.list((levels.0 - PERSIST_BASE) as usize)
        }
    }
}

pub struct LevelStore {
    nodes: LevelVec<LNode>,
    flags: LevelVec<u8>,
    map: std::cell::RefCell<FxHashMap<LNode, Level>>,
    lists: LevelVec<(u32, u32)>,
    list_data: LevelVec<Level>,
    list_flags: LevelVec<u8>,
    list_map: std::cell::RefCell<FxHashMap<Box<[Level]>, Levels>>,
    /// Checkpoint for per-declaration truncation.
    base: (usize, usize, usize),
    /// The persistent segment, with ids from `PERSIST_BASE`, kept across declarations.
    pnodes: LevelVec<LNode>,
    pflags: LevelVec<u8>,
    plists: LevelVec<(u32, u32)>,
    plist_data: LevelVec<Level>,
    plist_flags: LevelVec<u8>,
    /// Whether a level without metavariables, and a list of lasting levels, are made in the persistent segment
    /// ([`LevelStore::persist_closed`]).
    closed_persisted: bool,
}

const PERSIST_BASE: u32 = crate::expr::PERSIST_BASE;

impl Default for LevelStore {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelStore {
    pub const ZERO: Level = Level(0);
    pub fn new() -> Self {
        let mut s = LevelStore {
            nodes: LevelVec::default(),
            flags: LevelVec::default(),
            map: std::cell::RefCell::default(),
            lists: LevelVec::default(),
            list_data: LevelVec::default(),
            list_flags: LevelVec::default(),
            list_map: std::cell::RefCell::default(),
            base: (0, 0, 0),
            pnodes: LevelVec::default(),
            pflags: LevelVec::default(),
            plists: LevelVec::default(),
            plist_data: LevelVec::default(),
            plist_flags: LevelVec::default(),
            closed_persisted: false,
        };
        s.lists.push((0, 0));
        s.list_flags.push(0);
        s.mk(LNode::Zero);
        s.list_map.get_mut().insert(Box::new([]), Levels(0));
        s.checkpoint();
        s
    }
    pub fn mk(&mut self, n: LNode) -> Level {
        if let Some(&l) = self.map.get_mut().get(&n) {
            return l;
        }
        if self.closed_persisted && self.node_flags(n) & HAS_MVAR == 0 {
            return self.intern_persisted_shared(n).expect("persistent level segment full");
        }
        let f = self.node_flags(n);
        let l = Level(self.nodes.len() as u32);
        self.nodes.push(n);
        self.flags.push(f);
        self.map.get_mut().insert(n, l);
        l
    }
    fn node_flags(&self, n: LNode) -> u8 {
        match n {
            LNode::Zero => 0,
            LNode::Succ(a) => self.flags(a),
            LNode::Max(a, b) | LNode::IMax(a, b) => self.flags(a) | self.flags(b),
            LNode::Param(_) => HAS_PARAM,
            LNode::MVar(_) => HAS_MVAR,
        }
    }
    /// Lean's `Level.hash` (its `Level.Data`'s low 32 bits). A metavariable's is of its native id, since native level
    /// metavariables have no Lean name.
    pub fn lean_hash(&self, names: &Names, l: Level) -> u64 {
        use lean_rt::name::mix_hash;
        let h = match self.get(l) {
            LNode::Zero => 2221,
            LNode::MVar(i) => mix_hash(2237, mix_hash(0, i as u64)),
            LNode::Param(n) => mix_hash(2239, names.lean_hash(n)),
            LNode::Succ(a) => mix_hash(2243, self.lean_hash(names, a)),
            LNode::Max(a, b) => mix_hash(2251, mix_hash(self.lean_hash(names, a), self.lean_hash(names, b))),
            LNode::IMax(a, b) => mix_hash(2267, mix_hash(self.lean_hash(names, a), self.lean_hash(names, b))),
        };
        h as u32 as u64
    }
    #[inline]
    pub fn get(&self, l: Level) -> LNode {
        if l.0 < PERSIST_BASE { self.nodes[l.0 as usize] } else { self.pget(l) }
    }
    #[inline]
    pub fn flags(&self, l: Level) -> u8 {
        if l.0 < PERSIST_BASE { self.flags[l.0 as usize] } else { self.pflags_of(l) }
    }
    #[cold]
    #[inline(never)]
    fn pget(&self, l: Level) -> LNode {
        self.pnodes[(l.0 - PERSIST_BASE) as usize]
    }
    #[cold]
    #[inline(never)]
    fn pflags_of(&self, l: Level) -> u8 {
        self.pflags[(l.0 - PERSIST_BASE) as usize]
    }
    /// Whether `l` outlives the declaration: made before the checkpoint, or persisted.
    pub fn is_lasting(&self, l: Level) -> bool {
        (l.0 as usize) < self.base.0 || l.0 >= PERSIST_BASE
    }
    /// `l` copied into the persistent segment (its subterms first); `None` when the segment is full.
    /// Levels with metavariables are per-declaration and must not be persisted.
    pub fn persist(&mut self, l: Level) -> Option<Level> {
        assert!(!self.has_mvar(l), "persisting a level with metavariables");
        if self.is_lasting(l) {
            return Some(l);
        }
        let n = match self.get(l) {
            LNode::Succ(a) => LNode::Succ(self.persist(a)?),
            LNode::Max(a, b) => LNode::Max(self.persist(a)?, self.persist(b)?),
            LNode::IMax(a, b) => LNode::IMax(self.persist(a)?, self.persist(b)?),
            n => n,
        };
        if let Some(&p) = self.map.get_mut().get(&n)
            && self.is_lasting(p)
        {
            return Some(p);
        }
        let p = Level(PERSIST_BASE.checked_add(u32::try_from(self.pnodes.len()).ok()?)?);
        let f = self.node_flags(n);
        self.pnodes.push(n);
        self.pflags.push(f);
        self.map.get_mut().insert(n, p);
        Some(p)
    }
    /// Intern a lasting level node (all children lasting, no mvars) into the persistent segment through `&self`.
    pub(crate) fn intern_persisted_shared(&self, n: LNode) -> Option<Level> {
        if let Some(&p) = self.map.borrow().get(&n)
            && self.is_lasting(p)
        {
            return Some(p);
        }
        let p = Level(PERSIST_BASE.checked_add(u32::try_from(self.pnodes.len()).ok()?)?);
        let f = self.node_flags(n);
        self.pnodes.push_shared(n);
        self.pflags.push_shared(f);
        self.map.borrow_mut().insert(n, p);
        Some(p)
    }
    /// Whether `ls` outlives the declaration, as `is_lasting`.
    pub fn list_is_lasting(&self, ls: Levels) -> bool {
        (ls.0 as usize) < self.base.1 || ls.0 >= PERSIST_BASE
    }
    /// A level list copied into the persistent segment, as `persist`.
    pub fn persist_list(&mut self, ls: Levels) -> Option<Levels> {
        if self.list_is_lasting(ls) {
            return Some(ls);
        }
        let v: Vec<Level> = self.list_get(ls).to_vec();
        let mut pv = Vec::with_capacity(v.len());
        for l in v {
            pv.push(self.persist(l)?);
        }
        if let Some(&p) = self.list_map.get_mut().get(pv.as_slice())
            && ((p.0 as usize) < self.base.1 || p.0 >= PERSIST_BASE)
        {
            return Some(p);
        }
        let id = Levels(PERSIST_BASE.checked_add(u32::try_from(self.plists.len()).ok()?)?);
        let start = u32::try_from(self.plist_data.len()).ok()?;
        let len = u32::try_from(pv.len()).ok()?;
        start.checked_add(len)?;
        self.plist_data.extend_from_slice(&pv);
        self.plists.push((start, len));
        let f = pv.iter().fold(0, |f, &l| f | self.flags(l));
        self.plist_flags.push(f);
        self.list_map.get_mut().insert(pv.into(), id);
        Some(id)
    }
    /// Intern a lasting level list into the persistent segment through `&self`.
    pub(crate) fn intern_list_persisted_shared(&self, ls: &[Level]) -> Option<Levels> {
        if ls.is_empty() {
            return Some(Levels(0));
        }
        if let Some(&p) = self.list_map.borrow().get(ls)
            && self.list_is_lasting(p)
        {
            return Some(p);
        }
        let id = Levels(PERSIST_BASE.checked_add(u32::try_from(self.plists.len()).ok()?)?);
        let start = u32::try_from(self.plist_data.len()).ok()?;
        let len = u32::try_from(ls.len()).ok()?;
        start.checked_add(len)?;
        self.plist_data.extend_from_slice_shared(ls);
        self.plists.push_shared((start, len));
        let f = ls.iter().fold(0, |f, &l| f | self.flags(l));
        self.plist_flags.push_shared(f);
        self.list_map.borrow_mut().insert(ls.into(), id);
        Some(id)
    }
    pub(crate) fn publish(&self) -> PublishedLevels {
        let (nodes, lists, data) = self.base;
        // SAFETY: rewind reaches only the checkpoint, which advances monotonically.
        // The persisted region only appends.
        unsafe {
            PublishedLevels {
                base: LevelPrefix {
                    nodes: self.nodes.publish_prefix(nodes), flags: self.flags.publish_prefix(nodes),
                    lists: self.lists.publish_prefix(lists), list_data: self.list_data.publish_prefix(data),
                    list_flags: self.list_flags.publish_prefix(lists),
                },
                persisted: LevelPrefix {
                    nodes: self.pnodes.publish_prefix(self.pnodes.len()),
                    flags: self.pflags.publish_prefix(self.pflags.len()),
                    lists: self.plists.publish_prefix(self.plists.len()),
                    list_data: self.plist_data.publish_prefix(self.plist_data.len()),
                    list_flags: self.plist_flags.publish_prefix(self.plist_flags.len()),
                },
            }
        }
    }

    /// The numbers of persisted levels and level lists.
    pub fn persisted_len(&self) -> (usize, usize) {
        (self.pnodes.len(), self.plists.len())
    }
    pub fn has_mvar(&self, l: Level) -> bool {
        self.flags(l) & HAS_MVAR != 0
    }
    pub fn has_param(&self, l: Level) -> bool {
        self.flags(l) & HAS_PARAM != 0
    }
    pub fn len(&self) -> usize {
        self.nodes.len()
    }
    pub fn succ(&mut self, l: Level) -> Level {
        self.mk(LNode::Succ(l))
    }
    pub fn param(&mut self, n: Name) -> Level {
        self.mk(LNode::Param(n))
    }
    pub fn mvar(&mut self, i: u32) -> Level {
        self.mk(LNode::MVar(i))
    }
    pub fn one(&mut self) -> Level {
        self.succ(Self::ZERO)
    }
    pub fn of_nat(&mut self, k: u64) -> Level {
        let mut l = Self::ZERO;
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn add_offset(&mut self, mut l: Level, k: u64) -> Level {
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn max_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::Max(a, b))
    }
    pub fn imax_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::IMax(a, b))
    }
    /// The offset view: `l = base + k`.
    pub fn offset(&self, mut l: Level) -> (Level, u64) {
        let mut k = 0;
        while let LNode::Succ(a) = self.get(l) {
            l = a;
            k += 1;
        }
        (l, k)
    }
    pub fn is_zero(&self, l: Level) -> bool {
        l == Self::ZERO
    }
    pub fn is_always_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero => true,
            LNode::Max(a, b) => self.is_always_zero(a) && self.is_always_zero(b),
            LNode::IMax(_, b) => self.is_always_zero(b),
            _ => false,
        }
    }
    pub fn is_never_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => false,
            LNode::Succ(_) => true,
            LNode::Max(a, b) => self.is_never_zero(a) || self.is_never_zero(b),
            LNode::IMax(_, b) => self.is_never_zero(b),
        }
    }
    pub fn to_nat(&self, l: Level) -> Option<u64> {
        let (b, k) = self.offset(l);
        (b == Self::ZERO).then_some(k)
    }
    /// `max` with Lean's cheap simplifications (`mkLevelMax'`).
    pub fn max(&mut self, u: Level, v: Level) -> Level {
        // `v ≤ u` syntactically: `v` explicit with at most `u`'s offset, or a component of `u = max u₁ u₂`.
        let subsumes = |s: &Self, u: Level, v: Level| -> bool {
            if s.to_nat(v).is_some() && s.offset(u).1 >= s.offset(v).1 {
                return true;
            }
            matches!(s.get(u), LNode::Max(a, b) if s.same_level(a, v) || s.same_level(b, v))
        };
        if self.same_level(u, v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if self.is_zero(v) {
            return u;
        }
        if subsumes(self, u, v) {
            return u;
        }
        if subsumes(self, v, u) {
            return v;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk >= vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `max` as the C++ `mk_max` builds it, which `instantiateMVars` rebuilds levels with: unlike `mkLevelMax'`, it
    /// keeps `max 1 (u+1)` (an explicit level is dropped only beside another explicit one), and drops a level only
    /// beside a `max` that has it as an argument.
    pub fn max_core(&mut self, u: Level, v: Level) -> Level {
        if let (Some(a), Some(b)) = (self.to_nat(u), self.to_nat(v)) {
            return if a >= b { u } else { v };
        }
        if self.same_level(u, v) || self.is_zero(v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if matches!(self.get(v), LNode::Max(a, b) if self.same_level(a, u) || self.same_level(b, u)) {
            return v;
        }
        if matches!(self.get(u), LNode::Max(a, b) if self.same_level(a, v) || self.same_level(b, v)) {
            return u;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk > vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `imax` as the C++ `mk_imax` builds it (with `max_core`): `imax 0 u` and `imax 1 u` are `u`.
    pub fn imax_core(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max_core(u, v)
        } else if self.is_zero(v) || self.is_zero(u) || self.to_nat(u) == Some(1) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    pub fn imax(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max(u, v)
        } else if self.is_zero(v) || self.is_zero(u) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    pub fn list(&mut self, ls: &[Level]) -> Levels {
        if let Some(&l) = self.list_map.get_mut().get(ls) {
            return l;
        }
        if self.closed_persisted && ls.iter().all(|&l| self.is_lasting(l)) {
            return self.intern_list_persisted_shared(ls).expect("persistent level list segment full");
        }
        let id = Levels(self.lists.len() as u32);
        let start = self.list_data.len() as u32;
        self.list_data.extend_from_slice(ls);
        self.lists.push((start, ls.len() as u32));
        let f = ls.iter().fold(0, |f, &l| f | self.flags(l));
        self.list_flags.push(f);
        self.list_map.get_mut().insert(ls.into(), id);
        id
    }
    /// Structural equality across local and persistent level nodes.
    pub fn same_level(&self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        match (self.get(a), self.get(b)) {
            (LNode::Succ(x), LNode::Succ(y)) => self.same_level(x, y),
            (LNode::Max(x, y), LNode::Max(u, v)) | (LNode::IMax(x, y), LNode::IMax(u, v)) => self.same_level(x, u) && self.same_level(y, v),
            (x, y) => x == y,
        }
    }
    pub fn same_levels(&self, a: Levels, b: Levels) -> bool {
        if a == b {
            return true;
        }
        let (a, b) = (self.list_get(a), self.list_get(b));
        a.len() == b.len() && a.iter().zip(b).all(|(&u, &v)| self.same_level(u, v))
    }

    #[inline]
    pub fn list_get(&self, l: Levels) -> &[Level] {
        if l.0 >= PERSIST_BASE {
            return self.plist_get(l);
        }
        let (s, n) = self.lists[l.0 as usize];
        &self.list_data.as_slice()[s as usize..(s + n) as usize]
    }
    #[cold]
    #[inline(never)]
    fn plist_get(&self, l: Levels) -> &[Level] {
        let (s, n) = self.plists[(l.0 - PERSIST_BASE) as usize];
        &self.plist_data.as_slice()[s as usize..(s + n) as usize]
    }
    #[inline]
    pub fn list_flags(&self, l: Levels) -> u8 {
        if l.0 < PERSIST_BASE { self.list_flags[l.0 as usize] } else { self.plist_flags[(l.0 - PERSIST_BASE) as usize] }
    }
    pub fn list_len(&self) -> usize {
        self.lists.len()
    }
    /// `l` with every metavariable replaced by `p`.
    pub fn replace_mvars(&mut self, l: Level, p: Level) -> Level {
        if !self.has_mvar(l) {
            return l;
        }
        match self.get(l) {
            LNode::MVar(_) => p,
            LNode::Succ(a) => {
                let a = self.replace_mvars(a, p);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.max_raw(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.imax_raw(a, b)
            }
            _ => l,
        }
    }
    /// Substitute parameters.
    pub fn instantiate(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        if !self.has_param(l) {
            return l;
        }
        match self.get(l) {
            LNode::Param(n) => match ps.iter().position(|p| *p == n) {
                Some(i) => us[i],
                None => l,
            },
            LNode::Succ(a) => {
                let a = self.instantiate(a, ps, us);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.imax(a, b)
            }
            _ => l,
        }
    }
    /// The number of levels and of level lists at the checkpoint.
    pub fn checkpoint_lens(&self) -> (u32, u32) {
        (self.base.0 as u32, self.base.1 as u32)
    }
    pub fn checkpoint(&mut self) {
        self.base = (self.nodes.len(), self.lists.len(), self.list_data.len());
    }
    /// From now on, a level without metavariables and a list of lasting levels are made in the persistent segment, so
    /// that none has a copy of the declaration's: a declaration's term and a persisted one never name the same level
    /// by two ids.
    pub fn persist_closed(&mut self) {
        self.closed_persisted = true;
    }
    /// Forget levels and lists made since the checkpoint.
    pub fn rewind(&mut self) {
        let (n, l, d) = self.base;
        // Entries now naming a persisted copy stay.
        let map = self.map.get_mut();
        for i in n..self.nodes.len() {
            if map.get(&self.nodes[i]) == Some(&Level(i as u32)) {
                map.remove(&self.nodes[i]);
            }
        }
        self.nodes.truncate(n);
        self.flags.truncate(n);
        let list_map = self.list_map.get_mut();
        for i in l..self.lists.len() {
            let (s, k) = self.lists[i];
            let key: Box<[Level]> = self.list_data.as_slice()[s as usize..(s + k) as usize].into();
            if list_map.get(&key) == Some(&Levels(i as u32)) {
                list_map.remove(&key);
            }
        }
        self.lists.truncate(l);
        self.list_flags.truncate(l);
        self.list_data.truncate(d);
    }

    // Normalization, after Lean's `Level.normalize`.

    fn ctor_rank(&self, l: Level) -> u8 {
        match self.get(l) {
            LNode::Zero => 0,
            LNode::Param(_) => 1,
            LNode::MVar(_) => 2,
            LNode::Succ(_) => 3,
            LNode::Max(..) => 4,
            LNode::IMax(..) => 5,
        }
    }
    /// Lean's `Level.normLt`: the total order on levels that normalization sorts by.
    pub fn norm_lt(&self, names: &Names, mvar_lt: MVarLt, l1: Level, l2: Level) -> bool {
        self.norm_lt_aux(names, mvar_lt, l1, 0, l2, 0)
    }
    fn norm_lt_aux(&self, names: &Names, mvar_lt: MVarLt, l1: Level, k1: u64, l2: Level, k2: u64) -> bool {
        match (self.get(l1), self.get(l2)) {
            (LNode::Succ(a), _) => self.norm_lt_aux(names, mvar_lt, a, k1 + 1, l2, k2),
            (_, LNode::Succ(b)) => self.norm_lt_aux(names, mvar_lt, l1, k1, b, k2 + 1),
            (LNode::Max(a1, a2), LNode::Max(b1, b2)) | (LNode::IMax(a1, a2), LNode::IMax(b1, b2)) => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else if !self.same_level(a1, b1) {
                    self.norm_lt_aux(names, mvar_lt, a1, 0, b1, 0)
                } else {
                    self.norm_lt_aux(names, mvar_lt, a2, 0, b2, 0)
                }
            }
            (LNode::Param(n1), LNode::Param(n2)) => {
                if n1 == n2 {
                    k1 < k2
                } else {
                    name_lt(names, n1, n2)
                }
            }
            (LNode::MVar(a), LNode::MVar(b)) => {
                if a == b {
                    k1 < k2
                } else {
                    mvar_lt(a, b)
                }
            }
            _ => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else {
                    self.ctor_rank(l1) < self.ctor_rank(l2)
                }
            }
        }
    }
    fn max_args(&mut self, names: &Names, mvar_lt: MVarLt, l: Level, normalized: bool, out: &mut Vec<Level>) {
        match self.get(l) {
            LNode::Max(a, b) => {
                self.max_args(names, mvar_lt, a, normalized, out);
                self.max_args(names, mvar_lt, b, normalized, out);
            }
            _ if !normalized => {
                let n = self.normalize(names, mvar_lt, l);
                self.max_args(names, mvar_lt, n, true, out);
            }
            _ => out.push(l),
        }
    }
    fn acc_max(&mut self, result: Level, prev: Level, k: u64) -> Level {
        let p = self.add_offset(prev, k);
        if self.is_zero(result) { p } else { self.max_raw(result, p) }
    }
    /// Lean's `Level.normalize`, with `mvar_lt` Lean's order of metavariable names (`normLt`'s).
    pub fn normalize(&mut self, names: &Names, mvar_lt: MVarLt, l: Level) -> Level {
        let (u, k) = self.offset(l);
        match self.get(u) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => l,
            LNode::Max(a, b) => {
                let mut lvls = Vec::new();
                self.max_args(names, mvar_lt, a, false, &mut lvls);
                self.max_args(names, mvar_lt, b, false, &mut lvls);
                // Stable insertion sort with normLt.
                for i in 1..lvls.len() {
                    let mut j = i;
                    while j > 0 && self.norm_lt_aux(names, mvar_lt, lvls[j], 0, lvls[j - 1], 0) {
                        lvls.swap(j, j - 1);
                        j -= 1;
                    }
                }
                let mut first_non_explicit = 0;
                while first_non_explicit < lvls.len() && self.offset(lvls[first_non_explicit]).0 == Self::ZERO {
                    first_non_explicit += 1;
                }
                let subsumed = first_non_explicit != 0 && {
                    let max = self.offset(lvls[first_non_explicit - 1]).1;
                    lvls[first_non_explicit..].iter().any(|&l| self.offset(l).1 >= max)
                };
                let i = if subsumed { first_non_explicit } else { first_non_explicit.saturating_sub(1) };
                let (mut prev, mut prev_k) = self.offset(lvls[i]);
                let mut result = Self::ZERO;
                for &lvl in &lvls[i + 1..] {
                    let (curr, curr_k) = self.offset(lvl);
                    if !self.same_level(curr, prev) {
                        result = self.acc_max(result, prev, k + prev_k);
                    }
                    prev = curr;
                    prev_k = curr_k;
                }
                self.acc_max(result, prev, k + prev_k)
            }
            LNode::IMax(a, b) => {
                if self.is_never_zero(b) {
                    let m = self.max_raw(a, b);
                    let n = self.normalize(names, mvar_lt, m);
                    self.add_offset(n, k)
                } else {
                    let a = self.normalize(names, mvar_lt, a);
                    let b = self.normalize(names, mvar_lt, b);
                    let r = if b == Self::ZERO {
                        Self::ZERO
                    } else if a == Self::ZERO || self.to_nat(a) == Some(1) {
                        b
                    } else if self.same_level(a, b) {
                        a
                    } else {
                        self.imax_raw(a, b)
                    };
                    self.add_offset(r, k)
                }
            }
            LNode::Succ(_) => unreachable!(),
        }
    }
    /// Lean's `Level.isEquiv`; any order of metavariables normalizes both sides alike.
    pub fn is_equiv(&mut self, names: &Names, a: Level, b: Level) -> bool {
        if self.same_level(a, b) {
            return true;
        }
        let a = self.normalize(names, &|x, y| x < y, a);
        let b = self.normalize(names, &|x, y| x < y, b);
        self.same_level(a, b)
    }
    /// `u ≥ v` for all parameter values (Lean's incomplete `Level.geq`).
    pub fn geq(&mut self, names: &Names, u: Level, v: Level) -> bool {
        let u = self.normalize(names, &|x, y| x < y, u);
        let v = self.normalize(names, &|x, y| x < y, v);
        self.geq_go(u, v)
    }
    fn geq_go(&self, u: Level, v: Level) -> bool {
        if self.same_level(u, v) {
            return true;
        }
        let k = || match self.get(v) {
            LNode::IMax(v1, v2) => self.geq_go(u, v1) && self.geq_go(u, v2),
            _ => {
                let (vb, vk) = self.offset(v);
                let (ub, uk) = self.offset(u);
                (self.same_level(ub, vb) || vb == Self::ZERO) && uk >= vk
            }
        };
        match (self.get(u), self.get(v)) {
            (_, LNode::Zero) => true,
            (_, LNode::Max(v1, v2)) => self.geq_go(u, v1) && self.geq_go(u, v2),
            (LNode::Max(u1, u2), _) => self.geq_go(u1, v) || self.geq_go(u2, v) || k(),
            (LNode::IMax(_, u2), _) => self.geq_go(u2, v),
            (LNode::Succ(a), LNode::Succ(b)) => self.geq_go(a, b),
            _ => k(),
        }
    }
    pub fn display(&self, names: &Names, l: Level) -> String {
        let (b, k) = self.offset(l);
        let base = match self.get(b) {
            LNode::Zero => return k.to_string(),
            LNode::Param(n) => names.display(n),
            LNode::MVar(i) => format!("?u{i}"),
            LNode::Max(x, y) => format!("(max {} {})", self.display(names, x), self.display(names, y)),
            LNode::IMax(x, y) => format!("(imax {} {})", self.display(names, x), self.display(names, y)),
            LNode::Succ(_) => unreachable!(),
        };
        if k == 0 { base } else { format!("{base}+{k}") }
    }
}

/// Lean's `Name.lt`.
pub fn name_lt(names: &Names, a: Name, b: Name) -> bool {
    name_cmp(names, a, b) == std::cmp::Ordering::Less
}

/// Lean's `Name.cmp`: a numeric last component before a string one; otherwise the prefixes first (a shorter name
/// is smaller), then the last components.
pub fn name_cmp(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    match (a.is_anon(), b.is_anon()) {
        (true, _) => return Ordering::Less,
        (_, true) => return Ordering::Greater,
        _ => {}
    }
    match (names.part(a), names.part(b)) {
        (Part::Num(i), Part::Num(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then(i.cmp(&j)),
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Str(i), Part::Str(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then_with(|| names.sym_str(i).cmp(names.sym_str(j))),
    }
}

#[cfg(test)]
mod publication_tests {
    use super::*;

    #[test]
    fn published_levels_survive_rewind_and_exclude_later_levels() {
        let mut store = LevelStore::new();
        let checkpoint = store.mk(LNode::Param(Name(8)));
        store.checkpoint();
        let scratch = store.mk(LNode::Succ(checkpoint));
        let persisted = store.persist(scratch).unwrap();
        let list = store.list(&[persisted]);
        let list = store.persist_list(list).unwrap();
        let view = store.publish();
        store.rewind();
        let later = store.mk(LNode::Param(Name(9)));
        store.checkpoint();
        drop(store);
        std::thread::spawn(move || {
            assert_eq!(view.level(checkpoint), Some((LNode::Param(Name(8)), HAS_PARAM)));
            assert_eq!(view.level(persisted), Some((LNode::Succ(checkpoint), HAS_PARAM)));
            assert_eq!(view.list(list), Some((&[persisted][..], HAS_PARAM)));
            assert!(view.level(scratch).is_none());
            assert!(view.level(later).is_none());
        }).join().unwrap();
    }
}
