//! The declarations of a kernel section by name, in the order the kernel installed them.
//!
//! Sections refer to imported declarations by their position, and a theorem's fingerprint covers the positions of the
//! constants its proof names. A module checked again keeps the order of the section it had, so that the same sources
//! give the same bytes whether a module was built or checked again.
use super::Mutual;
use super::worker::{Component, WireName};

/// A section's fields up to its directory, as `kernel/src/artifact` writes them.
struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn bytes(&mut self, len: usize) -> Option<&'a [u8]> {
        let (field, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(field)
    }
    fn byte(&mut self) -> Option<u8> {
        Some(self.bytes(1)?[0])
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.bytes(4)?.try_into().ok()?))
    }
    fn blob(&mut self) -> Option<&'a [u8]> {
        let len = self.u32()? as usize;
        self.bytes(len)
    }
    /// The index of a row in one of the section's own tables.
    fn local(&mut self) -> Option<usize> {
        let slot = self.u32()?;
        let index = self.u32()?;
        (slot == u32::MAX).then_some(index as usize)
    }
}

/// The names of the declarations that the kernel took together, in the section's order.
struct Declared {
    names: Vec<WireName>,
    /// They are definitions submitted as a mutual block: unsafe ones, or partial ones, which are a block also alone.
    mutual: bool,
}

/// The declarations of the kernel section `bytes`, in its order. None when it isn't a section of this layout.
fn declared(bytes: &[u8]) -> Option<Vec<Declared>> {
    let mut r = Reader(bytes);
    if r.bytes(19)? != b"leap-kernel-section" || r.u32()? != 2 {
        return None;
    }
    r.bytes(32 + 1)?;
    r.blob()?;
    for _direct_then_referenced in 0..2 {
        for _ in 0..r.u32()? {
            r.blob()?;
            r.bytes(32)?;
        }
    }
    let mut names: Vec<WireName> = Vec::new();
    for _ in 0..r.u32()? {
        let tag = r.byte()?;
        let name = match tag {
            0 => Vec::new(),
            1 | 2 => {
                let mut name = names.get(r.local()?)?.clone();
                name.push(if tag == 1 {
                    Component::Str(std::str::from_utf8(r.blob()?).ok()?.to_owned())
                } else {
                    let words = r.u32()?;
                    let mut value = 0u64;
                    for i in 0..words {
                        value |= u64::from(r.u32()?).checked_shl(32 * i)?;
                    }
                    Component::Num(value)
                });
                name
            }
            _ => return None,
        };
        names.push(name);
    }
    for _ in 0..r.u32()? {
        let rows = match r.byte()? { 0 => 0, 1 | 2 => 1, 3 | 4 => 2, _ => return None };
        r.bytes(8 * rows)?;
    }
    let mut declared = Vec::new();
    for _ in 0..r.u32()? {
        let group = r.byte()?;
        let members = r.u32()?;
        let mut block = Declared { names: Vec::new(), mutual: group == 3 || group == 2 && members > 1 };
        r.bytes(32)?;
        for _ in 0..members {
            block.names.push(names.get(r.local()?)?.clone());
            if r.byte()? != 0 { r.u32()?; }
            r.u32()?;
        }
        declared.push(block);
    }
    Some(declared)
}

/// The constants of a module checked again, and the unsafe and partial definitions among them that the kernel takes as one
/// block.
pub(crate) struct Ordered<T> {
    pub(crate) constants: Vec<T>,
    pub(crate) blocks: Vec<Mutual>,
}

/// `constants` in the order and the blocks in which the section `bytes` declares them. One it lacks, which the module took
/// from an import when the section was written, comes before the first of the declarations after it.
pub(crate) fn in_section_order<T>(bytes: &[u8], constants: Vec<T>, name: impl Fn(&T) -> WireName) -> Ordered<T> {
    let declared = declared(bytes).expect("a kernel section of this build's layout");
    // Each name's block, and its place there.
    let places: rustc_hash::FxHashMap<&WireName, (usize, usize)> = declared.iter().enumerate()
        .flat_map(|(block, d)| d.names.iter().enumerate().map(move |(i, n)| (n, (block, i + 1)))).collect();
    let mut next = usize::MAX;
    let mut keyed: Vec<((usize, usize), T)> = constants.into_iter().rev().map(|c| {
        let place = places.get(&name(&c)).copied();
        next = next.min(place.map_or(usize::MAX, |(block, _)| block));
        (place.unwrap_or((next, 0)), c)
    }).collect();
    keyed.reverse();
    keyed.sort_by_key(|&(place, _)| place);
    let mut blocks: Vec<Mutual> = Vec::new();
    let mut last = None;
    for (i, &((block, place), _)) in keyed.iter().enumerate() {
        if place == 0 || !declared[block].mutual { continue; }
        let i = i as u32;
        match blocks.last_mut() {
            Some(range) if last == Some(block) => range.end = i + 1,
            _ => blocks.push(i..i + 1),
        }
        last = Some(block);
    }
    Ordered { constants: keyed.into_iter().map(|(_, c)| c).collect(), blocks }
}

#[cfg(test)]
mod tests {
    use super::*;
    use leap_kernel::declaration::{Declaration, MutualDefinition, Safety, Signature};
    use leap_kernel::parse::{Input, artifact::{Module, Provenance}};
    use leap_kernel::term::{Node, Univ};

    fn name(parts: &str) -> WireName {
        parts.split('.').map(|p| p.parse().map_or_else(|_| Component::Str(p.into()), Component::Num)).collect()
    }

    fn section(declare: impl FnOnce(&mut Input)) -> Vec<u8> {
        let mut k = Input::new(std::num::NonZeroUsize::MIN);
        k.name_native_module(0, "M").unwrap();
        let module = Module { index: 0, name: "M", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let entered = k.begin_module_artifact(&module).unwrap();
        declare(&mut k);
        k.commit_module_artifact(entered, &module, Provenance::Source).unwrap().bytes
    }

    fn order(bytes: &[u8], constants: &[&str]) -> (Vec<WireName>, Vec<Mutual>) {
        let ordered = in_section_order(bytes, constants.iter().map(|c| name(c)).collect(), WireName::clone);
        (ordered.constants, ordered.blocks)
    }

    fn names(names: &[&str]) -> Vec<WireName> {
        names.iter().map(|n| name(n)).collect()
    }

    /// A section the kernel wrote: a safe, an unsafe and another safe declaration, with a numeric name component of two words.
    #[test]
    fn reads_the_order_the_kernel_wrote() {
        let bytes = section(|k| {
            let zero = k.level(Univ::Zero);
            let one = k.level(Univ::Succ(zero));
            let (prop, ty) = (k.node(Node::Sort(zero)), k.node(Node::Sort(one)));
            let prefix = k.str_name(0, "z");
            let numbered = k.num_name(prefix, (7u64 << 32 | 5).into());
            let (first, second, third) = (k.str_name(numbered, "first"), k.str_name(0, "second"), k.str_name(0, "a"));
            for (name, safety) in [(first, Safety::Safe), (second, Safety::Unsafe), (third, Safety::Safe)] {
                let signature = Signature { name, params: Vec::new(), ty };
                k.declare(Declaration::Definition { signature, value: prop, hints: leap_kernel::env::Hints::Opaque, safety }).unwrap();
            }
        });
        let written = |bytes: &[u8]| declared(bytes).map(|d| d.into_iter().flat_map(|d| d.names).collect::<Vec<_>>());
        let all = names(&[&format!("z.{}.first", 7u64 << 32 | 5), "second", "a"]);
        assert_eq!(written(&bytes), Some(all.clone()));
        for len in 0..bytes.len() / 2 { assert_ne!(written(&bytes[..len]), Some(all.clone())); }

        assert_eq!(order(&bytes, &["a", "second"]), (names(&["second", "a"]), vec![]));
        assert_eq!(order(&bytes, &["new", "a", "second", "last"]), (names(&["new", "second", "a", "last"]), vec![]));
    }

    /// The blocks are the kernel's, whatever a definition's body or its `all` would give: two blocks side by side, of
    /// definitions that don't name each other, stay two. An unsafe definition alone is no block, as in a build.
    #[test]
    fn keeps_the_blocks_the_kernel_took() {
        let bytes = section(|k| {
            let zero = k.level(Univ::Zero);
            let one = k.level(Univ::Succ(zero));
            let (prop, ty) = (k.node(Node::Sort(zero)), k.node(Node::Sort(one)));
            for (members, safety) in [(&["u", "v", "w"][..], Safety::Unsafe), (&["x"], Safety::Unsafe), (&["p", "q"], Safety::Partial), (&["r"], Safety::Partial)] {
                let defs = members.iter().map(|n| {
                    let signature = Signature { name: k.str_name(0, n), params: Vec::new(), ty };
                    MutualDefinition { signature, value: prop, hints: leap_kernel::env::Hints::Opaque }
                }).collect();
                k.declare(Declaration::MutualDefinitions { defs, safety }).unwrap();
            }
        });
        assert_eq!(order(&bytes, &["r", "q", "p", "x", "w", "v", "u"]),
            (names(&["u", "v", "w", "x", "p", "q", "r"]), vec![0..3, 4..6, 6..7]));
        // A constant the section lacks goes before a whole block, and a block may have lost a member to an import.
        assert_eq!(order(&bytes, &["u", "new", "w", "p", "q"]), (names(&["new", "u", "w", "p", "q"]), vec![1..3, 3..5]));
    }
}
