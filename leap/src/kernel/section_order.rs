//! The declarations of a kernel section by name, in the order the kernel installed them.
//!
//! Sections refer to imported declarations by their position, and a theorem's fingerprint covers the positions of the
//! constants its proof names. A module checked again keeps the order of the section it had, so that the same sources
//! give the same bytes whether a module was built or checked again.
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

/// The names of the declarations of the kernel section `bytes`, in its order. None when it isn't a section of this
/// layout.
pub(crate) fn declared(bytes: &[u8]) -> Option<Vec<WireName>> {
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
        r.byte()?;
        let members = r.u32()?;
        r.bytes(32)?;
        for _ in 0..members {
            declared.push(names.get(r.local()?)?.clone());
            if r.byte()? != 0 { r.u32()?; }
            r.u32()?;
        }
    }
    Some(declared)
}

/// `constants` in the order the section `bytes` declares them. One it lacks, which the module took from an import when
/// the section was written, comes before the first of the constants after it.
pub(crate) fn in_section_order<T>(bytes: &[u8], constants: Vec<T>, name: impl Fn(&T) -> WireName) -> Vec<T> {
    let declared = declared(bytes).expect("a kernel section of this build's layout");
    let positions: rustc_hash::FxHashMap<WireName, usize> = declared.into_iter().enumerate().map(|(i, n)| (n, i)).collect();
    let mut next = usize::MAX;
    let mut keyed: Vec<((usize, bool), T)> = constants.into_iter().rev().map(|c| {
        let own = positions.get(&name(&c)).copied();
        next = next.min(own.unwrap_or(usize::MAX));
        ((own.unwrap_or(next), own.is_some()), c)
    }).collect();
    keyed.reverse();
    keyed.sort_by_key(|&(key, _)| key);
    keyed.into_iter().map(|(_, c)| c).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use leap_kernel::declaration::{Declaration, Safety, Signature};
    use leap_kernel::parse::{Input, artifact::{Module, Provenance}};
    use leap_kernel::term::{Node, Univ};

    fn name(parts: &str) -> WireName {
        parts.split('.').map(|p| p.parse().map_or_else(|_| Component::Str(p.into()), Component::Num)).collect()
    }

    /// A section the kernel wrote: a safe, an unsafe and another safe declaration, with a numeric name component of two words.
    #[test]
    fn reads_the_order_the_kernel_wrote() {
        let mut k = Input::new(std::num::NonZeroUsize::MIN);
        k.name_native_module(0, "M").unwrap();
        let module = Module { index: 0, name: "M", toolchain: [0; 32], imports: &[], partial_axioms: &[], expose_all: true, expose_private_of: &[] };
        let entered = k.begin_module_artifact(&module).unwrap();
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
        let bytes = k.commit_module_artifact(entered, &module, Provenance::Source).unwrap().bytes;
        let order = declared(&bytes).unwrap();
        assert_eq!(order, [name(&format!("z.{}.first", 7u64 << 32 | 5)), name("second"), name("a")]);
        for len in 0..bytes.len() / 2 { assert_ne!(declared(&bytes[..len]), Some(order.clone())); }

        let ordered = |constants: &[&str]| in_section_order(&bytes, constants.iter().map(|c| name(c)).collect(), WireName::clone);
        assert_eq!(ordered(&["a", "second"]), [name("second"), name("a")]);
        assert_eq!(ordered(&["new", "a", "second", "last"]), [name("new"), name("second"), name("a"), name("last")]);
    }
}
