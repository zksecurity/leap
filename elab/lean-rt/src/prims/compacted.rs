//! `Lean.CompactedRegion`: Lean's `library/module.cpp` compacted-region primitives, over [`crate::region`].
//!
//! A `CompactedRegion` is { filePath, root; size, baseAddr, bufferOffset : USize; isMemoryMapped : Bool }: the file it
//! was read from, its root object, the size of its mapping, the address its pointers assume and the root's offset from
//! the mapping's start. A `Compactor` is an external object of kind [`K_COMPACTOR`] owning a [`Compactor`].
use super::io::{ok, unit};
use super::sys::io_error_msg;
use crate::interp::R;
use crate::obj::*;
use crate::region::{self, Compactor, Region};
use crate::containers::{External, ExternalKind};
use crate::typed::Erased;
use crate::view::Opt;
use std::cell::RefCell;

pub const K_COMPACTOR: usize = 205;
const ALIGN: usize = 1 << 16;

fn user_fail(msg: String) -> R<Obj> {
    Ok(unsafe { Obj::from_raw(io_error_msg(&msg)) })
}

/// The regions of an `Array CompactedRegion`, as dependencies.
fn regions(a: Ref) -> Vec<Region> {
    (0..a.array_size()).map(|i| region_of(a.array_get(i))).collect()
}

/// `Name.hash` of a name object.
fn name_hash_raw(n: O) -> u64 {
    if is_scalar(n) { 1723 } else { unsafe { *(ctor_scalar(n, 2, 0) as *const u64) } }
}

/// A `Compactor` object's value: the image it writes, part by part.
pub(crate) struct CompactorObj(RefCell<Compactor>);
impl ExternalKind for CompactorObj {
    const KIND: usize = K_COMPACTOR;
}

crate::prim! {
    /// `CompactedRegion.save (fname key data : @&) (depRegions : @&) (prev : Option Compactor) (allowClosures)`: the
    /// next part of `prev`'s image, or the first of a new one at the address `key`'s hash gives; closures only with
    /// `allowClosures`.
    pub(crate) fn save(rt, _t: Erased, fname: Ref, key: Ref, data: Ref, deps: Ref, prev: Obj<Opt<Any>>, allow_closures: u8, _w: Erased) -> Obj {
        let path = fname.str().to_string();
        let compactor: Obj<External<CompactorObj>> = match prev.borrow().get() {
            None => {
                let base = ((name_hash_raw(key.raw()) as usize) % 0x7f00_0000_0000) & !(ALIGN - 1);
                Obj::<External<CompactorObj>>::new(CompactorObj(RefCell::new(Compactor::new(base, regions(deps)))))
            }
            Some(c) => c.external::<CompactorObj>().ok_or_else(|| crate::interp::Trap("a compactor".into()))?.to_owned(),
        };
        drop(prev);
        let mut c = compactor.borrow().get().0.borrow_mut();
        // A closure is written with its function's name, which the reading process resolves (`read`).
        let names: Vec<O> = if allow_closures != 0 { rt.fns.iter().map(|f| f.name.raw()).collect() } else { Vec::new() };
        let mut name_of = |f: usize| names[f];
        let closures: Option<&mut dyn FnMut(usize) -> O> = if allow_closures != 0 { Some(&mut name_of) } else { None };
        let r = c.save(std::path::Path::new(&path), data.raw(), &mut |o| H::ext_value(rt, o).map_err(|crate::interp::Trap(t)| t), closures);
        drop(c);
        match r {
            Ok(_) => ok(compactor.into_raw()),
            Err(e) => user_fail(format!("failed to write '{path}': {e}")),
        }
    }
}
crate::prim! {
    /// `CompactedRegion.read (fname depRegions : @&)`: the file's root object and its region.
    pub(crate) fn read(rt, _t: Erased, fname: Ref, deps: Ref, _w: Erased) -> Obj {
        let path = fname.str().to_string();
        let r = match region::read(std::path::Path::new(&path), &regions(deps)) {
            Ok(r) => r,
            Err(e) => return user_fail(format!("failed to read '{path}': {e}")),
        };
        // Each closure names its function: it calls this process's function of that name, registered under a copy of
        // the name when new (the region can be freed).
        for c in region::closures(&r) {
            unsafe {
                let fun = (c as *mut u8).add(crate::layout::CLOSURE_FUN as usize) as *mut usize;
                *fun = rt.fun_of_name_in_region(*fun as O) as usize;
            }
        }
        unsafe {
            let cr = alloc_ctor(0, 2, 25);
            ctor_set(cr, 0, fname.to_owned().into_raw());
            ctor_set(cr, 1, r.root);
            *(ctor_scalar(cr, 2, 0) as *mut usize) = r.size;
            *(ctor_scalar(cr, 2, 8) as *mut usize) = r.base;
            *(ctor_scalar(cr, 2, 16) as *mut usize) = r.root as usize - r.begin;
            *ctor_scalar(cr, 2, 24) = 1;
            let pair = alloc_ctor(0, 2, 0);
            ctor_set(pair, 0, r.root);
            ctor_set(pair, 1, cr);
            ok(pair)
        }
    }
}
crate::prim! {
    /// `CompactedRegion.free (region)`: the region's mapping goes; nothing may point into it.
    pub(crate) fn free(rt, region: Obj, _w: Erased) -> Obj {
        let r = region_of(region.borrow());
        unsafe {
            ctor_set(region.borrow().raw(), 1, bx(0));
            libc::munmap(r.begin as *mut _, r.size);
        }
        drop(region);
        unit()
    }
}
/// The region a `CompactedRegion` describes.
fn region_of(r: Ref) -> Region {
    unsafe {
        let root = ctor_get(r.raw(), 1);
        let size = *(ctor_scalar(r.raw(), 2, 0) as *const usize);
        let base = *(ctor_scalar(r.raw(), 2, 8) as *const usize);
        let offset = *(ctor_scalar(r.raw(), 2, 16) as *const usize);
        Region { base, begin: root as usize - offset, size, root, fingerprint: [0; 32] }
    }
}
