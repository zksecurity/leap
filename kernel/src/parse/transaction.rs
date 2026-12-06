use super::*;

/// An accepted input prefix. Checkpoints belong to one input and close in
/// innermost-first order. Commit retains changes in the enclosing transaction;
/// rollback restores this prefix and leaves the enclosing transaction active.
/// Do not retain storage forks or environment snapshots across these operations.
/// The last checkpoint identity given in this process.
static CHECKPOINTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// A checkpoint identity from `counter` that it never gave before, or none once it is exhausted.
fn next_checkpoint(counter: &std::sync::atomic::AtomicU64) -> Option<u64> {
    use std::sync::atomic::Ordering;
    counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1)).ok().map(|n| n + 1)
}

pub struct Checkpoint {
    /// Its identity, which no other checkpoint of the process has (`fresh_checkpoint`).
    owner: u64,
    parent: Option<u64>,
    terms: (usize, usize),
    names: usize,
    dependencies: usize,
    dependency_undo: usize,
    count: usize,
    string_package: bool,
    views: super::views::ViewsMark,
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    /// Identities are given in increasing order and never again, and none is given once the counter is exhausted.
    #[test]
    fn checkpoint_identities_are_never_given_twice() {
        let counter = std::sync::atomic::AtomicU64::new(u64::MAX - 2);
        assert_eq!(next_checkpoint(&counter), Some(u64::MAX - 1));
        assert_eq!(next_checkpoint(&counter), Some(u64::MAX));
        assert_eq!(next_checkpoint(&counter), None);
        assert_eq!(next_checkpoint(&counter), None);
    }

    /// A checkpoint's token stops being the input's once it closes, also when another checkpoint opens in its place.
    #[test]
    fn a_closed_checkpoint_stays_closed() {
        let mut i = Input::new(NonZeroUsize::MIN);
        let first = i.checkpoint().unwrap();
        i.commit_checkpoint(&first).unwrap();
        let second = i.checkpoint().unwrap();
        assert!(i.commit_checkpoint(&first).is_err());
        assert!(i.rollback(first).is_err());
        i.commit_checkpoint(&second).unwrap();
    }
    use crate::declaration::{
        Constructor, Declaration, Inductive, InductiveBlock, Safety, Signature,
    };
    use std::num::NonZeroUsize;

    fn input() -> Input {
        Input::new(NonZeroUsize::new(2).unwrap())
    }
    fn definition(name: Name, ty: Expr, value: Expr) -> Declaration {
        Declaration::Definition {
            signature: Signature {
                name,
                params: vec![],
                ty,
            },
            value,
            hints: Hints::Abbrev,
            safety: Safety::Safe,
        }
    }

    #[test]
    fn rollback_preserves_free_names_with_retained_generation_scratch() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let name = i.env.name("Box");
        let ctor = i.env.str_name(name, "mk");
        let former = i.t.constant(name, &[]);
        let ctor_ty = i.t.node(Node::Pi(prop, former));
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name, params: vec![], ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: ctor, params: vec![], ty: ctor_ty },
                    fields: 1,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        i.flush().unwrap();
        let (old, var) = (0..i.t.nodes.len()).find_map(|index| {
            match i.t.nodes[index] {
                Node::Free(var) => Some((index, var)),
                _ => None,
            }
        }).expect("constructor checking retains opened local syntax");
        let saved = i.t.checkpoint();
        let checkpoint = i.checkpoint().unwrap();
        i.rollback(checkpoint).unwrap();
        assert_eq!(i.t.checkpoint(), saved);
        assert!(matches!(i.t.nodes[old], Node::Free(found) if found == var));
        assert_eq!(i.t.free_names.get(&(var, 0, 0)), Some(old as u32));
        let fresh = i.t.node(Node::Free(var));
        assert_eq!(fresh as usize, old);
        assert_eq!(i.t.checkpoint(), saved);
        assert!(matches!(i.t.nodes[old], Node::Free(found) if found == var));
        assert!(matches!(i.t.nodes[fresh as usize], Node::Free(found) if found == var));
        assert!(i.env.get(name).is_ok() && i.env.get(ctor).is_ok());
    }

    #[test]
    fn nested_rollback_retains_only_prefix_free_names() {
        let mut i = input();
        let retained = i.t.free_variable(100).unwrap();
        let outer = i.checkpoint().unwrap();
        let outer_local = i.t.free_variable(1).unwrap();
        let inner = i.checkpoint().unwrap();
        let inner_local = i.t.free_variable(2).unwrap();
        i.commit_checkpoint(&inner).unwrap();
        i.rollback(outer).unwrap();
        assert_eq!(i.t.free_variable(100).unwrap(), retained);
        assert_eq!(i.t.nodes.len(), 1);
        assert_eq!(i.t.free_names.get(&(1, 0, 0)), None);
        assert_eq!(i.t.free_names.get(&(2, 0, 0)), None);
        assert_eq!(i.t.free_variable(3).unwrap(), outer_local);
        assert_eq!(i.t.free_variable(2).unwrap(), inner_local);
        assert!(matches!(i.t.nodes[inner_local as usize], Node::Free(2)));
    }

    #[test]
    fn failed_flush_requires_rollback_and_preserves_earlier_handles() {
        let mut i = input();
        let name = i.env.name("D");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, prop, prop)).unwrap();
        assert!(i.env.get(name).is_ok(), "queueing installs the candidate");
        assert!(i.flush().is_err());
        assert!(
            i.commit_checkpoint(&cp).is_err(),
            "a second flush cannot accept a failed batch"
        );
        assert!(i.declare(definition(name, ty, prop)).is_err());
        i.env.name("speculative.name");
        i.t.succ(one);
        i.t.app(prop, prop);
        i.rollback(cp).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len()), prefix);
        assert_eq!(i.env.name("D"), name);
        assert_eq!(i.t.succ(0), one);
        assert_eq!(i.t.node(Node::Sort(one)), ty);
        assert_eq!(i.t.node(Node::Sort(0)), prop);
        assert!(i.env.get(name).is_err());
        assert!(i.jobs.is_empty() && i.pending.is_empty() && i.stores.is_empty());
        let cp = i.checkpoint().unwrap();
        i.declare(definition(name, ty, prop)).unwrap();
        i.commit_checkpoint(&cp).unwrap();
        assert_eq!(i.count, 1);
        assert!(i.env.get(name).is_ok());
    }

    #[test]
    fn failed_checkpoint_after_flush_preserves_the_checked_prefix() {
        let mut i = input();
        let name = i.env.name("CheckedPrefix");
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        i.declare(definition(name, ty, prop)).unwrap();
        assert_eq!(i.jobs.len(), 1);
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.count);
        // A save of the declarations, held across the checkpoint outside any guard.
        let shared = i.env.save_decls();
        let label = i.env.decls_label();

        let error = i.checkpoint().err().expect("shared declaration map");
        assert_eq!(error.to_string(), "checkpoint requires exclusive environment maps");
        assert!(i.jobs.is_empty() && i.pending.is_empty());
        assert!(i.transaction.is_none());
        assert!(!i.transaction_failed);
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.count), prefix);
        // The refused checkpoint neither wrote nor copied the declarations.
        assert_eq!(i.env.decls_label(), label);
        i.env.discard_decls(shared);

        let checkpoint = i.checkpoint().unwrap();
        let next = i.env.name("UsesCheckedPrefix");
        let previous = i.t.constant(name, &[]);
        i.declare(definition(next, ty, previous)).unwrap();
        i.commit_checkpoint(&checkpoint).unwrap();
        assert!(i.env.get(next).is_ok());
    }

    #[test]
    fn rollback_removes_partial_inductives_and_generated_recursors() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let names = i.env.names().len();
        let terms = i.t.checkpoint();
        let cp = i.checkpoint().unwrap();
        let n = i.env.name("N");
        let z = i.env.str_name(n, "z");
        let nt = i.t.constant(n, &[]);
        let block = InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature {
                    name: n,
                    params: vec![],
                    ty,
                },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature {
                        name: z,
                        params: vec![],
                        ty: nt,
                    },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        };
        i.declare(Declaration::Inductive(block)).unwrap();
        let bad = i.env.name("Bad");
        let ty = i.t.node(Node::Bound(0));
        i.declare(Declaration::Axiom {
            signature: Signature { name: bad, params: vec![], ty }, unsafe_: false,
        }).unwrap();
        assert!(i.flush().is_err());
        assert!(i.env.get(n).is_ok() && i.env.get(z).is_ok());
        assert!(i.env.get(i.env.name_map()["N.rec"]).is_ok());
        i.rollback(cp).unwrap();
        assert_eq!(i.env.names().len(), names);
        assert_eq!(i.t.checkpoint(), terms);
        assert_eq!(i.env.decls().len(), 0);
        assert!(i.env.name_map().get("N").is_none());
    }

    #[test]
    fn rollback_joins_submitted_workers_and_discards_unsent_jobs() {
        let mut i = input();
        let bad = i.t.node(Node::Bound(0));
        let cp = i.checkpoint().unwrap();
        for n in 0..=BATCH {
            let name = i.env.name(&format!("D{n}"));
            i.declare(Declaration::Axiom {
                signature: Signature {
                    name,
                    params: vec![],
                    ty: bad,
                },
                unsafe_: false,
            })
            .unwrap();
        }
        assert!(!i.pending.is_empty() && !i.jobs.is_empty());
        i.rollback(cp).unwrap();
        assert!(i.pending.is_empty() && i.jobs.is_empty());
        assert_eq!(i.env.decls().len(), 0);
        assert_eq!(i.count, 0);
        assert_eq!(i.t.nodes.len(), 1);
    }

    #[test]
    fn rollback_restores_dependency_marks_and_ndjson_indices() {
        let mut i = input();
        let missing = i.env.name("Missing");
        let ty = i.t.constant(missing, &[]);
        let d = i.env.name("D");
        for _ in 0..2 {
            let cp = i.checkpoint().unwrap();
            let error = i
                .declare(Declaration::Axiom {
                    signature: Signature {
                        name: d,
                        params: vec![],
                        ty,
                    },
                    unsafe_: false,
                })
                .unwrap_err();
            assert!(error.to_string().contains("unknown constant"));
            i.rollback(cp).unwrap();
        }
        i.names.insert(Index::Small(5), 50);
        let cp = i.checkpoint().unwrap();
        i.names.insert(Index::Small(0), 99);
        for n in 1..=5 {
            i.names.insert(Index::Small(n), n as u32);
        }
        i.names.insert(Index::Small(5), 55);
        i.names.insert(Index::Small(100), 100);
        i.rollback(cp).unwrap();
        assert_eq!(i.names.dense, vec![0]);
        assert_eq!(i.names.sparse.len(), 1);
        assert_eq!(i.names.get(&Index::Small(5)), Some(&50));
    }

    #[test]
    fn nested_commit_remains_covered_by_outer_rollback() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.dependencies.values());
        i.names.insert(Index::Small(9), 90);
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 10);
        let inner = i.checkpoint().unwrap();
        assert!(i.commit_checkpoint(&outer).is_err(), "tokens close innermost first");
        let b = i.env.name("B");
        let at = i.t.constant(a, &[]);
        i.declare(definition(b, ty, at)).unwrap();
        i.names.insert(Index::Small(1), 11);
        i.names.insert(Index::Small(9), 99);
        i.levels.insert(Index::Small(0), 50);
        i.exprs.insert(Index::Small(0), prop);
        i.commit_checkpoint(&inner).unwrap();
        assert!(i.commit_checkpoint(&inner).is_err(), "closed tokens cannot be reused");
        assert_eq!(i.count, 2);
        assert!(i.env.get(a).is_ok() && i.env.get(b).is_ok());
        i.rollback(outer).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.dependencies.values()), prefix);
        assert_eq!(i.count, 0);
        assert_eq!(i.env.decls().len(), 0);
        assert_eq!(i.names.dense, vec![0]);
        assert_eq!(i.names.get(&Index::Small(9)), Some(&90));
        assert_eq!(i.levels.dense, vec![0]);
        assert!(i.exprs.dense.is_empty());
        assert!(i.transaction.is_none());
    }

    #[test]
    fn inner_rollback_restores_its_prefix_and_outer_continues() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 10);
        let inner = i.checkpoint().unwrap();
        let prefix = (i.t.checkpoint(), i.env.names().len(), i.dependencies.values());
        let b = i.env.name("B");
        i.declare(definition(b, ty, prop)).unwrap();
        i.names.insert(Index::Small(1), 11);
        i.names.insert(Index::Small(2), 20);
        i.rollback(inner).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len(), i.dependencies.values()), prefix);
        assert_eq!(i.names.dense, vec![0, 10]);
        assert!(i.env.name_map().get("B").is_none());
        let c = i.env.name("C");
        i.declare(definition(c, ty, prop)).unwrap();
        i.commit_checkpoint(&outer).unwrap();
        assert_eq!(i.count, 2);
        assert!(i.env.get(a).is_ok() && i.env.get(c).is_ok());
        assert!(i.transaction.is_none());
    }

    #[test]
    fn inner_failure_requires_inner_rollback_before_outer_can_continue() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let outer = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        let inner = i.checkpoint().unwrap();
        let bad = i.env.name("Bad");
        i.declare(definition(bad, prop, prop)).unwrap();
        let error = i.flush().unwrap_err();
        let displayed = error.to_string();
        assert!(i.checkpoint().is_err());
        assert!(i.commit_checkpoint(&inner).is_err());
        assert!(i.commit_checkpoint(&outer).is_err());
        i.rollback(inner).unwrap();
        assert_eq!(error.to_string(), displayed, "diagnostics own their read-back syntax");
        assert!(i.jobs.is_empty() && i.pending.is_empty() && i.stores.is_empty());
        assert!(i.env.get(a).is_ok());
        assert!(i.env.name_map().get("Bad").is_none());
        let c = i.env.name("C");
        i.declare(definition(c, ty, prop)).unwrap();
        i.commit_checkpoint(&outer).unwrap();
        assert_eq!(i.count, 2);
    }

    #[test]
    fn inductive_and_query_inner_transactions_do_not_commit_the_module() {
        let mut i = input();
        let one = i.t.succ(0);
        let ty = i.t.node(Node::Sort(one));
        let prop = i.t.node(Node::Sort(0));
        let prefix = (i.t.checkpoint(), i.env.names().len());
        let module = i.checkpoint().unwrap();
        let a = i.env.name("A");
        i.declare(definition(a, ty, prop)).unwrap();
        let block = i.checkpoint().unwrap();
        let n = i.env.name("N");
        let ctor = i.env.str_name(n, "mk");
        let nt = i.t.constant(n, &[]);
        i.declare(Declaration::Inductive(InductiveBlock {
            params: 0,
            types: vec![Inductive {
                signature: Signature { name: n, params: vec![], ty },
                indices: 0,
                constructors: vec![Constructor {
                    signature: Signature { name: ctor, params: vec![], ty: nt },
                    fields: 0,
                    unsafe_: false,
                }],
                unsafe_: false,
            }],
        })).unwrap();
        i.commit_checkpoint(&block).unwrap();
        let query = i.checkpoint().unwrap();
        let mut checker = crate::check::Checker::new(
            std::mem::take(&mut i.t), &i.env, &crate::synthetic::Context::LIVE, Store::default(), vec![],
        );
        checker.infer(nt, true).unwrap();
        (i.t, i.checks) = checker.into_parts();
        i.commit_checkpoint(&query).unwrap();
        assert!(i.env.get(n).is_ok() && i.env.get(ctor).is_ok());
        assert!(i.env.get(i.env.name_map()["N.rec"]).is_ok());
        i.rollback(module).unwrap();
        assert_eq!((i.t.checkpoint(), i.env.names().len()), prefix);
        assert_eq!(i.count, 0);
        assert_eq!(i.env.decls().len(), 0);
    }

    #[test]
    fn rollback_clears_literal_marks_when_temporary_support_disappears() {
        let mut i = input();
        let names = [i.env.name("Nat"), i.env.name("Nat.zero"), i.env.name("Nat.succ")];
        let literal = i.t.node(Node::Nat(Arc::new(0u32.into())));
        let prop = i.t.node(Node::Sort(0));
        i.check_dependencies(prop).unwrap();
        assert!((literal as usize) < i.dependencies.len());
        assert!(!i.dependencies.get(literal as usize));

        let checkpoint = i.checkpoint().unwrap();
        for name in names {
            i.declare(Declaration::Axiom {
                signature: Signature { name, params: vec![], ty: prop },
                unsafe_: false,
            }).unwrap();
        }
        i.check_dependencies(literal).unwrap();
        assert!(i.dependencies.get(literal as usize));
        i.rollback(checkpoint).unwrap();
        assert!(!i.dependencies.get(literal as usize));
        for name in names {
            assert!(i.env.get(name).is_err());
        }
        let error = i.check_dependencies(literal).unwrap_err();
        assert!(error.to_string().contains("Nat"), "{error}");
    }
}

impl Input {
    pub(crate) fn transaction_ready(&self) -> Result<()> {
        if self.transaction_failed {
            Err("input transaction has failed; rollback required".into())
        } else {
            Ok(())
        }
    }
    pub(crate) fn transaction_result<T>(&mut self, result: Result<T>) -> Result<T> {
        if result.is_err() {
            self.transaction_failed = true;
        }
        result
    }
    /// Finish earlier checks and begin a transaction over declarations, names,
    /// terms, universes and NDJSON index maps. Existing handles stay valid.
    /// Journals record changes; the environment and term base are not copied.
    pub fn checkpoint(&mut self) -> Result<Checkpoint> {
        self.flush()?;
        self.checkpoint_after_flush(next_checkpoint(&CHECKPOINTS))
    }

    fn checkpoint_after_flush(&mut self, owner: Option<u64>) -> Result<Checkpoint> {
        let owner = owner.ok_or("checkpoint identities exhausted")?;
        self.t.freeze();
        let names = self.env.begin_transaction()?;
        self.names.begin();
        self.levels.begin();
        self.exprs.begin();
        let views = self.views.begin();
        let parent = self.transaction.replace(owner);
        Ok(Checkpoint {
            owner,
            parent,
            terms: self.t.checkpoint(),
            names,
            dependencies: self.dependencies.len(),
            dependency_undo: self.dependency_undo.len(),
            count: self.count,
            string_package: self.string_package,
            views,
        })
    }

    pub(super) fn owns_checkpoint(&self, checkpoint: &Checkpoint) -> Result<()> {
        if self.transaction == Some(checkpoint.owner) {
            Ok(())
        } else {
            Err("checkpoint does not belong to this active input transaction".into())
        }
    }

    /// Check and retain changes in the enclosing transaction. On error the checkpoint remains
    /// active: call `rollback(checkpoint)`. On success it is closed and the
    /// token must be dropped. No public handle is invalidated by committing.
    pub fn commit_checkpoint(&mut self, checkpoint: &Checkpoint) -> Result<()> {
        self.owns_checkpoint(checkpoint)?;
        let closes_module = checkpoint.views.current.is_none() && self.in_module();
        if closes_module && self.in_root_view() {
            return Err("an import root's view lasts as long as its input: its checkpoint is never committed".into());
        }
        self.flush()?;
        if closes_module {
            self.restore_partial_definitions();
        }
        self.env.commit_transaction();
        self.names.commit();
        self.levels.commit();
        self.exprs.commit();
        self.views.commit(&checkpoint.views);
        if closes_module {
            self.clear_dependencies();
        }
        self.transaction = checkpoint.parent;
        if self.transaction.is_none() {
            self.dependency_undo.clear();
        }
        self.transaction_failed = false;
        Ok(())
    }

    /// Join all workers, discard queued checks and restore this checkpoint's
    /// accepted prefix, leaving its parent transaction active. All
    /// post-checkpoint declarations and handles are discarded.
    /// Earlier handles keep their exact meaning, including handles created
    /// immediately before the checkpoint. Removed numeric IDs may be reused;
    /// callers must discard memo entries created inside the transaction.
    pub fn rollback(&mut self, checkpoint: Checkpoint) -> Result<()> {
        self.owns_checkpoint(&checkpoint)?;
        let _ = self.finish();
        self.jobs.clear();
        self.clear_checking_stores();
        // Batch submission can freeze terms beyond the checkpoint. Consolidate
        // the remaining suffix before rewinding the exclusive owner.
        self.t.freeze();
        self.t.rewind(checkpoint.terms);
        self.forget_fingerprints();
        self.env.rollback_transaction(checkpoint.names);
        self.names.rollback();
        self.levels.rollback();
        self.exprs.rollback();
        for i in self.dependency_undo.drain(checkpoint.dependency_undo..) {
            // A mark a view change already cleared needs no undo, nor a page to write `false` into.
            if i < checkpoint.dependencies && i < self.dependencies.len() && self.dependencies.get(i) {
                self.dependencies.replace(i, false);
            }
        }
        self.dependencies.truncate(checkpoint.dependencies);
        self.expr_param_ok.clear();
        self.level_masks.clear();
        self.count = checkpoint.count;
        self.string_package = checkpoint.string_package;
        self.views.rollback(&self.t, &self.env, checkpoint.views);
        // A checkpoint is only taken outside a mutual definition block.
        self.clique = None;
        self.transaction = checkpoint.parent;
        self.transaction_failed = false;
        Ok(())
    }

    /// Drop values and declaration caches tied to the current checking environment.
    pub(super) fn clear_checking_stores(&mut self) {
        self.stores.clear();
        self.checks = Store::default();
        self.context_reset = true;
    }

    /// `clear_checking_stores` for a change of partial-axiom mask, which keeps the native verdicts: a mask swaps
    /// partial definitions, which no check unfolds, for axioms of their types. A job's store of an earlier generation
    /// gives the job a fresh store with its verdicts (`Store::for_context`).
    pub(super) fn clear_checking_stores_for_mask(&mut self) {
        self.checks.reset_keeping_verdicts();
        self.context_reset = true;
    }
}
