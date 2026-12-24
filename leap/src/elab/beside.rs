//! Definitions compiled beside their module's elaboration. Commands leave what they compile here. At a command's end, a
//! reader that has finished gets everything left since in one batch, compiled in the environment of that moment, and its
//! results are installed at a later command's end. A command that needs compiled code settles all of it first.
#![forbid(unsafe_code)]
use super::{CompileGroup, Elab, lean_meta::{Lane, compilation::Pending}};
use crate::core::Core;
use crate::meta::{Opts, R};
use crate::name::Name;
use std::rc::Rc;

pub(crate) struct Beside<C: Core> {
    /// Opens the reader, with the machine's slot it runs in; none when no CPU is free.
    pub(crate) open: fn(&mut Elab<C>) -> Option<(Rc<Lane>, Box<dyn std::any::Any>)>,
    pub(crate) install: fn(&mut Elab<C>, Pending) -> R<()>,
    /// The compile time after which the module opens the reader.
    pub(crate) after: std::time::Duration,
    pub(crate) trace: bool,
    spent: std::time::Duration,
    /// When to ask for a slot again.
    retry: std::time::Duration,
    lane: Option<(Rc<Lane>, Box<dyn std::any::Any>)>,
    running: Option<Pending>,
    groups: Vec<CompileGroup>,
    inlines: Vec<(Name, u8, bool)>,
    impls: Vec<(Name, Name)>,
    options: Option<(String, Vec<(String, String)>)>,
    counts: Counts,
    begun: std::time::Instant,
}

#[derive(Default, Debug)]
struct Counts { batches: usize, groups: usize, waits: usize, waited: std::time::Duration, owner: usize, failed: usize }

impl<C: Core> Beside<C> {
    pub(crate) fn new(
        open: fn(&mut Elab<C>) -> Option<(Rc<Lane>, Box<dyn std::any::Any>)>, install: fn(&mut Elab<C>, Pending) -> R<()>,
        after: std::time::Duration, trace: bool,
    ) -> Self {
        Self { open, install, after, trace, spent: Default::default(), retry: after, lane: None, running: None, groups: Vec::new(),
            inlines: Vec::new(), impls: Vec::new(), options: None, counts: Counts::default(),
            begun: std::time::Instant::now() }
    }

    fn idle(&self) -> bool { self.running.is_none() && self.groups.is_empty() && self.inlines.is_empty() && self.impls.is_empty() }
}

impl<C: Core> Drop for Beside<C> {
    fn drop(&mut self) {
        if self.trace && self.lane.is_some() { eprintln!("compile beside: {:?} owner time {:?}", self.counts, self.spent); }
    }
}

impl<C: Core> Elab<C> {
    fn compile_options(&self) -> (String, Vec<(String, String)>) {
        (format!("{:?}", self.m.opts()), self.command.scope.options.iter().cloned().collect())
    }

    /// Time the owner spent compiling.
    pub(super) fn note_compiled(&mut self, time: std::time::Duration) {
        if let Some(b) = &mut self.beside { b.spent += time; }
    }

    /// Leave the first `n` groups of the queue, with the hints set so far, to the reader. False when they have to compile here.
    pub(super) fn leave_compilation(&mut self, n: usize) -> R<bool> {
        if self.beside.is_none() || self.in_example || super::lean_meta::in_forwarded_command::<C>() || !self.m.opts().elab_async
            || self.compile_queue[..n].iter().any(|g| g.realized_for.is_some())
        {
            return Ok(false);
        }
        let b = self.beside.as_mut().expect("compilation beside");
        if b.lane.is_none() {
            if b.spent < b.retry { return Ok(false); }
            let mut b = self.beside.take().expect("compilation beside");
            let start = b.begun.elapsed();
            b.lane = (b.open)(self);
            b.retry = b.spent * 2;
            let open = b.lane.is_some();
            if b.trace { eprintln!("compile beside: {start:.1?} reader {} in {:.1?} after {:.1?} compiling", if open { "opened" } else { "refused" }, b.begun.elapsed() - start, b.spent); }
            self.beside = Some(b);
            if !open { return Ok(false); }
        }
        let options = self.compile_options();
        if self.beside.as_ref().is_some_and(|b| !b.groups.is_empty() && b.options.as_ref() != Some(&options)) { self.settle_compilation("options")?; }
        let rest = self.compile_queue.split_off(n);
        let mut groups = std::mem::replace(&mut self.compile_queue, rest);
        groups.retain(|g| g.names.iter().all(|&n| self.m.sees_name_in_view(n)));
        let mut inlines = std::mem::take(&mut self.inline_marks);
        inlines.retain(|&(n, _, _)| self.m.sees_name_in_view(n));
        let mut impls = std::mem::take(&mut self.implemented_by);
        impls.retain(|&(n, i)| self.m.sees_name_in_view(n) && self.m.sees_name_in_view(i));
        let b = self.beside.as_mut().expect("compilation beside");
        b.counts.groups += groups.len();
        b.groups.extend(groups);
        b.inlines.extend(inlines);
        b.impls.extend(impls);
        b.options = Some(options);
        Ok(true)
    }

    /// At a command's end: install what the reader has finished, and give it what was left since.
    pub(super) fn advance_compilation(&mut self) -> R<()> {
        if self.in_example || super::lean_meta::in_forwarded_command::<C>() { return Ok(()); }
        let Some(mut b) = self.beside.take() else { return Ok(()) };
        let r = (|| {
            if b.running.as_mut().is_some_and(|job| job.ready()) {
                self.reset();
                self.install_compiled(&mut b)?;
            }
            if b.running.is_none() && !b.groups.is_empty() && let Some((lane, _)) = &b.lane {
                if b.options.as_ref() != Some(&self.compile_options()) { return Ok(()); }
                self.reset();
                let lane = Rc::clone(lane);
                b.counts.batches += 1;
                let (start, n) = (b.begun.elapsed(), b.groups.len());
                self.submit_compilation(&std::mem::take(&mut b.groups), &std::mem::take(&mut b.inlines), &std::mem::take(&mut b.impls), &lane, &mut b.running)?;
                if b.running.is_none() { b.counts.owner += 1; }
                if b.trace { eprintln!("compile beside: {start:.1?} {n} groups submitted in {:.1?}{}", b.begun.elapsed() - start, if b.running.is_none() { ", compiled here" } else { "" }); }
            }
            Ok(())
        })();
        self.beside = Some(b);
        r
    }

    fn install_compiled(&mut self, b: &mut Beside<C>) -> R<()> {
        let Some(mut job) = b.running.take() else { return Ok(()) };
        let (start, ready) = (b.begun.elapsed(), job.ready());
        // A batch whose compiler threw has logged its error.
        if let Err(x) = (b.install)(self, job) {
            b.counts.failed += 1;
            if b.trace { eprintln!("compile beside: failed: {}", self.failure_text(x)); }
        }
        if b.trace { eprintln!("compile beside: {start:.1?} installed in {:.1?}{}", b.begun.elapsed() - start, if ready { "" } else { ", waiting for it" }); }
        Ok(())
    }

    /// Compiled code of the module is needed: nothing is left to the reader after this.
    pub(crate) fn settle_compilation(&mut self, why: &str) -> R<()> {
        if self.beside.as_ref().is_none_or(|b| b.idle()) { return Ok(()); }
        let mut b = self.beside.take().expect("compilation beside");
        let start = std::time::Instant::now();
        let n = b.groups.len();
        let r = self.install_compiled(&mut b).and_then(|()| {
            self.compile_here(&std::mem::take(&mut b.groups), &std::mem::take(&mut b.inlines), &std::mem::take(&mut b.impls))
        });
        b.counts.waits += 1;
        b.counts.waited += start.elapsed();
        if b.trace { eprintln!("compile beside: {:.1?} settled for {why} in {:.1?}, {n} groups here", b.begun.elapsed(), start.elapsed()); }
        self.beside = Some(b);
        r
    }
}
