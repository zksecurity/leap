//! Reading an export without checking it: Mathlib's declarations are
//! trusted (stock Lean checked them), so only the gate's own declarations
//! go through the kernel.
use super::*;
use std::sync::Arc;

#[cfg(test)]
mod plan;

impl Input {
    /// Like `read`, but definitions, theorems, axioms and opaque constants
    /// are added without typing; only reserved names get their builtin
    /// check. Safe inductive types and quotients use
    /// their validators. Unsafe inductive packages retain their exported
    /// signatures as unsafe axioms, with no structural reduction rules.
    pub(crate) fn read_trusted(&mut self, input: impl Read + Send, size: Option<u64>) -> Result<()> {
        self.transaction_ready()?;
        let result = self.read_trusted_inner(input, size);
        self.transaction_result(result)
    }
    fn read_trusted_inner(&mut self, input: impl Read + Send, size: Option<u64>) -> Result<()> {
        self.ensure_reads()?;
        if let Some(size) = size {
            let nodes = usize::try_from(size / 48).unwrap_or(usize::MAX);
            self.t.reserve(nodes);
            self.exprs.dense.reserve(nodes);
        }
        let mut doc = crate::json::Document::default();
        crate::ingest::lines(input, |line_no, rest| {
            if line_no > 1 {
                if let Some(len) = self.fast_line(rest) {
                    return Ok(len);
                }
                if self.clique.is_none() && let Some((d, _, _, len)) = self.fast_declaration(rest) {
                    return self
                        .trusted_declaration(d, &[])
                        .map(|()| len)
                        .map_err(|e| e.context(&format!("line {line_no}")));
                }
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            let line = std::str::from_utf8(&rest[..len]).map_err(|_| "input is not valid UTF-8")?;
            let record = crate::ingest::decode(&mut doc, line);
            let result = if line_no == 1 {
                record.and_then(metadata)
            } else {
                record.and_then(|r| match r {
                    Record::Other(v) => self.trusted_record(v),
                    r => self.commit(r),
                })
            };
            result
                .map(|()| len)
                .map_err(|e| e.context(&format!("line {line_no}")))
        })?;
        self.flush()
    }

    /// Install trusted declaration `d`, a definition of the block `block` (empty for another declaration).
    fn trusted_declaration(&mut self, mut d: Decl, block: &[Name]) -> Result<()> {
        let name = d.name;
        self.trusted_dependencies(&d, block)?;
        if self.in_module() && let Some(Identity::Body { value, theorem: true }) = d.identity.as_deref() {
            d.identity = Some(Arc::new(Identity::theorem(
                crate::declaration::fingerprint_of(self, *value)?,
            )));
        }
        self.trusted_entry(d)?;
        if self.in_module() {
            self.register_installed(&[name], &[]);
        }
        self.count += 1;
        Ok(())
    }

    /// A trusted declaration's type and body name only declarations installed before it, as `install` requires of a
    /// checked one: every declaration a check reaches is then installed before the declaration it is reached from. An
    /// unsafe or partial declaration gets the scan of an uninterpreted one, in which a definition's body may use itself and
    /// the members of its block `block` not installed yet, as the members of a block installed whole may. A safe
    /// inductive or quotient block is admitted by its validator, which walks its members the same way; an unsafe inductive
    /// block's rows get the uninterpreted scan of their types (`trusted_unsafe_inductive`). Declarations installed from
    /// an artifact section or a loaded snapshot image are not walked here: that they are closed is a premise on the
    /// artifact, whose rows were walked when the build that wrote it installed them.
    fn trusted_dependencies(&mut self, d: &Decl, block: &[Name]) -> Result<()> {
        let value = match (&d.kind, d.identity.as_deref()) {
            (Kind::Definition { value, .. }, _) | (_, Some(Identity::Body { value, .. })) => Some(*value),
            _ => None,
        };
        if d.unsafe_ || d.partial {
            let rejects_unsafe = !d.unsafe_;
            self.check_uninterpreted_expr(d.ty, &d.params, &[], rejects_unsafe)
                .map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
            if let Some(value) = value {
                // The members of the block installed after it, which a block installed whole would have in scope; an
                // uninterpreted body is never unfolded, so no check reaches through it.
                let scope: Vec<(Name, usize)> = if matches!(d.kind, Kind::Definition { .. }) {
                    let later = block.iter().copied().filter(|n| *n != d.name && !self.env.decls().contains_key(n));
                    std::iter::once(d.name).chain(later).map(|n| (n, d.params.len())).collect()
                } else {
                    Vec::new()
                };
                self.check_uninterpreted_expr(value, &d.params, &scope, rejects_unsafe)
                    .map_err(|error| self.declaration_scope_error(error, d.name, value))?;
            }
            return Ok(());
        }
        self.check_dependencies(d.ty)?;
        if let Some(value) = value {
            self.check_dependencies(value)?;
        }
        Ok(())
    }

    fn trusted_entry(&mut self, d: Decl) -> Result<()> {
        self.reject_copy_name(d.name)?;
        if self.env.taken(d.name) {
            return Err(
                crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.env.names()[d.name as usize])),
            );
        }
        crate::builtins::validate(&mut self.t, &self.env, &crate::synthetic::Context::LIVE, &d)?;
        self.env.insert(d)?;
        Ok(())
    }

    fn trusted_record(&mut self, v: Value<'_>) -> Result<()> {
        if self.clique.is_some() && v.get("def").is_none() {
            return self.clique_complete();
        }
        if let Some(block) = v.get("inductive") {
            if self.trusted_unsafe_inductive(block)? {
                self.count += 1;
                return Ok(());
            }
            if self.in_module() {
                return self.trusted_inductive_record(v, block);
            }
            return self.record(v);
        }
        if let Some(quotient) = v.get("quot") {
            if self.in_module() {
                let name = self.constant_name(quotient.field("name")?)?;
                self.record(v)?;
                self.register_installed(&[name], &[]);
                return Ok(());
            }
            return self.record(v);
        }
        for key in ["axiom", "def", "opaque", "thm"] {
            if let Some(v) = v.get(key) {
                let kind = if key == "def" {
                    let value = self.expr(v.field("value")?)?;
                    let h = v.field("hints")?;
                    let hint = h.as_str().ok();
                    let hints = if hint.as_deref() == Some("abbrev") {
                        Hints::Abbrev
                    } else if hint.as_deref() == Some("opaque") {
                        Hints::Opaque
                    } else {
                        Hints::Regular(
                            u32::try_from(uint(h, "regular")?)
                                .map_err(|_| "definition height too big")?,
                        )
                    };
                    Kind::Definition { value, hints }
                } else if key == "axiom" {
                    Kind::Axiom
                } else {
                    Kind::Opaque
                };
                let mut d = self.base_decl(v, kind)?;
                let mut block = Vec::new();
                if key == "def" {
                    let safety = match &*v.field("safety")?.as_str()? {
                        "safe" => Safety::Safe,
                        "unsafe" => Safety::Unsafe,
                        "partial" => Safety::Partial,
                        _ => return Err("unknown definition safety".into()),
                    };
                    if !matches!(safety, Safety::Safe) {
                        block = self.constant_names(v.field("all")?)?;
                    }
                    if self.in_module() && !matches!(safety, Safety::Safe) && (self.clique.is_some() || block.len() > 1) {
                        return self.trusted_mutual_member(d, block, safety);
                    } else if self.clique.is_some() {
                        return self.clique_complete();
                    }
                    d.unsafe_ = matches!(safety, Safety::Unsafe);
                    d.partial = matches!(safety, Safety::Partial);
                }
                if key == "thm" || key == "opaque" {
                    d.identity = Some(Arc::new(Identity::Body {
                        value: self.expr(v.field("value")?)?, theorem: key == "thm",
                    }));
                }
                return self.trusted_declaration(d, &block);
            }
        }
        Err("unknown record".into())
    }

    fn trusted_inductive_record(&mut self, v: Value<'_>, block: Value<'_>) -> Result<()> {
        let mut members = Vec::new();
        for key in ["types", "ctors", "recs"] {
            for record in block.field(key)?.elements()? {
                members.push(self.constant_name(record.field("name")?)?);
            }
        }
        self.record(v)?;
        self.register_installed(&members, &[]);
        Ok(())
    }

    fn trusted_mutual_member(&mut self, d: Decl, all: Vec<Name>, safety: Safety) -> Result<()> {
        if all.is_empty() {
            return Err("empty mutual definition block".into());
        }
        self.clique_member(d, all.clone(), safety)?;
        if self.clique.is_none() {
            self.register_installed(&all, &[]);
        }
        Ok(())
    }

    /// Unsafe packages are uninterpreted: the evaluator sees ordinary opaque
    /// heads without constructors, inductive metadata or iota rules.
    fn trusted_unsafe_inductive(&mut self, block: Value<'_>) -> Result<bool> {
        exactly(block, &["types", "ctors", "recs"])?;
        let mut safety = None;
        for key in ["types", "ctors", "recs"] {
            for record in block.field(key)?.elements()? {
                let unsafe_ = flag(record, "isUnsafe")?;
                if let Some(old) = safety.replace(unsafe_)
                    && old != unsafe_
                {
                    return Err("inconsistent inductive block safety".into());
                }
            }
        }
        if safety != Some(true) {
            return Ok(false);
        }
        let module = self.in_module();
        if module && block.field("types")?.len() == 0 {
            return Err("empty trusted inductive block".into());
        }
        let mut members = Vec::new();
        for key in ["types", "ctors", "recs"] {
            for record in block.field(key)?.elements()? {
                let mut d = self.base_decl(record, Kind::Axiom)?;
                if key == "types" {
                    d.identity = Some(std::sync::Arc::new(crate::env::Identity::Inductive(Box::new(crate::env::InductiveIdentity {
                        params: uint(record, "numParams")?, indices: uint(record, "numIndices")?,
                        ctors: self.constant_names(record.field("ctors")?)?, all: self.constant_names(record.field("all")?)?,
                        nested: uint(record, "numNested")?, recursive: flag(record, "isRec")?,
                        reflexive: flag(record, "isReflexive")?, unsafe_: d.unsafe_,
                    }))));
                } else if key == "ctors" {
                    d.identity = Some(std::sync::Arc::new(crate::env::Identity::Constructor {
                        induct: self.constant_name(record.field("induct")?)?,
                        params: u32::try_from(uint(record, "numParams")?).map_err(|_| "numParams overflow")?,
                        fields: u32::try_from(uint(record, "numFields")?).map_err(|_| "numFields overflow")?,
                        unsafe_: d.unsafe_,
                    }));
                }
                let name = d.name;
                // Its types, constructors and recursors in that order, each naming only earlier rows of the block.
                self.check_uninterpreted_expr(d.ty, &d.params, &[], false)
                    .map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
                self.trusted_entry(d)?;
                if module {
                    members.push(name);
                }
            }
        }
        if module {
            self.register_installed(&members, &[]);
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests;
