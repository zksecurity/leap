//! Immutable diagnostic codes are read back after a checking call unwinds.
use super::*;

pub(super) enum DiagnosticExpr {
    Value(V),
    Source(EnvId, Expr),
    Application(V, V),
    Projection(V, Name, u32),
}

pub(super) enum DiagnosticKind {
    Mismatch(Mismatch),
    FunExpected {
        expr: DiagnosticExpr,
        error: Error,
    },
    TypeExpected {
        expr: DiagnosticExpr,
    },
    InvalidProj {
        expr: DiagnosticExpr,
        error: Error,
    },
    ExprTypeMismatch {
        expr: V,
        expected_type: V,
    },
    LetTypeMismatch {
        binder: Expr,
        given_type: V,
        expected_type: V,
    },
    AppTypeMismatch {
        app: DiagnosticExpr,
        fn_type: Ty,
        arg_type: V,
    },
}

#[derive(Clone, Copy)]
struct DiagnosticState {
    d: u32,
    depth: u32,
    eager: bool,
    probe: Option<u32>,
    aborted: Option<ProbeAbort>,
}

/// Value handles and their immutable binder context, independent of unwind depth.
pub(crate) struct PendingDiagnostic {
    pub(super) kind: DiagnosticKind,
    state: DiagnosticState,
    binders: Vec<(DiagnosticState, V, Option<Expr>)>,
}

impl Engine<'_> {
    #[cold]
    pub(crate) fn diagnostic_context(&self) -> LocalContext {
        let locals = self.locals.iter().enumerate().map(|(i, &(ty, value))| {
            let index = i as u32;
            let mut binder = None;
            for &(local, source) in &self.local_binders {
                if local == index {
                    binder = Some(source);
                    break;
                }
            }
            LocalDeclaration { index, ty, value, binder, binder_origin: None }
        }).collect();
        LocalContext { locals, bound: Vec::new() }
    }

    fn diagnostic_state(&self) -> DiagnosticState {
        DiagnosticState {
            d: self.d,
            depth: self.depth,
            eager: self.eager,
            probe: self.probe,
            aborted: self.aborted,
        }
    }

    fn restore_diagnostic_state(&mut self, state: DiagnosticState) {
        self.d = state.d;
        self.depth = state.depth;
        self.eager = state.eager;
        self.probe = state.probe;
        self.aborted = state.aborted;
    }

    #[cold]
    #[inline(never)]
    pub(super) fn diagnostic(&mut self, kind: DiagnosticKind) -> Fail {
        let state = self.diagnostic_state();
        self.fail(Failure::Diagnostic(Box::new(PendingDiagnostic {
            kind,
            state,
            binders: Vec::new(),
        })))
    }

    #[cold]
    #[inline(never)]
    pub(super) fn replace_invalid_proj(&mut self, env: EnvId, e: Expr) {
        let state = self.diagnostic_state();
        if let Some(Failure::Diagnostic(diagnostic)) = self.failure.as_mut()
            && let DiagnosticKind::InvalidProj { expr, .. } = &mut diagnostic.kind
        {
            *expr = DiagnosticExpr::Source(env, e);
            diagnostic.state = state;
            diagnostic.binders.clear();
        }
    }

    /// Record a binder after its depth has been unwound, without touching syntax.
    #[cold]
    #[inline(never)]
    pub(super) fn binder_failure(&mut self, dom: V) -> Fail {
        let state = self.diagnostic_state();
        if let Some(Failure::Diagnostic(diagnostic)) = self.failure.as_mut() {
            diagnostic.binders.push((state, dom, None));
        }
        Fail
    }

    /// Attach the exact source node to the binder just unwound by `under`.
    #[cold]
    #[inline(never)]
    pub(super) fn source_binder(&mut self, binder: Expr) -> Fail {
        if let Some(Failure::Diagnostic(diagnostic)) = self.failure.as_mut() {
            let len = diagnostic.binders.len();
            if len > 0 {
                diagnostic.binders[len - 1].2 = Some(binder);
            }
        }
        Fail
    }
}

/// Instantiate source syntax for a diagnostic without normalizing the
/// application whose typing failed. Missing pruned cells are unmentioned.
#[cold]
pub(super) fn diagnostic_expr(engine: &mut Engine<'_>, env: EnvId, e: Expr) -> Result<Expr> {
    let len = engine.s.envs[env.0 as usize].len;
    engine.exact_vars(e, false);
    let variables = engine.s.exact_vars[&e].clone();
    if variables.last().is_some_and(|&i| i >= len) {
        return Err(engine.fail("loose bound variable"));
    }
    let mut mentioned = variables.len();
    let mut values = Vec::with_capacity(len as usize);
    for i in (0..len).rev() {
        let term = if mentioned > 0 && variables[mentioned - 1] == i {
            mentioned -= 1;
            let value = engine.lookup(env, i)?;
            engine.quote(value)?
        } else {
            // This slot is absent from the source expression, including
            // below binders. Its replacement is never inspected.
            engine.t.node(Node::Sort(0))
        };
        values.push(term);
    }
    let subst = engine.s.envs[env.0 as usize].subst;
    let e = if subst == NONE {
        e
    } else {
        let params = engine.s.substs[subst as usize].params.clone();
        let mut levels = engine
            .view()
            .levels(engine.s.substs[subst as usize].levels)
            .to_vec();
        for level in &mut levels {
            *level = engine.export_level(*level);
        }
        engine.t.instantiate_levels(e, &params, &levels)
    };
    Ok(engine.t.subst_many(e, &values))
}

fn diagnostic_term(engine: &mut Engine<'_>, expr: DiagnosticExpr) -> Result<Expr> {
    match expr {
        DiagnosticExpr::Value(value) => engine.quote(value),
        DiagnosticExpr::Source(env, expr) => diagnostic_expr(engine, env, expr),
        DiagnosticExpr::Application(function, arg) => {
            let function = engine.quote(function)?;
            let arg = engine.quote(arg)?;
            Ok(engine.t.app(function, arg))
        }
        DiagnosticExpr::Projection(value, name, index) => {
            let value = engine.quote(value)?;
            Ok(engine.t.node(Node::Proj(name, index, value)))
        }
    }
}

fn build_diagnostic(engine: &mut Engine<'_>, kind: DiagnosticKind) -> Result<Error> {
    let lctx = LocalContext::default();
    Ok(match kind {
        DiagnosticKind::Mismatch(m) => {
            let domain = engine.quote(m.dom)?;
            let arg_type = engine.quote(m.at)?;
            let ft = engine.ty_value(m.fn_type)?;
            let fn_type = engine.quote(ft)?;
            let mut prefix = m.e;
            for _ in 0..m.remaining {
                if let NodeView::App(function, _) = engine.view().view_node(prefix) {
                    prefix = function;
                }
            }
            let app = diagnostic_expr(engine, m.env, prefix)?;
            Error::with_presentation(
                KernelException::AppTypeMismatch {
                    lctx,
                    app,
                    fn_type,
                    arg_type,
                },
                Presentation::Application {
                    app: m.e,
                    arg: m.a,
                    domain,
                    arg_type,
                    depth: engine.d,
                },
            )
        }
        DiagnosticKind::FunExpected { expr, error } => {
            let expr = diagnostic_term(engine, expr)?;
            error.replace_exception(KernelException::FunExpected { lctx, expr })
        }
        DiagnosticKind::TypeExpected { expr } => {
            let expr = diagnostic_term(engine, expr)?;
            Error::structured(
                KernelException::TypeExpected { lctx, expr },
                "type expected",
            )
        }
        DiagnosticKind::InvalidProj { expr, error } => {
            let proj = diagnostic_term(engine, expr)?;
            error.replace_exception(KernelException::InvalidProj { lctx, proj })
        }
        DiagnosticKind::ExprTypeMismatch {
            expr,
            expected_type,
        } => {
            let expr = engine.quote(expr)?;
            let expected_type = engine.quote(expected_type)?;
            Error::structured(
                KernelException::ExprTypeMismatch {
                    lctx,
                    expr,
                    expected_type,
                },
                "String literal constructor form does not have type String",
            )
        }
        DiagnosticKind::LetTypeMismatch {
            binder,
            given_type,
            expected_type,
        } => {
            let given_type = engine.quote(given_type)?;
            let expected_type = engine.quote(expected_type)?;
            Error::structured(
                KernelException::LetTypeMismatch {
                    lctx,
                    binder,
                    given_type,
                    expected_type,
                },
                "let value type mismatch",
            )
        }
        DiagnosticKind::AppTypeMismatch {
            app,
            fn_type,
            arg_type,
        } => {
            let app = diagnostic_term(engine, app)?;
            let ft = engine.ty_value(fn_type)?;
            let fn_type = engine.quote(ft)?;
            let arg_type = engine.quote(arg_type)?;
            Error::structured(
                KernelException::AppTypeMismatch {
                    lctx,
                    app,
                    fn_type,
                    arg_type,
                },
                "application type mismatch",
            )
        }
    })
}

/// Read back only at the public checking boundary, with the captured context.
fn exception(engine: &mut Engine<'_>, mut failure: Failure) -> Error {
    loop {
        let pending = match failure {
            Failure::Error(error) => return error,
            Failure::Diagnostic(pending) => pending,
        };
        let saved = engine.diagnostic_state();
        engine.restore_diagnostic_state(pending.state);
        let mut result = build_diagnostic(engine, pending.kind);
        for (state, domain, binder) in pending.binders {
            engine.restore_diagnostic_state(state);
            result = match result {
                Err(Fail) => {
                    engine.binder_failure(domain);
                    if let Some(binder) = binder {
                        engine.source_binder(binder);
                    }
                    Err(Fail)
                }
                Ok(mut error) => {
                    if error.local_context_mut().is_some() {
                        match engine.quote(domain) {
                            Ok(ty) => {
                                error.local_context_mut().unwrap().bound.insert(
                                    0,
                                    LocalDeclaration {
                                        index: state.d,
                                        ty,
                                        value: None,
                                        binder,
                                        binder_origin: None,
                                    },
                                );
                                Ok(error)
                            }
                            Err(Fail) => Err(Fail),
                        }
                    } else {
                        Ok(error)
                    }
                }
            };
        }
        engine.restore_diagnostic_state(saved);
        match result {
            Ok(error) => return error,
            Err(Fail) => failure = engine.take_failure(),
        }
    }
}

pub(super) fn verdict<T>(engine: &mut Engine<'_>, result: Result<T>) -> crate::check::Result<T> {
    match result {
        Ok(value) => Ok(value),
        Err(Fail) => {
            let failure = engine.take_failure();
            // A check stopped for a missing native verdict runs again from the start (`check::check_declaration`,
            // `Input::query`), which drops this error unread: it gets no diagnostic.
            if engine.wanted().is_some() {
                return Err(Error::Unsupported("stopped for a native verdict".into()));
            }
            let mut error = exception(engine, failure);
            if let Some(lctx) = error.local_context_mut() {
                lctx.locals = engine.diagnostic_context().locals;
            }
            error.attach(&mut engine.t, engine.env);
            Err(error)
        }
    }
}
