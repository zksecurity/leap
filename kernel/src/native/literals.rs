//! Closed schemas for byte operations and the UTF-8 data projection of a string.
//! All checks run with native reductions disabled.
use super::*;

struct Bytes {
    byte: Expr,
    list: Expr,
    nil: Expr,
    cons: Expr,
    of_nat: Expr,
    array: Expr,
    mk: Expr,
}

impl Verifier<'_> {
    fn bytes(&mut self, k: Known) -> Option<Bytes> {
        let byte = self.c(k.uint8?);
        let list = self.en.t.constant(k.list?, &[0]);
        let nil = self.en.t.constant(k.list_nil?, &[0]);
        let cons = self.en.t.constant(k.list_cons?, &[0]);
        let array = self.en.t.constant(k.array_mk?, &[0]);
        Some(Bytes {
            byte,
            list: self.app(list, &[byte]),
            nil: self.app(nil, &[byte]),
            cons: self.app(cons, &[byte]),
            of_nat: self.c(k.uint8_of_nat?),
            array: self.app(array, &[byte]),
            mk: self.c(k.byte_array_mk?),
        })
    }

    fn pack_bytes(&mut self, b: &Bytes, xs: Expr) -> Expr {
        let data = self.app(b.array, &[xs]);
        self.app(b.mk, &[data])
    }

    /// The empty and cons equations on arbitrary lists, plus the head
    /// equation modulo 256 for indexing a list of literal bytes.
    pub(super) fn byte_schemas(&mut self, k: Known, name: Name, c: &Closure, size: bool) -> Option<()> {
        let b = self.bytes(k)?;
        let f = self.c(name);
        let nat = self.nat();
        let zero = self.zero();
        let (px, x) = self.hole();
        let (pxs, xs) = self.hole();
        let empty = self.pack_bytes(&b, b.nil);
        let cons = self.app(b.cons, &[x, xs]);
        let whole = self.pack_bytes(&b, cons);
        let tail = self.pack_bytes(&b, xs);
        if size {
            let lhs = self.app(f, &[empty]);
            self.holds(&[], nat, lhs, zero)?;
            let lhs = self.app(f, &[whole]);
            let len = self.app(f, &[tail]);
            let rhs = self.succ(len);
            return self.holds(&[(px, b.byte), (pxs, b.list)], nat, lhs, rhs);
        }
        let (pi, i) = self.hole();
        let lhs = self.app(f, &[empty, i]);
        self.holds(&[(pi, nat)], nat, lhs, zero)?;
        let succ = self.succ(i);
        let lhs = self.app(f, &[whole, succ]);
        let rhs = self.app(f, &[tail, i]);
        self.holds(&[(px, b.byte), (pxs, b.list), (pi, nat)], nat, lhs, rhs)?;
        let byte = self.app(b.of_nat, &[i]);
        let cons = self.app(b.cons, &[byte, xs]);
        let whole = self.pack_bytes(&b, cons);
        let lhs = self.app(f, &[whole, zero]);
        let modulus = self.lit(256);
        let rhs = self.app2(c.get("Nat.mod")?, i, modulus);
        self.holds(&[(pi, nat), (pxs, b.list)], nat, lhs, rhs)
    }

    pub(super) fn string_schemas(&mut self, env: &Environment, k: Known, c: &Closure) -> Option<()> {
        let b = self.bytes(k)?;
        let bytes = self.c(k.byte_array?);
        let char_ = self.c(k.char_?);
        let prop = self.prop();
        let ctor = constructor(env, k.string?, 0)?;
        let NodeView::Pi(_, rest) = self.en.t.view_node(env.decls().get(&ctor)?.ty) else {
            return None;
        };
        let NodeView::Pi(pred, _) = self.en.t.view_node(rest) else {
            return None;
        };
        let (pb, v) = self.hole();
        let pred = self.en.t.subst(pred, v);
        self.typed(&[(pb, bytes)], prop, pred)?;
        let l = self.logic(c)?;
        self.decides(
            l,
            Relation::Le(c.get("Nat.le")?),
            c.get("Nat.decLe")?,
            c.get("Nat.ble")?,
        )?;
        self.string_list_schemas(k, c, &b, bytes, char_)?;
        self.branch_schemas(l, c, b.list, char_)?;
        self.connective_schemas(env, l, c, false)?;
        self.connective_schemas(env, l, c, true)?;
        self.char_schemas(env, k, c, &b, char_)
    }

    fn string_list_schemas(&mut self, k: Known, c: &Closure, b: &Bytes, bytes: Expr, char_: Expr) -> Option<()> {
        let list = self.en.t.constant(k.list?, &[0]);
        let chars = self.app(list, &[char_]);
        let nil = self.en.t.constant(k.list_nil?, &[0]);
        let nil = self.app(nil, &[char_]);
        let cons = self.en.t.constant(k.list_cons?, &[0]);
        let flat = self.en.t.constant(c.get("List.flatMap")?, &[0, 0]);
        let encode = self.c(c.get("String.utf8EncodeChar")?);
        let flat = self.app(flat, &[char_, b.byte, encode]);
        let append = self.en.t.constant(c.get("List.append")?, &[0]);
        let append = self.app(append, &[b.byte]);
        let (pl, xs) = self.hole();
        let of_list = self.c(k.string_of_list?);
        let s = self.app(of_list, &[xs]);
        let lhs = self.en.t.node(Node::Proj(k.string?, 0, s));
        let tail = self.app(flat, &[xs]);
        let rhs = self.pack_bytes(b, tail);
        self.holds(&[(pl, chars)], bytes, lhs, rhs)?;
        let lhs = self.app(flat, &[nil]);
        self.holds(&[], b.list, lhs, b.nil)?;
        let (pc, ch) = self.hole();
        let head = self.app(encode, &[ch]);
        self.typed(&[(pc, char_)], b.list, head)?;
        let cs = self.app(cons, &[char_, ch, xs]);
        let lhs = self.app(flat, &[cs]);
        let rhs = self.app(append, &[head, tail]);
        self.holds(&[(pc, char_), (pl, chars)], b.list, lhs, rhs)?;
        let (px, x) = self.hole();
        let (pa, a) = self.hole();
        let (pb, ys) = self.hole();
        let app = self.app(append, &[a, ys]);
        self.typed(&[(pa, b.list), (pb, b.list)], b.list, app)?;
        let lhs = self.app(append, &[b.nil, ys]);
        self.holds(&[(pb, b.list)], b.list, lhs, ys)?;
        let xa = self.app(b.cons, &[x, a]);
        let lhs = self.app(append, &[xa, ys]);
        let rhs = self.app(b.cons, &[x, app]);
        self.holds(&[(px, b.byte), (pa, b.list), (pb, b.list)], b.list, lhs, rhs)
    }

    /// The Boolean evidence used by Nat.decLe, and the two eliminators
    /// at precisely the types where the encoding and Char.ofNat use them.
    fn branch_schemas(&mut self, l: Logic, c: &Closure, list: Expr, char_: Expr) -> Option<()> {
        let prop = self.prop();
        let boolean = self.c(self.bool_type()?);
        let (pp, p) = self.hole();
        let (pb, beta) = self.hole();
        let (pr, r) = self.hole();
        let (pd, d) = self.hole();
        let (pt, t) = self.hole();
        let (pe, e) = self.hole();
        let rt = self.reflects(l, beta, p);
        self.typed(&[(pp, prop), (pb, boolean)], prop, rt)?;
        let dp = self.decidable(l, p);
        let intro = self.intro(l, p, beta, r);
        self.typed(&[(pp, prop), (pb, boolean), (pr, rt)], dp, intro)?;
        let ite = self.c1(c.get("ite")?, 1);
        let dite = self.c1(l.dite, 1);
        let np = self.not(l, p);
        let tt = self.arrow(p, char_);
        let et = self.arrow(np, char_);
        let call = self.app(ite, &[list, p, d, t, e]);
        self.typed(&[(pp, prop), (pd, dp), (pt, list), (pe, list)], list, call)?;
        let call = self.app(dite, &[char_, p, d, t, e]);
        self.typed(&[(pp, prop), (pd, dp), (pt, tt), (pe, et)], char_, call)?;
        for v in [false, true] {
            let b = self.bool_lit(v)?;
            let rt = self.reflects(l, b, p);
            self.holds(&[(pp, prop)], prop, rt, if v { p } else { np })?;
            let dec = self.intro(l, p, b, r);
            let lhs = self.app(ite, &[list, p, dec, t, e]);
            self.holds(
                &[(pp, prop), (pr, rt), (pt, list), (pe, list)],
                list,
                lhs,
                if v { t } else { e },
            )?;
            if v {
                let lhs = self.app(dite, &[char_, p, dec, t, e]);
                let rhs = self.app(t, &[r]);
                self.holds(&[(pp, prop), (pr, rt), (pt, tt), (pe, et)], char_, lhs, rhs)?;
            }
        }
        Some(())
    }

    /// The successful cases for deciding the disjunction and conjunction
    /// in Nat.isValidChar. Constructor coordinates come from the reached types.
    fn connective_schemas(&mut self, env: &Environment, l: Logic, c: &Closure, and: bool) -> Option<()> {
        let conn = c.get(if and { "And" } else { "Or" })?;
        let inst = self.c(c.get(if and { "instDecidableAnd" } else { "instDecidableOr" })?);
        let prop = self.prop();
        let yes = self.bool_lit(true)?;
        let no = self.bool_lit(false)?;
        let (pp, p) = self.hole();
        let (pq, q) = self.hole();
        let (pa, a) = self.hole();
        let (pb, b) = self.hole();
        let pq_ty = self.app2(conn, p, q);
        self.typed(&[(pp, prop), (pq, prop)], prop, pq_ty)?;
        let dp = self.decidable(l, p);
        let dq = self.decidable(l, q);
        let ty = self.decidable(l, pq_ty);
        let call = self.app(inst, &[p, q, a, b]);
        self.typed(&[(pp, prop), (pq, prop), (pa, dp), (pb, dq)], ty, call)?;
        let rp = self.reflects(l, yes, p);
        let rq = self.reflects(l, yes, q);
        let rt = self.reflects(l, yes, pq_ty);
        let a_yes = self.intro(l, p, yes, a);
        let b_yes = self.intro(l, q, yes, b);
        let first = self.c(constructor(env, conn, 0)?);
        if and {
            let proof = self.app(first, &[p, q, a, b]);
            let ctx = [(pp, prop), (pq, prop), (pa, rp), (pb, rq)];
            self.typed(&ctx, rt, proof)?;
            let lhs = self.app(inst, &[p, q, a_yes, b_yes]);
            let rhs = self.intro(l, pq_ty, yes, proof);
            self.holds(&ctx, ty, lhs, rhs)
        } else {
            let proof = self.app(first, &[p, q, a]);
            self.typed(&[(pp, prop), (pq, prop), (pa, rp)], rt, proof)?;
            let lhs = self.app(inst, &[p, q, a_yes, b]);
            let rhs = self.intro(l, pq_ty, yes, proof);
            self.holds(&[(pp, prop), (pq, prop), (pa, rp), (pb, dq)], ty, lhs, rhs)?;
            let second = self.c(constructor(env, conn, 1)?);
            let proof = self.app(second, &[p, q, b]);
            self.typed(&[(pp, prop), (pq, prop), (pb, rq)], rt, proof)?;
            let np = self.reflects(l, no, p);
            let a_no = self.intro(l, p, no, a);
            let lhs = self.app(inst, &[p, q, a_no, b_yes]);
            let rhs = self.intro(l, pq_ty, yes, proof);
            self.holds(&[(pp, prop), (pq, prop), (pa, np), (pb, rq)], ty, lhs, rhs)
        }
    }

    /// Encode one through four bytes, building the list from its last
    /// continuation byte towards the leading byte.
    fn utf8_branch(&mut self, b: &Bytes, n: Expr, len: u32, ops: [Name; 3]) -> Expr {
        let [add, div, modulo] = ops;
        let mut xs = b.nil;
        let mut i = 0;
        while i < len {
            let value = if len == 1 {
                n
            } else {
                let part = if i == 0 {
                    n
                } else {
                    let scale = self.lit(1 << (6 * i));
                    self.app2(div, n, scale)
                };
                let (bits, prefix) = if i + 1 == len {
                    (7 - len, 256 - (1 << (8 - len)))
                } else {
                    (6, 128)
                };
                let modulus = self.lit(1 << bits);
                let payload = self.app2(modulo, part, modulus);
                let tag = self.lit(prefix);
                self.app2(add, payload, tag)
            };
            let byte = self.app(b.of_nat, &[value]);
            xs = self.app(b.cons, &[byte, xs]);
            i += 1;
        }
        xs
    }

    fn char_schemas(&mut self, env: &Environment, k: Known, c: &Closure, b: &Bytes, char_: Expr) -> Option<()> {
        let nat = self.nat();
        let ops = [c.get("Nat.add")?, c.get("Nat.div")?, c.get("Nat.mod")?];
        for op in ops {
            self.congruence(op, nat)?;
        }
        let (pn, n) = self.hole();
        let (ph, h) = self.hole();
        let le = c.get("Nat.le")?;
        let dec = c.get("Nat.decLe")?;
        let succ = self.succ(n);
        let lo = self.lit(0xd800);
        let hi = self.lit(0xe000);
        let end = self.lit(0x110000);
        let p = self.app2(le, succ, lo);
        let q = self.app2(le, hi, n);
        let r = self.app2(le, succ, end);
        let qr = self.app2(c.get("And")?, q, r);
        let valid = self.app2(c.get("Or")?, p, qr);
        let aux = self.app2(c.get("Char.ofNatAux")?, n, h);
        let encode = self.c(c.get("String.utf8EncodeChar")?);
        let lhs = self.app(encode, &[aux]);
        let ite = self.c1(c.get("ite")?, 1);
        let mut rhs = self.utf8_branch(b, n, 4, ops);
        for (len, bound) in [(3, 0xffff), (2, 0x7ff), (1, 0x7f)] {
            let limit = self.lit(bound);
            let cond = self.app2(le, n, limit);
            let decision = self.app2(dec, n, limit);
            let branch = self.utf8_branch(b, n, len, ops);
            rhs = self.app(ite, &[b.list, cond, decision, branch, rhs]);
        }
        self.holds(&[(pn, nat), (ph, valid)], b.list, lhs, rhs)?;

        let dp = self.app2(dec, succ, lo);
        let dq = self.app2(dec, hi, n);
        let dr = self.app2(dec, succ, end);
        let and = self.c(c.get("instDecidableAnd")?);
        let or = self.c(c.get("instDecidableOr")?);
        let dqr = self.app(and, &[q, r, dq, dr]);
        let decision = self.app(or, &[p, qr, dp, dqr]);
        let l = self.logic(c)?;
        let then_fn = self.lam(ph, valid, aux);
        let then_ty = self.arrow(valid, char_);
        self.typed(&[(pn, nat)], then_ty, then_fn)?;
        let of_nat = k.char_of_nat?;
        let Kind::Definition { value, .. } = env.decls().get(&of_nat)?.kind else {
            return None;
        };
        let else_fn = self.open_else(value, l.dite, n)?;
        let invalid = self.not(l, valid);
        let else_ty = self.arrow(invalid, char_);
        self.typed(&[(pn, nat)], else_ty, else_fn)?;
        let of_nat = self.c(of_nat);
        let lhs = self.app(of_nat, &[n]);
        let dite = self.c1(l.dite, 1);
        let rhs = self.app(dite, &[char_, valid, decision, then_fn, else_fn]);
        self.holds(&[(pn, nat)], char_, lhs, rhs)
    }

    /// Open only the unused branch of the exact five-argument dite spine.
    /// No pre-existing locals may alias the fresh placeholder for n.
    fn open_else(&mut self, value: Expr, dite: Name, n: Expr) -> Option<Expr> {
        let t = &mut self.en.t;
        let NodeView::Lam(_, body) = t.view_node(value) else {
            return None;
        };
        let NodeView::App(mut head, other) = t.view_node(body) else {
            return None;
        };
        for _ in 0..4 {
            let NodeView::App(f, _) = t.view_node(head) else {
                return None;
            };
            head = f;
        }
        yes(matches!(t.view_node(head), NodeView::Const(f, _) if f == dite))?;
        for e in [body, other] {
            yes(t.free_at(e) == 0 && t.short_bound_at(e) <= 1)?;
        }
        Some(t.subst(other, n))
    }
}

fn constructor(env: &Environment, n: Name, index: usize) -> Option<Name> {
    let Kind::Inductive { ctors, .. } = &env.decls().get(&n)?.kind else {
        return None;
    };
    ctors.get(index).copied()
}
