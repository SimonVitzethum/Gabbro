//! Statements: which values have moved away on which way, what loops and handlers leave behind.
use super::expr::show_use;
use super::fun::{Change, Fail, Fun, LoopState, Moved, Place, ScopeJobs, Var};
use super::ty::*;
use super::typ::{literal_value, number_literal};
use crate::base::ast::{self, Arm, Bind, Body, End, Ep, Loop, Match, Pat, Sk, K, S};
use crate::base::name::{name, Name};
use crate::base::tree::Np;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

/// The variable that a mark such as `x.f` or `x=none` belongs to.
fn root(x: &str) -> &str {
    x.split(['.', '=']).next().unwrap()
}

/// Variables that the statements assign to, and everything below them.
fn assigned(b: &Body) -> Moved {
    let mut all = Moved::new();
    ast::each(b, &mut |s| {
        if let Sk::Assign { p, .. } = &s.k {
            let mut y = p;
            while let K::Fld(a, _) | K::Idx(a, _) | K::Un(_, a) = &y.k {
                y = a;
            }
            all.extend(y.id());
        }
    });
    all
}

fn fails(end: &End) -> Fail {
    if end.is_none() { Fail::Nobody } else { Fail::Else }
}

/// The value the guard of a `with` belongs to.
fn guarded(g: &Ep) -> &Ep {
    let mut g = g;
    while let K::Call(a, _) | K::Gen(a, _) | K::Try(a) = &g.k {
        g = a;
    }
    match &g.k {
        K::Fld(a, _) => a,
        _ => g,
    }
}

impl Fun<'_> {
    /// Does a failure lose nothing: are its linear arguments values made there of parts that are not linear?
    fn gives_back_nothing(&self, e: &Ep) -> bool {
        let linear = |x: &Ep| self.c.linear(&self.c.i(x).ty);
        let Some((_, ar)) = e.call() else { return false };
        ar.iter().filter(|x| linear(&x.1)).all(|(_, x)| match x.call() {
            Some((_, inner)) => {
                let made = self.c.i(x).ctor.is_some();
                made && !inner.iter().any(|y| linear(&y.1) && !matches!(y.1.k, K::Dot(_)))
            }
            None => matches!(x.k, K::Dot(_)),
        })
    }
    pub fn block(&mut self, b: &Body, extra: Option<(Name, T, usize)>) {
        self.vars.push(vec![]);
        if let Some((n, t, l)) = extra {
            self.declare(n, t, Change::No, l);
        }
        let mut last = 0;
        for s in b {
            if self.moved.is_none() {
                self.err(s.l, "value-unused", "a statement that no way reaches");
                break;
            }
            self.stmt(s);
            last = s.l;
        }
        self.check_end(self.vars.len() - 1, last, "the end of its block", false);
        self.leave_scope();
    }
    fn leave_scope(&mut self) {
        let scope = self.vars.pop().unwrap();
        if let Some(m) = &mut self.moved {
            m.retain(|x| !scope.iter().any(|v| v.0 == root(x)));
        }
    }
    /// The ways that meet again must have moved the same linear values.
    fn merge(&mut self, ways: Vec<Option<Moved>>, l: usize) -> Option<Moved> {
        let ways: Vec<Moved> = ways.into_iter().flatten().collect();
        let mut all: Moved = ways.iter().flatten().copied().collect();
        if ways.is_empty() {
            return None;
        }
        for x in all.clone() {
            if ways.iter().all(|w| w.contains(x)) {
                continue;
            }
            if x.contains('=') {
                all.remove(x);
            } else if self.get(root(x)).is_some_and(|v| self.c.linear(&v.t)) {
                self.err(l, "value-leaked", format!("{x} is consumed on one path only"));
            }
        }
        Some(all)
    }
    /// The variables that a failed call gives back under their names; None where the error holds something without one.
    pub fn handed_back(&self, e: &Ep, error: &T) -> Option<Moved> {
        let mut args: Vec<&Ep> = match &e.k {
            K::Lend(x, ..) => vec![x],
            K::Call(_, a) => a.iter().map(|x| &x.1).collect(),
            _ => return None,
        };
        let info = self.c.i(e);
        args.extend(&info.receiver);
        args.retain(|x| {
            let t = &self.c.i(x).ty;
            self.c.linear(t) && !t.is_ref()
        });
        if error.n() != "NotStarted" {
            let held = error.arg(0).to_string();
            args.retain(|x| error.n() == "Rejected" && self.c.i(x).ty.to_string() == held);
            if args.len() != 1 {
                return None;
            }
        }
        args.into_iter().map(|x| self.path(x)).collect()
    }
    /// The path after an expression that failed.
    /// `binds`: something is bound to the value, so its block has to leave.
    fn handler(&mut self, e: &Ep, end: &End, want: &T, l: usize, binds: bool) {
        let (named, body) = match end {
            End::None => return,
            End::Val(v) => {
                self.need_failure(e, l);
                let t = self.ex(v, want);
                return self.expect(want, &t, l, "else ");
            }
            End::Block(n, b) | End::Arm(n, b) => (*n, b),
        };
        self.need_failure(e, l);
        let info = self.c.i(e).clone();
        let after = self.moved.clone();
        let holds = self.c.linear(&info.error) || info.holds;
        let back = if named.is_none() && holds { self.handed_back(e, &info.error) } else { None };
        if let (Some(b), Some(m)) = (&back, &mut self.moved) {
            m.retain(|x| !b.contains(x));
        }
        let back = back.is_some_and(|b| !b.is_empty());
        let lost = self.c.linear(&info.error) && !back && !self.gives_back_nothing(e);
        let error = if info.error.is_nil() { T::Any } else { info.error };
        let extra = (named.is_some() || lost).then(|| (named.unwrap_or("the error"), error, l));
        let kept_snap = self.kept_snap();
        self.block(body, extra);
        let kept_else = std::mem::replace(&mut self.kept, kept_snap);
        self.kept_join(&kept_else);
        if binds && !matches!(end, End::Arm(..)) && self.moved.is_some() {
            self.err(l, "handler-falls-through", "");
        }
        let failed = self.moved.take();
        self.moved = self.merge(vec![after, failed], l);
    }
    pub fn need_failure(&mut self, e: &Ep, l: usize) {
        if self.c.i(e).error.is_nil() {
            self.err(l, "value-unused", "else after an expression that cannot fail");
        }
    }
    fn bind(&mut self, b: &Bind, t: &T, l: usize) {
        match b {
            Bind::Skip => {
                if self.c.linear(t) {
                    self.err(l, "value-leaked", format!("_ drops {t}"));
                }
            }
            Bind::Name { n, mutable, l } => {
                let change = if *mutable { Change::Yes } else { Change::No };
                self.declare(n, t.clone(), change, *l);
            }
            Bind::Parts(bs) => {
                let parts: &[(Name, T)] = if let T::Tuple(p) = t { p } else { &[] };
                if !t.is_any() && parts.len() != bs.len() {
                    self.err(l, "type-mismatch", format!("parts of {t}"));
                }
                for (i, (part, x)) in bs.iter().enumerate() {
                    let named = if let (None, Bind::Name { n, .. }) = (part, x) { &Some(*n) } else { part };
                    if let (Some(n), Some(p)) = (named, parts.get(i)) {
                        if p.0 != *n {
                            self.err(l, "argument-mismatch", format!("{n}: the part at this place is {}", p.0));
                        }
                    }
                    self.bind(x, parts.get(i).map_or(&T::Any, |p| &p.1), l);
                }
            }
        }
    }
    fn stmt(&mut self, s: &Arc<S>) {
        let l = s.l;
        match &s.k {
            Sk::Let { b, t, v, end } => self.let_stmt(b, t.as_ref(), v.as_ref(), end, l),
            Sk::Assign { p, op, v, end } => self.assign(s, p, op, v, end),
            Sk::Expr { e, end } => self.expr_stmt(e, end, l),
            Sk::Assert(e) => {
                self.clause_stmt(e, "assert");
                if matches!(e.k, K::Lit(_, "false")) {
                    self.moved = None;
                }
            }
            Sk::Defer { b, on_error } => {
                let before = self.moved.clone().unwrap_or_default();
                self.block(b, None);
                if let Some(m) = &self.moved {
                    let new: Moved = m.difference(&before).copied().collect();
                    if *on_error {
                        self.error_groups.push(new.iter().filter(|x| !x.contains('=')).copied().collect());
                        self.deferred_error.extend(new);
                    } else {
                        self.deferred.extend(new);
                    }
                    self.moved = Some(before);
                }
            }
            Sk::Return { v, end, err, parts } => self.return_stmt(v.as_ref(), end, err.as_ref(), parts.as_ref(), l),
            Sk::Jump { word, label } => self.jump(word, *label, l),
            Sk::Block(b) => self.block(b, None),
            Sk::Repeated { attribute, b, e } => self.repeated(attribute, b, e.as_ref(), l),
            Sk::If { c, a, e, when, .. } => {
                let t = self.ex(c, &boolean());
                if !when {
                    self.expect(&boolean(), &t, l, "if ");
                }
                let before = self.moved.clone();
                let kept_before = self.kept_snap();
                self.block(a, None);
                let first = std::mem::replace(&mut self.moved, before);
                let kept_first = std::mem::replace(&mut self.kept, kept_before.clone());
                if let Some(e) = e {
                    self.block(e, None);
                }
                let second = self.moved.take();
                self.moved = self.merge(vec![first, second], l);
                self.kept_join(&kept_first);
            }
            Sk::Match { e, arms, form } => self.match_stmt(e, arms, *form, l),
            Sk::With { guards, b, e, name } => self.with_stmt(guards, b, e.as_ref(), *name, l),
            Sk::Loop(x) => self.loop_stmt(x, l),
        }
    }
    /// The origins a record or tuple built here keeps in its fields, for
    /// the local `n` it is bound to (`box.r` where `box` was built with
    /// `r: &t.rows[0]`): each field stands for the origins of its argument.
    fn field_origins_of(&mut self, n: Name, v: &Ep) {
        let mut e = v;
        while let K::Un(op, a) = &e.k {
            if matches!(&**op, "&" | "&mut" | "*") { e = a; } else { break; }
        }
        if matches!(e.k, K::Call(..)) && self.c.i(e).ctor.is_some() {
            let ty = self.c.i(e).ty.clone();
            let members = self.c.members(&ty);
            let filled = self.c.i(e).filled.clone();
            let ar = filled.as_ref().map(|a| &a[..]).unwrap_or_else(|| match &e.k { K::Call(_, ar) => ar, _ => &[] });
            let mut map: std::collections::HashMap<Name, std::collections::BTreeSet<Name>> = std::collections::HashMap::new();
            for (i, (an, ae)) in ar.iter().enumerate() {
                if let Some(field) = an.or_else(|| members.get(i).map(|m| m.0)) {
                    // Only a field that holds a borrow stands for its
                    // argument's origins; a plain field (an `atomic[u64]`
                    // built here) stands for itself, and recording the
                    // argument's unknown origin (`?`) would name the
                    // field itself unknown wherever it is touched.
                    if self.carries(&self.c.i(ae).ty.clone()) {
                        let set: std::collections::BTreeSet<Name> = self.origins(ae).into_iter().collect();
                        map.insert(field, set);
                    }
                }
            }
            if !map.is_empty() {
                self.field_places.insert(n, map);
            }
        } else if let Some(head) = e.id() {
            if let Some(m) = self.field_places.get(&head).cloned() {
                self.field_places.insert(n, m);
            }
        }
    }
    /// A case word (`.none`) among real places is no place: the value
    /// carries no borrow on that way.
    fn live_origins(set: std::collections::BTreeSet<Name>) -> std::collections::BTreeSet<Name> {
        if set.iter().any(|o| !o.starts_with('.')) {
            set.into_iter().filter(|o| !o.starts_with('.')).collect()
        } else {
            set
        }
    }
    fn part_fields(&mut self, t: &T) -> Vec<(Name, T)> {
        match t.deref() {
            T::Tuple(p) => p.to_vec(),
            _ => self.c.members(t),
        }
    }
    fn is_record_ty(&self, t: &T) -> bool {
        t.deref().decl().is_some_and(|d| matches!(self.c.d(d).kind, "record" | "union"))
    }
    /// Record the origins of a binding: a borrow local stands for the
    /// origins of its value, each part of a destructuring for the origins
    /// of that field of its value, where the value is not known by a field.
    fn record_origins(&mut self, b: &Bind, v: &Ep, t: &T) {
        match b {
            Bind::Name { n, .. } => {
                if self.carries(t) {
                    let set: std::collections::BTreeSet<Name> = Self::live_origins(self.origins(v).into_iter().collect());
                    if !(set.len() == 1 && set.contains(n)) {
                        self.places.insert(*n, set);
                    }
                }
                self.field_places.remove(n);
                self.field_origins_of(*n, v);
            }
            Bind::Parts(bs) => {
                let ty = self.c.i(v).ty.clone();
                let members = self.part_fields(&ty);
                for (i, (pname, sub)) in bs.iter().enumerate() {
                    let field = pname.or_else(|| members.get(i).map(|m| m.0));
                    let mut base: std::collections::BTreeSet<Name> = std::collections::BTreeSet::new();
                    if let (Some(head), Some(f)) = (v.id(), field.filter(|f| !f.is_empty())) {
                        if let Some(m) = self.field_places.get(&head).and_then(|m| m.get(f)) {
                            base = m.clone();
                        }
                    }
                    if base.is_empty() {
                        // A part of a tuple stands for the whole value's
                        // origins; a field of a record for that field's.
                        let suffix = self.is_record_ty(&ty);
                        base = self.origins(v).iter().map(|o| match field.filter(|f| !f.is_empty()) {
                            Some(f) if suffix => name(&format!("{o}.{f}")),
                            _ => *o,
                        }).collect();
                    }
                    let sub_t = members.get(i).map(|m| m.1.clone()).unwrap_or(T::Any);
                    self.record_origins_from(sub, base, &sub_t);
                }
            }
            Bind::Skip => {}
        }
    }
    fn record_origins_from(&mut self, b: &Bind, base: std::collections::BTreeSet<Name>, t: &T) {
        match b {
            Bind::Name { n, .. } => {
                let base = Self::live_origins(base);
                if self.carries(t) && !(base.len() == 1 && base.contains(n)) {
                    self.places.insert(*n, base);
                }
            }
            Bind::Parts(bs) => {
                let members = self.part_fields(t);
                let suffix = self.is_record_ty(t);
                for (i, (pname, sub)) in bs.iter().enumerate() {
                    let field = pname.or_else(|| members.get(i).map(|m| m.0));
                    let sub_base: std::collections::BTreeSet<Name> = base.iter().map(|o| match field.filter(|f| !f.is_empty()) {
                        Some(f) if suffix => name(&format!("{o}.{f}")),
                        _ => *o,
                    }).collect();
                    let sub_t = members.get(i).map(|m| m.1.clone()).unwrap_or(T::Any);
                    self.record_origins_from(sub, sub_base, &sub_t);
                }
            }
            Bind::Skip => {}
        }
    }
    fn let_stmt(&mut self, b: &Bind, t: Option<&Np>, v: Option<&Ep>, end: &End, l: usize) {
        self.c.hold = self.vars.iter().flatten().map(|v| v.0).collect();
        let (gs, own) = (self.gs.clone(), self.own.clone());
        let w = t.map_or(T::Nil, |t| self.c.typ(t, self.m, &gs, (!own.is_nil()).then_some(&own)));
        self.c.hold.clear();
        let Some(v) = v else {
            self.bind(b, &w, l);
            if let Bind::Name { n, mutable, .. } = b {
                if !mutable {
                    self.vars.last_mut().unwrap().last_mut().unwrap().1.change = Change::Once;
                }
                if w.is_nil() || self.c.linear(&w) {
                    self.move_away(n);
                }
            }
            return;
        };
        let mut t = self.ex_as(v, &w, Place::Value, fails(end));
        self.expect(&w, &t, l, "let ");
        let mut of_clauses = false;
        v.visit(&mut |e| of_clauses |= matches!(e.k, crate::base::ast::K::Sum(..) | crate::base::ast::K::Quant(..)));
        fn all_lit(e: &Ep) -> bool {
            match &e.k {
                K::Lit(..) => true,
                K::Bin(_, a, b) => all_lit(a) && all_lit(b),
                K::Un(_, a) => all_lit(a),
                K::As(a, _) => all_lit(a),
                _ => false,
            }
        }
        if t.is_literal() && w.is_nil() && !of_clauses && (t != T::Int || all_lit(v)) {
            self.err(l, "type-needed", "let with a literal");
            t = T::Any;
        }
        if w.is_nil() && matches!(t, T::Fn(_) | T::Ctor(_) | T::Word(_) | T::Mod(_) | T::Method(..)) {
            self.err(l, "type-mismatch", "not a value");
            t = T::Any;
        }
        let t = if w.is_nil() { t } else { w };
        self.handler(v, end, &t, l, !matches!(b, Bind::Skip));
        self.bind(b, &t, l);
        if let Bind::Name { n, .. } = b {
            let h = self.expr_holds(v);
            self.kept.insert(*n, h.clone());
            self.ever.insert(*n, h);
            self.stands_for(n, v, &t);
            match self.loan_of(v).filter(|_| t.is_ref()) {
                Some(holder) => self.seen_by.insert(n, holder),
                None => self.seen_by.remove(n),
            };
            // The places the local stands for, through borrows and fields, so
            // an atomic operation through it names those places in the uses.
            self.record_origins(b, v, &t);
        }
        if matches!(b, Bind::Parts(_)) {
            self.record_origins(b, v, &t);
            let h = self.expr_holds(v);
            for n in super::fun::bind_names(b) {
                self.kept.entry(n).or_default().extend(h.iter().copied());
                self.ever.entry(n).or_default().extend(h.iter().copied());
            }
        }
        if let (Bind::Name { n, .. }, true) = (b, v.is_dot("none")) {
            self.move_away(name(&format!("{n}=none")));
        }
    }
    fn assign(&mut self, s: &S, p: &Ep, op: Name, v: &Ep, end: &End) {
        let l = s.l;
        let target = p.id().and_then(|n| self.get(n).cloned().map(|v| (n, v)));
        let (mut full, mut gone) = (false, false);
        // Until the value is there, a variable without one has nothing to lose.
        let empty = p.id().filter(|n| self.has_moved(n));
        let pt = match &target {
            Some((n, var)) => {
                self.c.i_mut(p).ty = var.t.clone();
                full = self.assign_variable(n, var, l);
                var.t.clone()
            }
            None => {
                let t = self.ex_place(p);
                if !self.mutable(p) && !self.has_given() {
                    self.err(l, "assign-immutable", Self::txt(p));
                }
                gone = self.path(p).is_some_and(|p| self.has_moved(p));
                self.assign_place(p, &t, op, l);
                t
            }
        };
        let once = target.as_ref().is_some_and(|t| t.1.change == Change::Once);
        if op == "=" && !pt.is_nil() && !pt.is_ref() && self.c.has_place(&pt) && !self.has_given() && !once {
            self.err(l, "place-named", format!("{}: {pt}", Self::txt(p)));
        }
        let want = self.lift(&pt).clone();
        empty.into_iter().for_each(|n| self.move_away(n));
        let t = self.ex_as(v, &want, Place::Value, fails(end));
        empty.into_iter().for_each(|n| self.come_back(n));
        if let (true, Some(n)) = (pt.is_nil(), p.id()) {
            // the first arm of a `let` with a choice gives the variable its type
            if t.is_literal() {
                self.err(l, "type-needed", "let with a literal");
            }
            let t = if t.is_literal() { T::Any } else { t.clone() };
            self.vars.iter_mut().flatten().rev().find(|v| v.0 == n).unwrap().1.t = t.clone();
            self.c.i_mut(p).ty = t;
        }
        if self.c.linear(&pt) && op == "=" {
            match p.id() {
                Some(n) => self.fill_variable(s, n, &pt, v, full),
                None if pt.n() == "optional" => {
                    let path = self.path(p);
                    if !gone && !path.is_some_and(|p| self.has_moved(p)) {
                        self.c.overwrites.insert(s.id);
                    }
                    if let Some(p) = path {
                        self.come_back(&format!("{p}=none"));
                    }
                }
                None => {}
            }
        }
        if op == "=" {
            if pt.is_ref() && !t.is_nil() && !t.is_ref() {
                self.err(l, "type-mismatch", format!("{pt} = {t}"));
            } else {
                self.expect(&pt, &t, l, "assignment ");
            }
        } else {
            // Every compound assignment computes from the place and the right side, the
            // result standing in the place: it is refused where the right side's level is
            // not at or below the place's — shifts included, whose amount stands where
            // the result is computed from.
            let (place, rhs) = (pt.deref().clone(), t.deref().clone());
            let top = crate::sem::Sem::level_const;
            let bad = match (top(&place), top(&rhs)) {
                (Some(p), Some(r)) => !self.c.level_le(r, p),
                (Some(_), None) => rhs.n() == "secret" && matches!(rhs.args().get(1), Some(T::Gen(_))),
                (None, _) => rhs.n() == "secret",
                _ => false,
            };
            if bad {
                self.err(l, "flow-forbidden", format!("{pt} {op} {t}"));
            } else if matches!(op, "<<=" | ">>=" | "<<%=") && self.c.has_secret(&t) && place.n() != "secret" {
                self.err(l, "flow-forbidden", format!("assignment {op} shifts {pt} by labelled {t}"));
            } else if !self.c.fits(&want, &t) {
                self.err(l, "type-mismatch", format!("{pt} {op} {t}"));
            }
        }
        if let Some(n) = p.id() {
            self.stands_for(n, v, &pt);
            if self.carries(&pt) || self.carries(&t) {
                let os = self.origins(v);
                let e = self.places.entry(n).or_default();
                e.extend(os);
                let cleaned = Self::live_origins(std::mem::take(e));
                *e = cleaned;
            }
            self.field_places.remove(&n);
            self.field_origins_of(n, v);
        } else {
            if let K::Fld(a, f) = &p.k {
                if let Some(head) = a.id() {
                    let os: std::collections::BTreeSet<Name> = self.origins(v).into_iter().collect();
                    self.field_places.entry(head).or_default().insert(*f, os);
                }
            }
            // An assignment to a part reached by an index adds its origins
            // to the whole local: which element is not known here, so the
            // set of the local grows (never shrinks) by the value put in.
            let mut head_expr = p;
            let mut by_index = false;
            loop {
                match &head_expr.k {
                    K::Fld(a, _) | K::Un(_, a) => head_expr = a,
                    K::Idx(a, _) | K::Idxn(a, _) => {
                        by_index = true;
                        head_expr = a;
                    }
                    _ => break,
                }
            }
            if by_index {
                if let Some(head) = head_expr.id() {
                    if self.carries(&pt) || self.carries(&t) {
                        let os = self.origins(v);
                        let e = self.places.entry(head).or_default();
                        e.extend(os);
                        let cleaned = Self::live_origins(std::mem::take(e));
                        *e = cleaned;
                    }
                }
            }
        }
        // Behind `else` the assignment has not happened.
        let set = p.id().filter(|_| once).map(|n| name(&format!("{n}=set")));
        empty.into_iter().for_each(|n| self.move_away(n));
        set.into_iter().for_each(|n| self.come_back(n));
        self.handler(v, end, &pt, l, true);
        empty.into_iter().for_each(|n| self.come_back(n));
        {
            let mut head = p;
            loop {
                match &head.k {
                    K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _) | K::Un(_, a) => head = a,
                    _ => break,
                }
            }
            if let Some(r) = head.id() {
                let h = self.expr_holds(v);
                self.kept.entry(r).or_default().extend(h.iter().copied());
                self.ever.entry(r).or_default().extend(h);
            }
        }
        if self.moved.is_some() {
            set.into_iter().for_each(|n| self.move_away(n));
        }
    }
    /// Does the variable hold a linear value that the assignment would lose?
    fn assign_variable(&mut self, n: Name, v: &Var, l: usize) -> bool {
        let mut full = false;
        if self.c.linear(&v.t) {
            if self.has_moved(n) {
                self.come_back(n);
            } else if !self.has_moved(&format!("{n}=none")) && !v.t.is_ref() {
                full = true;
            }
        }
        match v.change {
            Change::No => self.err(l, "assign-immutable", n),
            Change::Once => {
                let set = name(&format!("{n}=set"));
                if self.has_moved(set) {
                    self.err(l, "assign-immutable", format!("{n} has its value"));
                }
                self.move_away(set);
            }
            _ => {}
        }
        full
    }
    /// A key for a place behind `&out`, whose old value is none at the entry of the
    /// function: the first write loses nothing, a second one loses the first.
    fn out_key(&self, p: &Ep) -> Option<Name> {
        let (mut x, mut behind_out) = (p, false);
        loop {
            match &x.k {
                K::Un("*", a) => {
                    behind_out |= self.c.i(a).ty.mode() == Some("out");
                    x = a;
                }
                K::Fld(a, _) | K::Idx(a, _) => x = a,
                K::Id(n) => {
                    behind_out |= self.get(n).is_some_and(|v| v.t.mode() == Some("out"));
                    return behind_out.then(|| name(&format!("{n}=out:{}", Self::txt(p))));
                }
                _ => return None,
            }
        }
    }
    fn assign_place(&mut self, p: &Ep, t: &T, op: Name, l: usize) {
        if !self.c.linear(t) {
            return;
        }
        if op == "=" {
            if let Some(key) = self.out_key(p) {
                if self.has_moved(&key) {
                    self.err(l, "value-leaked", format!("the old value of {} is lost", Self::txt(p)));
                } else {
                    self.move_away(key);
                }
                return;
            }
        }
        let path = self.path(p);
        let gone = path.is_some_and(|p| self.has_moved(p));
        if op == "=" && t.n() != "optional" && !gone && !self.c.m(self.m).text.contains("given(") {
            self.err(l, "value-leaked", format!("the old value of {} is lost", Self::txt(p)));
        } else if gone {
            self.come_back(path.unwrap());
        }
    }
    fn fill_variable(&mut self, s: &S, n: Name, t: &T, v: &Ep, full: bool) {
        let kept = full && !self.has_moved(n);
        if t.n() == "optional" {
            if kept {
                self.c.overwrites.insert(s.id);
            }
        } else if kept {
            self.err(s.l, "value-leaked", format!("the old value of {n} is lost"));
        }
        if let Some(m) = &mut self.moved {
            let part = format!("{n}.");
            m.remove(n);
            m.retain(|x| !(x.ends_with("=none") && (x.starts_with(&part) || root(x) == n)));
        }
        if v.is_dot("none") {
            self.move_away(name(&format!("{n}=none")));
        }
    }
    /// Does a type in scope say what is given back later?
    fn has_given(&mut self) -> bool {
        let all: Vec<Di> = self.vars.iter().flatten().filter_map(|v| v.1.t.deref().decl()).collect();
        all.into_iter().any(|i| {
            let text = self.c.d(i).node.text();
            // Also through an end, a record that holds a common owner of the one with the invariant.
            let kept = crate::base::rx::rx(r"own\[common\[(\w+)").cap(&text).and_then(|c| self.c.find_d(self.m, c.g(1)));
            text.contains("given(") || kept.is_some_and(|x| self.c.d(x).node.text().contains("given("))
        })
    }
    fn expr_stmt(&mut self, e: &Ep, end: &End, l: usize) {
        let t = self.ex_as(e, &T::Nil, Place::Value, fails(end));
        let want = if matches!(end, End::Block(..) | End::Arm(..)) { T::Nil } else { t.clone() };
        self.handler(e, end, &want, l, false);
        let info = self.c.i(e).clone();
        if self.c.linear(&t) {
            let of = e.parts().first().map_or("", |x| Self::txt(x));
            self.err(l, "value-leaked", format!("result {t} of {of} is not used"));
        } else if !matches!(e.k, K::Call(..) | K::Try(_)) {
            self.err(l, "value-unused", Self::txt(e));
        } else if !(t.is_unit() || matches!(&t, T::Tuple(p) if p.is_empty()) || t.is_never() || t.is_any() || t.is_nil() || info.never) {
            self.err(l, "value-unused", format!("{} gives {t}", Self::txt(e)));
        }
        if info.never || t.is_never() && !end.is_none() {
            self.moved = None;
        }
    }
    fn return_stmt(
        &mut self, v: Option<&Ep>, end: &End, err: Option<&Ep>, parts: Option<&Vec<(Name, Ep)>>, l: usize,
    ) {
        if self.loops.iter().any(|x| x.linear) {
            self.err(l, "value-leaked", "return leaves a loop that takes its source apart");
        }
        let s = self.c.signature(self.i);
        let r = &s.result;
        if let Some(e) = err {
            if s.error.is_nil() {
                self.err(l, "type-mismatch", "fail in a function that cannot fail");
            }
            let t = self.ex(e, &s.error);
            self.expect(&s.error, &t, l, "error ");
        } else if let Some(parts) = parts {
            let begun = self.waiting.len();
            for (n, x) in parts {
                let pt = match r {
                    T::Tuple(p) => p.iter().find(|p| p.0 == *n).map(|p| p.1.clone()),
                    _ => None,
                };
                if pt.is_none() {
                    self.err(l, "type-mismatch", format!("no result part {n}"));
                }
                let pt = pt.unwrap_or(T::Nil);
                let t = self.ex(x, &pt);
                self.expect(&pt, &t, l, &format!("part {n} "));
                self.waits_for_call(x);
            }
            self.waiting.truncate(begun);
        } else if let Some(v) = v {
            let t = self.ex_as(v, r, Place::Value, fails(end));
            if r.is_ref() && !t.is_nil() && !t.is_ref() {
                self.err(l, "type-mismatch", format!("return expected {r} got {t}"));
            } else {
                self.expect(r, &t, l, "return ");
            }
            self.handler(v, end, r, l, true);
        } else if !r.is_unit() {
            self.err(l, "return-missing", "return without a value");
        }
        // Leaving by `return` or `fail` joins every scope stood open here.
        self.implicit_scope_waits(l, 0, false);
        {
            let mut given: BTreeSet<Name> = BTreeSet::new();
            if let Some(e) = err {
                given.extend(self.expr_holds(e));
            }
            if let Some(vv) = v {
                given.extend(self.expr_holds(vv));
            }
            if let Some(parts) = parts {
                for (_, x) in parts {
                    given.extend(self.expr_holds(x));
                }
            }
            self.ends_check(l, &given);
        }
        self.check_end(0, l, "this return", err.is_some());
        self.moved = None;
    }
    fn jump(&mut self, word: Name, label: Option<Name>, l: usize) {
        let to = |x: &LoopState| label.is_none() || x.label == label;
        if word == "break" {
            let passed = self.loops.iter().rev().position(to).map_or(self.loops.len(), |i| i + 1);
            if self.loops.iter().rev().take(passed).any(|x| x.linear) {
                self.err(l, "value-leaked", "break leaves a loop that takes its source apart");
            }
        }
        let Some(i) = self.loops.iter().rposition(to) else {
            self.err(l, "name-unknown", format!("loop {}", label.unwrap_or("")));
            self.moved = None;
            return;
        };
        let depth = self.loops[i].depth;
        // A jump out joins the scopes it leaves and, out of a pool loop, its passes.
        self.implicit_scope_waits(l, 0, false);
        if self.loops[i].on_pool {
            let (no_wait, spinning) = (self.loops[i].no_wait.clone(), self.loops[i].spinning.clone());
            self.pool_wait(l, &no_wait, &spinning);
        }
        self.check_end(depth, l, word, false);
        let outer = |x: &Name| self.vars[..depth].iter().flatten().any(|v| v.0 == root(x));
        let way: Moved = self.moved.take().unwrap_or_default().into_iter().filter(outer).collect();
        let x = &mut self.loops[i];
        if word == "break" { &mut x.breaks } else { &mut x.passes }.push(way);
    }
    /// A block that runs several times does nothing that cannot be repeated, and says what follows when the runs differ.
    fn repeated(&mut self, attribute: Name, b: &Body, e: Option<&(Option<Name>, Body)>, l: usize) {
        let (before, uses) = (self.moved.clone(), std::mem::take(&mut self.uses));
        let kept_before = self.kept_snap();
        self.block(b, None);
        let kept_first = std::mem::replace(&mut self.kept, kept_before);
        if !matches!(attribute, "@protected(.detect)" | "@protected(.correct)") {
            self.err(l, "attribute-impossible", format!("{attribute} before a block"));
        }
        if let Some(text) = unrepeatable(&self.uses) {
            self.err(l, "attribute-impossible", format!("the block uses {text}"));
        }
        self.uses.extend(uses);
        let first = std::mem::replace(&mut self.moved, before.clone());
        let taken = |x: &&Name| !x.contains('=') && !before.as_ref().is_some_and(|b| b.contains(*x));
        if let Some(x) = first.iter().flatten().find(taken) {
            self.err(l, "attribute-impossible", format!("{x} is consumed in each run"));
        }
        let Some((n, e)) = e else {
            self.err(l, "attribute-impossible", "a protected block without else");
            self.moved = first;
            return;
        };
        self.block(e, n.map(|n| (n, T::Any, l)));
        let second = self.moved.take();
        self.moved = self.merge(vec![first, second], l);
        self.kept_join(&kept_first);
    }
    fn with_stmt(
        &mut self, guards: &[(Option<Name>, Ep)], b: &Body, e: Option<&Body>, error: Option<Name>, l: usize,
    ) {
        let marks = (self.spinning.len(), self.held.len(), self.no_event.len(), self.no_wait.len());
        let scope_mark = self.scope_jobs.len();
        let before = self.moved.clone();
        self.vars.push(vec![]);
        for (n, g) in guards {
            self.guard(*n, g, e.is_some(), l);
        }
        // One name for the value of a failure is one way of failing.
        let mut ways: Vec<T> = vec![];
        for (_, g) in guards {
            let t = self.c.i(if let K::Try(x) = &g.k { x } else { g }).error.clone();
            if !t.is_nil() && !ways.contains(&t) {
                ways.push(t);
            }
        }
        if error.is_some() && ways.len() > 1 {
            self.err(l, "type-mismatch", format!("else with a value after {} and {}", ways[0], ways[1]));
        }
        let kept_before = self.kept_snap();
        self.block(b, None);
        let kept_main = std::mem::replace(&mut self.kept, kept_before);
        // The end of the block joins what the scope started, while the locks
        // that stood held outside it are still held.
        self.implicit_scope_waits(l, scope_mark, true);
        let mut out = self.moved.take();
        self.vars.pop();
        self.spinning.truncate(marks.0);
        self.held.truncate(marks.1);
        self.no_event.truncate(marks.2);
        self.no_wait.truncate(marks.3);
        if let Some(e) = e {
            self.moved = before;
            self.block(e, error.map(|n| (n, T::Any, l)));
            let other = self.moved.take();
            out = self.merge(vec![out, other], l);
        }
        self.kept_join(&kept_main);
        self.moved = out;
    }
    fn guard(&mut self, n: Option<Name>, g: &Ep, has_else: bool, l: usize) {
        let inner = if let K::Try(x) = &g.k { x } else { g };
        self.c.i_mut(inner).guard = true;
        self.taken.clear();
        let fail = if has_else && g.call().is_some() { Fail::Else } else { Fail::Nobody };
        let t = self.ex_as(g, &T::Nil, Place::Value, fail);
        let of = guarded(inner);
        let place = Self::txt(of);
        if let Some(n) = n {
            self.declare(n, t.clone(), Change::Guard, l);
            self.guards.insert(n, place);
            let os: std::collections::BTreeSet<Name> = self.origins(of).into_iter().collect();
            if !os.is_empty() {
                self.places.insert(n, os);
            }
        }
        // A job scope joins its jobs when it ends: from now on they are judged
        // against what stands held (this guard itself holds no lock).
        if t.deref().n() == "job_scope" {
            if let Some(n) = n {
                self.scope_jobs.push(ScopeJobs {
                    name: n,
                    jobs: vec![],
                    held: self.held.clone(),
                    no_wait: self.no_wait.clone(),
                    spinning: self.spinning.clone(),
                    reported: vec![],
                    said: vec![],
                });
            }
        }
        let of_t = self.c.i(of).ty.clone();
        let lock = of_t.deref();
        if matches!(lock.n(), "locked" | "rw_locked" | "monitor" | "durable" | "spin_locked" | "per_context") {
            let keys = if matches!(lock.n(), "locked" | "rw_locked" | "spin_locked") {
                self.lock_keys(of)
            } else if self.get(place).is_none() || self.c.signature(self.i).params.iter().any(|x| x.0 == place) {
                vec![self.lock_key(of)]
            } else {
                vec![]
            };
            self.held.extend(keys);
            let outside = lock.n() == "locked" && matches!(lock.arg(1), T::Const(".outside"));
            if lock.n() == "per_context" {
                self.no_wait.push(("wait-misplaced", place.to_string()));
            } else if !outside {
                self.no_event.push(place);
            }
        }
        // A guard that is no method of a lock, as `locks.both`, holds what its `uses` says.
        else if inner.call().is_some() && !self.taken.is_empty() {
            self.no_event.push(self.taken[0]);
            let taken = std::mem::take(&mut self.taken);
            self.held.extend(taken);
        }
        if t.deref().n() == "section" {
            self.no_wait.push(("wait-misplaced", "a reader section".into()));
        }
        if of_t.to_string().contains("spin_locked") {
            self.spinning.push(place.to_string());
        }
        if matches!(t.deref().n(), "quiet" | "steady") {
            self.spinning.push(t.deref().n().to_string());
        }
    }
    /// What a pass that runs in lanes does and lanes cannot.
    fn not_in_lanes(&mut self, b: &Body) {
        let mut found = vec![];
        crate::base::ast::each(b, &mut |s| {
            if let Sk::With { .. } = s.k {
                found.push((s.l, "a pass holds a guard".to_string()));
            }
            for e in s.exprs() {
                e.visit(&mut |x| {
                    let K::Call(f, _) = &x.k else { return };
                    let t = |e: &Ep| self.c.i(e).ty.clone();
                    if let T::Fn(_) = t(f) {
                        if self.c.i(x).func.is_none() {
                            found.push((x.l, "a function that is known only at run time".to_string()));
                        }
                    }
                    if let K::Fld(a, _) = &f.k {
                        match t(a).deref() {
                            T::Dyn(_) => found.push((x.l, "a function that is known only at run time".to_string())),
                            a if a.n() == "atomic" => found.push((x.l, "an atomic operation".to_string())),
                            _ => {}
                        }
                    }
                });
            }
        });
        found.into_iter().for_each(|(l, t)| self.err(l, "kernel-form", t));
    }
    /// A sum of floats whose passes several workers run needs its order written.
    fn order_open(&mut self, x: &Loop, written: bool) {
        let b = &x.b;
        let mut folds = crate::base::ast::folds(b);
        if let Some(Bind::Name { n, .. }) = &x.v {
            folds.remove(n);
        }
        folds.retain(|n, _| self.vars.iter().flatten().any(|v| v.0 == *n));
        let (mut found, mut bad) = (vec![], vec![]);
        crate::base::ast::each(b, &mut |s| {
            let Sk::Assign { p, v, .. } = &s.k else { return };
            let n = if let K::Un("*", a) = &p.k { a.id() } else { p.id() };
            let Some(op) = n.and_then(|n| folds.get(n)) else { return };
            let t = self.c.i(p).ty.to_string();
            if op.starts_with(|c: char| c.is_alphabetic()) && !matches!(*op, "min" | "max") {
                let e = v.call().and_then(|(_, a)| a.last()).map(|a| self.c.i(&a.1).ty.deref().to_string());
                if e.as_ref().is_some_and(|e| *e != t && !e.starts_with("integer")) {
                    bad.push((s.l, format!("{op} folds {} into {t}", e.unwrap())));
                }
                found.push(s.l);
                return;
            }
            if ["+", "*"].contains(op) && ["f16", "bf16", "f32", "f64"].iter().any(|f| t.contains(f)) {
                found.push(s.l);
            }
        });
        bad.into_iter().for_each(|(l, t)| self.err(l, "passes-conflict", t));
        if written {
            return;
        }
        found.into_iter().for_each(|l| self.err(l, "approximate-result", "the order of a sum of floats".to_string()));
    }
    /// In `for f in fields::[S]()` the type of a field is known only by its interface.
    fn field_of(&mut self, s: &Ep) -> Option<T> {
        let f = self.c.i(s).func.map(|f| self.c.d(f)).filter(|f| f.name == "fields" && f.m == self.c.core)?;
        let of = self.c.i(s).bound.as_ref()?.get("S").cloned();
        let bound = match &of {
            Some(T::Gen(g)) => self.bounds(g).iter().find_map(|b| b.strip_prefix("fields[")?.strip_suffix(']')).map(name),
            _ => None,
        };
        let Some(bound) = bound else {
            self.err(s.l, "type-mismatch", format!("{} takes an S: fields[I]", f.name));
            return None;
        };
        let g = name(&format!("the field of line {}", s.l));
        if !self.gs.contains(&g) {
            Arc::make_mut(&mut self.d).gens.push((g, vec![bound]));
            self.gs.push(g);
        }
        Some(borrow("", self.c.core_t("Field", vec![of.unwrap(), T::Gen(g)])))
    }
    /// Is it an array, or what leads to one? Then its elements have numbers.
    fn has_places(&self, s: &Ep) -> bool {
        let mut t = self.c.i(s).ty.deref();
        while matches!(t.n(), "own" | "lent" | "common") {
            t = t.arg(0);
        }
        t.is_any() || t.element().is_some()
    }
    fn loop_stmt(&mut self, x: &Loop, l: usize) {
        let mut it = x.src.as_ref().map_or(T::Nil, |s| self.source(s));
        if let Some(t) = x.src.as_ref().and_then(|s| self.field_of(s)) {
            it = t;
        }
        if let Some(s) = &x.src {
            self.c.i_mut(s).each = Some(it.clone());
        }
        if x.down && x.src.as_ref().is_some_and(|s| !s.is_range() && !self.has_places(s)) {
            self.err(l, "type-mismatch", "a source that counts by itself has no last element to begin with".to_string());
        }
        if let Some(on) = &x.on {
            let t = self.ex(on, &T::Nil);
            self.uses.insert(("wait", ""));
            if t.deref().n() != "workers" {
                self.err(l, "type-mismatch", format!("the passes run on {t}, not a pool of workers"));
            }
        }
        if let Some(Some(n)) = &x.lanes {
            let t = self.ex(n, &usize_());
            self.expect(&usize_(), &t, l, "lanes ");
            let mut open = false;
            n.visit(&mut |x| open |= x.id().is_some_and(|n| self.vars.iter().flatten().any(|v| v.0 == n)));
            if open {
                self.err(n.l, "not-constant", "how many lanes".to_string());
            }
        }
        if let Some(c) = &x.c {
            let t = self.ex(c, &boolean());
            self.expect(&boolean(), &t, l, "while ");
        }
        if x.n.is_some() && x.src.as_ref().is_some_and(|s| s.is_range()) {
            self.err(l, "type-mismatch", "a range has no elements to count".to_string());
        }
        let count = |n: &Name| (*n, Var { t: usize_(), change: Change::No, l });
        let mut var: Vec<_> = x.n.iter().map(count).collect();
        if let Some(Bind::Name { n, .. }) = &x.v {
            var.push((*n, Var { t: it.clone(), change: Change::No, l }));
        }
        self.vars.push(var);
        if let (Some(Bind::Name { n, .. }), Some(s)) = (&x.v, &x.src) {
            if it.is_ref() && matches!(it.deref().n(), "locked" | "rw_locked" | "spin_locked") {
                let key = name(self.lock_key(s).trim_end_matches("[]"));
                self.behind.insert(n, [key].into());
            }
        }
        x.clauses.iter().for_each(|(kind, c)| self.clause_stmt(c, kind));
        for e in &x.left {
            let crate::base::ast::K::Call(f, _) = &e.k else { continue };
            let crate::base::ast::K::Fld(p, n) = &f.k else { continue };
            let t = self.ex_place(p);
            if self.method(&t, n).is_some() {
                self.clause_stmt(e, "decreases");
                self.c.measures.insert(e.id);
            }
        }
        self.vars.pop();
        let set = assigned(&x.b);
        if let Some(m) = &mut self.moved {
            m.retain(|x| !x.contains("=none") || !set.contains(root(x)));
        }
        let before = self.moved.clone().unwrap_or_default();
        let linear = x.on.is_none()
            && x.src.as_ref().is_some_and(|s| {
                let t = &self.c.i(s).ty;
                !s.is_range() && self.c.linear(t) && t.n() != "lent"
            });
        let depth = self.vars.len();
        self.loops.push(LoopState {
            linear,
            label: x.label,
            depth,
            breaks: vec![],
            passes: vec![],
            on_pool: x.on.is_some(),
            no_wait: self.no_wait.clone(),
            spinning: self.spinning.clone(),
        });
        if let Some(v) = &x.v {
            self.vars.push(vec![]);
            if let Some(n) = x.n {
                self.bind(&Bind::Name { n, mutable: false, l }, &usize_(), l);
            }
            self.bind(v, &it, l);
            if let Some(src) = &x.src {
                let h = self.expr_holds(src);
                for n in super::fun::bind_names(v) {
                    self.kept.entry(n).or_default().extend(h.iter().copied());
                    self.ever.entry(n).or_default().extend(h.iter().copied());
                }
            }
            if self.carries(&it) {
                if let Some(src) = &x.src {
                    let elem: std::collections::BTreeSet<Name> = self.origins(src).iter()
                        .map(|o| if o.contains('[') { *o } else { name(&format!("{o}[]")) }).collect();
                    match v {
                        Bind::Name { n, .. } => { self.places.insert(*n, elem); }
                        _ => {
                            let inner = it.deref().clone();
                            self.record_origins_from(v, elem, &inner);
                        }
                    }
                }
            }
        }
        let uses = std::mem::take(&mut self.uses);
        // The origins at the loop head are a fixed point, not one walk: a
        // variable assigned at the end of a pass is used at its head with
        // the places of both. Walk the body once as written; where a
        // pass leaves a local standing for more places than it had at
        // the head, walk it again from the joined head (errors of the
        // further walks are dropped, their uses kept) until the joined
        // head stops growing. The state the first walk left stands.
        let snap_head = self.loop_snap();
        self.block(&x.b, None);
        let mut body_uses = std::mem::take(&mut self.uses);
        let snap_first = self.loop_snap();
        let mut head_places = join_places(&snap_head.places, &snap_first.places);
        let mut head_fields = join_field_places(&snap_head.field_places, &snap_first.field_places);
        for _ in 0..8 {
            if head_places == snap_head.places && head_fields == snap_head.field_places {
                break;
            }
            self.loop_restore(&snap_head);
            self.places = head_places.clone();
            self.field_places = head_fields.clone();
            let err_mark = self.c.errs.len();
            self.block(&x.b, None);
            self.c.errs.truncate(err_mark);
            body_uses.extend(std::mem::take(&mut self.uses));
            let grown_places = join_places(&head_places, &self.places);
            let grown_fields = join_field_places(&head_fields, &self.field_places);
            if grown_places == head_places && grown_fields == head_fields {
                break;
            }
            head_places = grown_places;
            head_fields = grown_fields;
        }
        self.loop_restore(&snap_first);
        self.places = head_places;
        self.field_places = head_fields;
        self.uses = body_uses;
        if x.lanes.is_some() {
            if let Some(text) = unrepeatable(&self.uses) {
                self.err(l, "kernel-form", format!("a pass uses {text}"));
            }
            self.not_in_lanes(&x.b);
        }
        if x.on.is_some() {
            self.order_open(x, matches!(x.lanes, Some(Some(_))));
        }
        self.uses.extend(uses);
        if x.v.is_some() {
            self.check_end(self.vars.len() - 1, l, "the end of a pass", false);
            self.leave_scope();
        }
        let state = self.loops.pop().unwrap();
        if state.on_pool {
            self.pool_wait(l, &state.no_wait, &state.spinning);
        }
        for way in state.passes.iter().chain(&self.moved.clone()) {
            self.check_pass(way, &before, l);
        }
        let bounded = x.clauses.iter().any(|c| c.0 == "bounded");
        let mut ways: Vec<Option<Moved>> = state.breaks.into_iter().map(Some).collect();
        if let Some(e) = &x.e {
            self.moved = Some(before.clone());
            self.block(e, None);
            ways.push(self.moved.take());
        }
        if bounded != x.e.is_some() && (x.e.is_some() || x.kind == "loop") {
            self.err(l, "failure-unhandled", if bounded { "" } else { "else without bounded" });
        }
        if x.kind != "loop" {
            ways.push(Some(before));
        }
        self.moved = self.merge(ways, l);
        if let Some(src) = &x.src {
            let sp = self.path(src).unwrap_or_else(|| Self::txt(src));
            let r = super::first_part(&sp);
            if let Some(h) = self.kept.get_mut(&name(r)) {
                h.retain(|q| !(*q == sp || q.starts_with(&format!("{sp}."))));
            }
        }
    }
    /// A pass leaves behind what it found.
    fn check_pass(&mut self, way: &Moved, before: &Moved, l: usize) {
        let odd = way.symmetric_difference(before).filter(|x| !x.contains('='));
        let odd: Vec<Name> =
            odd.filter(|x| self.get(root(x)).is_some_and(|v| self.c.linear(&v.t))).copied().collect();
        if !odd.is_empty() {
            self.err(l, "used-after-move", format!("{} consumed in a loop pass", odd.join(", ")));
        }
    }
    fn clause_stmt(&mut self, e: &Ep, kind: &str) {
        let before = std::mem::replace(&mut self.clause, true);
        let t = self.ex(e, &T::Nil);
        self.clause = before;
        if kind == "bounded" {
            // A number of passes, or the time after which none begins.
            if t.n() == "deadline" {
                self.uses.insert(("wait", "event"));
            } else if !t.is_int() && !t.is_literal() && !t.is_any() {
                self.err(e.l, "type-mismatch", format!("bounded by {t}"));
            }
        }
        let stated = kind == "assert" && t.is_unit() && e.call().is_some();
        if matches!(kind, "assert" | "invariant") && !stated {
            self.expect(&boolean(), &t, e.l, "clause ");
        }
    }
    /// The type of what a source gives, one at a time.
    pub fn source(&mut self, src: &Ep) -> T {
        if let Some((f, a)) = src.call().filter(|c| self.clause && c.0.id() == Some("ring")) {
            let _ = f;
            let t = self.ex(&a[1].1, &T::Nil);
            return self.lift(&t).clone();
        }
        if let K::Rng(_, a, b) = &src.k {
            let x = self.ex(a, &T::Nil);
            let y = self.ex(b, if x == T::Int { &T::Nil } else { &x });
            if x != T::Int && y != T::Int {
                self.expect(&x, &y, src.l, "range ");
            }
            let t = if x == T::Int { y } else { x };
            return if t == T::Int { usize_() } else { self.lift(&t).clone() };
        }
        // A linear source, or a field of a record that is at hand, goes to the loop.
        let whole = src.id().and_then(|n| self.get(n)).is_some_and(|v| self.c.linear(&v.t));
        let place = if whole { Place::Value } else { Place::Named };
        let t = self.ex_as(src, &T::Nil, place, Fail::Nobody);
        if matches!(src.k, K::Fld(..)) && !t.is_ref() && self.c.linear(&t) {
            self.take(src, &t);
        }
        let mode = t.mode().unwrap_or("");
        let mut q = t.deref();
        if q.exposed() || self.c.i(src).shared {
            self.err(src.l, "shared-access", Self::txt(src));
        }
        for _ in 0..3 {
            if matches!(q.n(), "own" | "lent" | "common") && !(q.arg(0).n() == "pages" && q.arg(0).decl().is_none()) {
                q = q.arg(0);
            }
        }
        if q.is_any() {
            return T::Any;
        }
        if let Some(x) = q.element() {
            // An array named alone, or written there, is taken apart.
            return if t.is_ref() { borrow(mode, x.clone()) } else { x.clone() };
        }
        // The loop takes a place `&mut`, since its source counts by itself.
        if src.is_place() && !t.is_ref() && !self.c.linear(q) && !self.mutable(src) {
            self.err(src.l, "assign-immutable", format!("the loop changes {}", Self::txt(src)));
        }
        match q.n() {
            "drain" => return q.arg(0).clone(),
            "passes" => {
                let kept = self.c.i(src).source_mode.unwrap_or("mut");
                return borrow(if mode.is_empty() { kept } else { mode }, q.arg(0).clone());
            }
            _ => {}
        }
        let q = q.clone();
        if let Some((f, st)) = self.method(&q, "next") {
            self.c.i_mut(src).next = Some(f);
            // A linear source belongs to the loop, so the loop has to know how it ends.
            if !t.is_ref() && self.c.linear(&q) {
                match self.method(&q, "end").filter(|_| self.meets(&q, "Draining", self.m)) {
                    Some((end, _)) => {
                        let eparams: Vec<Name> = self.c.signature(end).params.iter().map(|x| x.0).collect();
                        for u in self.c.uses_of(end) {
                            let hd = u.1.split('.').next().unwrap_or("").split('[').next().unwrap_or("");
                            if matches!(u.0, "read" | "write" | "shared" | "atomic" | "touch" | "lock") && eparams.contains(&name(hd)) {
                                continue;
                            }
                            self.uses.insert(u);
                        }
                    }
                    None => self.err(src.l, "value-leaked", format!("nothing ends {q} behind the loop: it is no Draining")),
                }
            }
            return self.result_for(f, &st);
        }
        self.err(src.l, "type-mismatch", format!("for over {t}"));
        T::Any
    }
    fn match_stmt(&mut self, e: &Ep, arms: &[Arm], form: Match, l: usize) {
        let t = self.ex(e, &T::Nil);
        let mut q = self.lift(t.deref()).clone();
        if q.n() == "own" {
            q = q.arg(0).clone();
        }
        let union = q.decl().filter(|d| self.c.d(*d).kind == "union");
        let before = self.moved.clone();
        let origins = self.origins(e);
        let mut m = Matched { t: t.clone(), q, union, seen: vec![], ranges: vec![], texts: vec![], rest: false, made: false, origins };
        let mut ways = vec![];
        let kept_before = self.kept_snap();
        let mut kept_ways: Vec<HashMap<Name, BTreeSet<Name>>> = vec![];
        for a in arms {
            self.moved = before.clone();
            self.kept = kept_before.clone();
            m.made |= matches!(a.pats[..], [Pat::Rest]);
            if m.made && self.nothing_left(&m) {
                continue;
            }
            self.vars.push(vec![]);
            for (i, p) in a.pats.iter().enumerate() {
                self.pattern(&mut m, p, i == 0, a.l);
            }
            self.block(&a.b, None);
            if form == Match::Let && matches!(a.pats[..], [Pat::Skip]) && self.moved.is_some() {
                self.err(a.l, "handler-falls-through", "the block of a `let` with a case");
            }
            self.check_end(self.vars.len() - 1, a.l, "the end of the arm", false);
            self.leave_scope();
            ways.push(self.moved.take());
            kept_ways.push(std::mem::take(&mut self.kept));
        }
        self.check_complete(&m, l);
        self.moved = self.merge(ways, l);
        for w in &kept_ways {
            self.kept_join(w);
        }
        self.kept = kept_before;
        for w in &kept_ways {
            self.kept_join(w);
        }
    }
    /// Does every value fit an arm before this one?
    fn nothing_left(&mut self, m: &Matched) -> bool {
        match m.union {
            Some(u) => self.c.cases(u).iter().all(|c| m.seen.contains(&c.0)),
            None => m.q == boolean() && m.texts.len() == 2,
        }
    }
    fn check_complete(&mut self, m: &Matched, l: usize) {
        if let Some(u) = m.union {
            let cases = self.c.cases(u);
            let missing: Vec<Name> = cases.iter().map(|c| c.0).filter(|n| !m.seen.contains(n)).collect();
            if !missing.is_empty() && !m.rest {
                self.err(l, "match-inexact", missing.join(", "));
            }
            if missing.is_empty() && m.rest {
                self.err(l, "match-inexact", "_ for which nothing is left");
            }
        } else if m.q == boolean() {
            match (m.texts.len(), m.rest) {
                (2, true) => self.err(l, "match-inexact", "_ for which nothing is left"),
                (0 | 1, false) => self.err(l, "match-inexact", "true or false"),
                _ => {}
            }
        } else if !m.rest && !m.t.is_any() {
            self.err(l, "match-inexact", "_ is missing");
        }
    }
    fn pattern(&mut self, m: &mut Matched, p: &Pat, first: bool, l: usize) {
        match p {
            Pat::Skip | Pat::Rest => m.rest = true,
            Pat::Unmet => {
                m.rest = true;
                self.err(l, "match-inexact", "an arm for which nothing is left");
            }
            Pat::Unfit => {
                m.rest = true;
                self.err(l, "syntax-error", "as many patterns as values");
            }
            Pat::Val(bounds) => self.value_pattern(m, bounds, l),
            Pat::Case(n, parts) => {
                if m.seen.contains(n) {
                    self.err(l, "match-inexact", format!(".{n}"));
                }
                m.seen.push(n);
                let parts: &[(Option<Name>, Bind)] = parts.as_ref().map_or(&[], |p| p);
                match m.union {
                    Some(u) => self.case_pattern(m, u, n, parts, first, l),
                    None => {
                        if !m.t.is_any() {
                            self.err(l, "type-mismatch", format!("case .{n} of {}", m.q));
                        }
                        parts.iter().filter(|_| first).for_each(|(_, b)| self.bind(b, &T::Any, l));
                    }
                }
            }
        }
    }
    fn value_pattern(&mut self, m: &mut Matched, bounds: &[Np], l: usize) {
        if m.union.is_some() {
            self.err(l, "type-mismatch", "value pattern on a union");
        }
        let texts: Vec<String> = bounds.iter().map(|z| z.text()).collect();
        let bytes = matches!(m.q, T::Slice(_));
        if bytes && m.q.to_string().contains("secret") {
            self.err(l, "secret-timing", "match of labelled bytes");
        }
        let has_text = texts.iter().any(|z| z.starts_with('"'));
        if has_text != bytes && !m.q.is_any() || bytes && texts.len() > 1 {
            self.err(l, "type-mismatch", "a text matches a slice of bytes, a number a number");
        }
        if bytes || m.q == boolean() && matches!(&texts[0][..], "true" | "false") {
            if m.texts.contains(&texts[0]) {
                self.err(l, "match-inexact", texts[0].clone());
            }
            m.texts.push(texts[0].clone());
            return;
        }
        let value = |z: &Np| match z.one("expr") {
            Some(e) => literal_value(&ast::expr(e)),
            None => number_literal(&z.text()),
        };
        let vs: Option<Vec<i128>> = bounds.iter().map(value).collect();
        if let Some(vs) = vs.filter(|v| matches!(v.len(), 1 | 2)) {
            let (lo, hi) = (vs[0], vs.get(1).copied().unwrap_or(vs[0] + 1));
            if m.ranges.iter().any(|(x, y)| lo < *y && *x < hi) {
                self.err(l, "match-inexact", format!("{lo} ..< {hi}"));
            }
            m.ranges.push((lo, hi));
        }
    }
    fn case_pattern(&mut self, m: &Matched, u: Di, n: Name, parts: &[(Option<Name>, Bind)], first: bool, l: usize) {
        let Some(fields) = self.c.case(u, n) else {
            let text = format!("case .{n} of {}", self.c.d(u).name);
            self.err(l, "name-unknown", text);
            return;
        };
        let b = self.c.bound_of(&m.q);
        let mut given: Vec<Name> = vec![];
        let single = (fields.len() == 1 && fields[0].0.is_empty()).then_some("");
        // `_` at the end stands for every field that is not named.
        let rest = single.is_none() && matches!(parts.last(), Some((None | Some("_"), Bind::Skip)));
        for (w, bind) in &parts[..parts.len() - usize::from(rest)] {
            let own = if let Bind::Name { n, .. } = bind { Some(*n) } else { None };
            let of = w.or(single).or(own);
            let Some((f, ft)) = fields.iter().find(|f| Some(f.0) == of) else {
                self.err(l, "name-unknown", format!(".{n} has no field {}", of.unwrap_or("_")));
                continue;
            };
            if given.contains(f) {
                self.err(l, "name-twice", format!(".{n} binds {f} twice"));
            }
            given.push(f);
            let mut ft = self.c.subst(ft, &b);
            if let (Some(mode), false) = (m.t.mode(), ft.is_ref()) {
                ft = borrow(mode, ft);
            }
            if first {
                self.bind(bind, &ft, l);
                let base: std::collections::BTreeSet<Name> = m.origins.iter()
                    .map(|o| if f.is_empty() { *o } else { name(&format!("{o}.{f}")) }).collect();
                self.record_origins_from(bind, base, &ft);
            }
        }
        let left = fields.iter().find(|f| !given.contains(&f.0));
        if let (Some(f), false) = (left, rest) {
            self.err(l, "match-inexact", format!(".{n} leaves out {}", if f.0.is_empty() { "its value" } else { f.0 }));
        } else if left.is_none() && matches!(parts.last(), Some((None, Bind::Skip))) && rest {
            self.err(l, "match-inexact", format!("no field of .{n} is left for _"));
        }
        if !m.t.is_ref() {
            for (f, ft) in fields.iter().filter(|f| !given.contains(&f.0)) {
                if self.c.linear(&self.c.subst(ft, &b)) {
                    self.err(l, "value-leaked", format!(".{n} leaves {f} unnamed"));
                }
            }
        }
    }
}

/// The uses that a second run would do again.
pub fn unrepeatable(uses: &super::Uses) -> Option<String> {
    let odd = uses.iter().filter(|u| !matches!(u.0, "read" | "label" | "touch")).copied();
    let text = shown(odd);
    (!text.is_empty()).then_some(text)
}

/// The state a loop body walk leaves and a further walk for the origins
/// at the loop head must not disturb: the places and fields of the
/// locals, and every other piece of `Fun` a body walk changes.
struct LoopSnap {
    places: HashMap<Name, std::collections::BTreeSet<Name>>,
    field_places: HashMap<Name, HashMap<Name, std::collections::BTreeSet<Name>>>,
    behind: HashMap<Name, std::collections::BTreeSet<Name>>,
    seen_by: BTreeMap<Name, Name>,
    moved: Option<Moved>,
    held: Vec<Name>,
    spinning: Vec<String>,
    no_wait: Vec<(Name, String)>,
    no_event: Vec<Name>,
    guards: HashMap<Name, Name>,
    taken: Vec<Name>,
    nesting: Vec<(Name, Name)>,
    deferred: Moved,
    deferred_error: Moved,
    error_groups: Vec<Moved>,
    waiting: Vec<(Option<Name>, T)>,
    called: BTreeSet<Name>,
    clause: bool,
    loops: Vec<(Vec<Moved>, Vec<Moved>, Vec<(Name, String)>, Vec<String>)>,
    scope_jobs: Vec<super::fun::ScopeJobs>,
    kept: HashMap<Name, BTreeSet<Name>>,
    ever: HashMap<Name, BTreeSet<Name>>,
}

impl<'a> Fun<'a> {
    fn loop_snap(&self) -> LoopSnap {
        LoopSnap {
            places: self.places.clone(),
            field_places: self.field_places.clone(),
            behind: self.behind.clone(),
            seen_by: self.seen_by.clone(),
            moved: self.moved.clone(),
            held: self.held.clone(),
            spinning: self.spinning.clone(),
            no_wait: self.no_wait.clone(),
            no_event: self.no_event.clone(),
            guards: self.guards.clone(),
            taken: self.taken.clone(),
            nesting: self.nesting.clone(),
            deferred: self.deferred.clone(),
            deferred_error: self.deferred_error.clone(),
            error_groups: self.error_groups.clone(),
            waiting: self.waiting.clone(),
            called: self.called.clone(),
            clause: self.clause,
            loops: self.loops.iter().map(|s| (s.breaks.clone(), s.passes.clone(), s.no_wait.clone(), s.spinning.clone())).collect(),
            scope_jobs: self
                .scope_jobs
                .iter()
                .map(|s| super::fun::ScopeJobs {
                    name: s.name,
                    jobs: s.jobs.clone(),
                    held: s.held.clone(),
                    no_wait: s.no_wait.clone(),
                    spinning: s.spinning.clone(),
                    reported: s.reported.clone(),
                    said: s.said.clone(),
                })
                .collect(),
            kept: self.kept.clone(),
            ever: self.ever.clone(),
        }
    }
    fn loop_restore(&mut self, s: &LoopSnap) {
        self.places = s.places.clone();
        self.field_places = s.field_places.clone();
        self.behind = s.behind.clone();
        self.seen_by = s.seen_by.clone();
        self.moved = s.moved.clone();
        self.held = s.held.clone();
        self.spinning = s.spinning.clone();
        self.no_wait = s.no_wait.clone();
        self.no_event = s.no_event.clone();
        self.guards = s.guards.clone();
        self.taken = s.taken.clone();
        self.nesting = s.nesting.clone();
        self.deferred = s.deferred.clone();
        self.deferred_error = s.deferred_error.clone();
        self.error_groups = s.error_groups.clone();
        self.waiting = s.waiting.clone();
        self.called = s.called.clone();
        self.clause = s.clause;
        self.kept = s.kept.clone();
        self.ever = s.ever.clone();
        self.loops.truncate(s.loops.len());
        for (st, (b, p, nw, sp)) in self.loops.iter_mut().zip(&s.loops) {
            st.breaks = b.clone();
            st.passes = p.clone();
            st.no_wait = nw.clone();
            st.spinning = sp.clone();
        }
        self.scope_jobs = s
            .scope_jobs
            .iter()
            .map(|s| super::fun::ScopeJobs {
                name: s.name,
                jobs: s.jobs.clone(),
                held: s.held.clone(),
                no_wait: s.no_wait.clone(),
                spinning: s.spinning.clone(),
                reported: s.reported.clone(),
                said: s.said.clone(),
            })
            .collect();
    }
}

fn join_places(
    a: &HashMap<Name, std::collections::BTreeSet<Name>>,
    b: &HashMap<Name, std::collections::BTreeSet<Name>>,
) -> HashMap<Name, std::collections::BTreeSet<Name>> {
    let mut out = a.clone();
    for (k, v) in b {
        out.entry(*k).or_default().extend(v.iter().copied());
    }
    out
}
fn join_field_places(
    a: &HashMap<Name, HashMap<Name, std::collections::BTreeSet<Name>>>,
    b: &HashMap<Name, HashMap<Name, std::collections::BTreeSet<Name>>>,
) -> HashMap<Name, HashMap<Name, std::collections::BTreeSet<Name>>> {
    let mut out = a.clone();
    for (k, v) in b {
        let e = out.entry(*k).or_default();
        for (f, s) in v {
            e.entry(*f).or_default().extend(s.iter().copied());
        }
    }
    out
}

/// A match while its arms are read.
struct Matched {
    origins: Vec<Name>,
    t: T,
    q: T,
    union: Option<Di>,
    seen: Vec<Name>,
    ranges: Vec<(i128, i128)>,
    texts: Vec<String>,
    rest: bool,
    /// Made of nested patterns: the last arm may have nothing left.
    made: bool,
}

pub fn shown(u: impl IntoIterator<Item = super::Use>) -> String {
    u.into_iter().map(show_use).collect::<Vec<_>>().join(", ")
}
