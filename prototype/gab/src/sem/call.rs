//! Calls: which function, its arguments, its type parameters, its effects and its result.
use super::fun::{Fail, Fun, Place};
use super::ty::*;
use super::{Decl, Named, Use, Uses};
use crate::base::ast::{Args, Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use std::collections::BTreeSet;
use std::sync::Arc;

/// Words of clauses that look like calls.
const CLAUSE_WORDS: [&str; 13] = [
    "old", "written", "given", "given_empty", "ring", "distinct", "elements", "reads", "together", "uniform",
    "objects_of", "depth_of", "",
];
/// Operations of shared memory that only give another view of it.
const VIEWS: [&str; 10] = [
    "bytes_mut", "as_layout", "as_slice", "bytes", "array", "part", "len", "first_part", "split_at", "split",
];

/// A call while it is checked.
pub struct Call<'c> {
    pub e: &'c Ep,
    pub f: Di,
    pub d: Arc<Decl>,
    pub receiver: Option<&'c Ep>,
    pub own: T,
    pub b: Bound,
    pub named: Bound,
    /// Arguments with the label `secret` stand for ones without.
    pub label: bool,
    /// Whether those arguments may stand for unlabelled ones of a generic parameter.
    /// Behind `&mut` or `&out` they may not: the level there is exact.
    pub strip: bool,
    /// The join of the levels of receiver and arguments, where one stands above them all.
    pub joined: Option<Name>,
    /// Those levels have no join, or one of them is a parameter: the result cannot stand
    /// below them, and keeps both only where its own level is that parameter.
    pub join_bad: bool,
}

/// What the arguments are given to.
pub struct Given<'g> {
    pub what: String,
    pub params: &'g [(Name, T)],
    /// Fields of a record are always named.
    pub ctor: bool,
    /// The level a channel or question may learn, where the call goes to one (§22.6 rule 6).
    pub to_level: Option<Name>,
    /// Labelled arguments stand for unlabelled ones, where the call is a labelled one.
    pub strip: bool,
}

impl Fun<'_> {
    pub fn call(&mut self, e: &Ep, f: &Ep, ar: &Args, want: &T, fail: Fail) -> T {
        if let Some(t) = self.scoped_start(e, f, ar, fail) {
            return t;
        }
        let l = e.l;
        self.c.count.calls += 1;
        let outer = self.hole;
        if let K::Fld(_, n) = f.k {
            self.called.insert(n);
            self.hole |= n == "printed" && !self.c.m(self.m).is_std();
        }
        let t = self.call_of(e, f, ar, want, fail);
        self.hole = outer;
        // `cpu.preemption_off` and `cpu.interrupts_off` act on the processor device of a kernel;
        // a hosted program (its entry is `on start`) has no such device, so the checker refuses
        // the call there [`capability-missing`] instead of the emitter's `not translated`.
        let guard_cpu = self.c.i(e).func.and_then(|f| {
            let d = self.c.d(f);
            matches!(d.name, "preemption_off" | "interrupts_off")
                .then(|| (d.name.clone(), super::last_part(&self.c.m(d.m).name).to_string()))
        });
        if let Some((name, owner)) = guard_cpu {
            if owner == "cpu" && self.c.hosted_below(self.m) {
                self.err(l, "capability-missing", format!(
                    "cpu.{name} needs a kernel entry (on arrival(.kernel)); a hosted program (on start) has no processor device"));
            }
        }
        t
    }
    fn call_of(&mut self, e: &Ep, f: &Ep, ar: &Args, want: &T, fail: Fail) -> T {
        let l = e.l;
        if let Some(w) = f.id().filter(|w| self.clause && CLAUSE_WORDS.contains(w) && self.get(w).is_none()) {
            return self.clause_word(w, ar, l);
        }
        let is_case = matches!(f.k, K::Dot(_));
        let mut t = self.ex_as(f, if is_case { want } else { &T::Nil }, Place::Called, Fail::Nobody);
        if let T::Gen(g) = t {
            if self.c.takes_function(&self.d.clone(), &t) {
                // A value of the type of a function: the parameter `f: F`, a field of this type.
                self.c.i_mut(f).ty = t.clone();
                t = self.parameter(g);
            }
        }
        let (t, given) = match t {
            T::With(t, given) => ((*t).clone(), Some(given)),
            t => (t, None),
        };
        if t.is_any() {
            self.all_any(ar);
            self.c.i_mut(e).error = T::Any;
            return T::Any;
        }
        if let K::Dot(n) = f.k {
            return self.make_case(&t, n, ar, l);
        }
        match &t {
            T::Case(i, n) => {
                let d = self.c.d(*i);
                let params = self.c.case(*i, n).unwrap_or_default();
                let mut b = Bound::new();
                let given = Given { what: n.to_string(), params: &params, ctor: false, to_level: None, strip: false };
                self.arguments(&given, ar, l, &mut b);
                n_of(d.name, filled(&d, &b), Some(*i))
            }
            T::Param(g) => {
                self.all_any(ar);
                if !self.clause {
                    self.err(l, "type-mismatch", format!("{g} is called outside a clause"));
                }
                boolean()
            }
            T::Word(_) => {
                self.all_any(ar);
                T::Any
            }
            T::Ctor(i) => self.make(e, *i, ar, want),
            T::Fn(i) => {
                let i = self.lock_kind(*i, want);
                self.apply(e, i, None, ar, given.as_deref(), want, fail)
            }
            T::Method(i, recv, st) => {
                let d = self.c.d(*i);
                if matches!(d.owner, Some("link" | "session")) {
                    return self.session_step(e, &d, recv, ar, fail);
                }
                self.apply(e, *i, Some((recv, (**st).clone())), ar, given.as_deref(), want, fail)
            }
            T::Entry(i, n) => {
                if given.is_some() {
                    self.err(e.l, "argument-mismatch", format!("the arguments of {} stand behind its own name", self.c.d(*i).name));
                }
                self.derived(e, *i, n, ar, fail)
            }
            T::Session(n, recv, q) => {
                if q.n() == "pipeline" {
                    return self.draw_call(e, &n.to_string(), recv, ar, fail);
                }
                if q.n() == "link" {
                    let what = n.to_string();
                    if let Some(t) = self.session_link(e, &what, recv, ar, fail) {
                        return t;
                    }
                }
                if q.n() == "pending" {
                    let t = self.c.i(recv).ty.clone();
                    self.take(recv, &t);
                } else if *n == "receive" {
                    self.uses.insert(("wait", ""));
                }
                T::Any
            }
            T::N("outside_call", a, ..) => match a[0].decl() {
                Some(ft) => self.outside_call(e, f, ft, ar, want, fail),
                None => T::Any,
            },
            t => {
                if let Some(ft) = self.c.function_type(t) {
                    let g = self.c.function_of(ft);
                    return self.apply(e, g, None, ar, given.as_deref(), want, fail);
                }
                self.err(l, "type-mismatch", format!("{} is a value of type {t}, no function: it is read without ( )", Self::txt(f)));
                T::Any
            }
        }
    }
    fn all_any(&mut self, ar: &Args) {
        for (_, x) in ar {
            self.ex(x, &T::Any);
        }
    }
    fn clause_word(&mut self, w: Name, ar: &Args, l: usize) -> T {
        if matches!(w, "together" | "uniform") {
            if ar.len() != 1 + usize::from(w == "uniform") {
                self.err(l, "argument-count", w);
            }
            let (last, first) = ar.split_last().unwrap();
            let scope = Self::txt(&last.1);
            if !matches!(scope.trim_start_matches('.'), "quad" | "subgroup" | "group" | "cluster" | "grid") {
                self.err(l, "declaration-argument", format!("{w} {scope}"));
            }
            first.iter().for_each(|x| {
                self.ex_place(&x.1);
            });
            return boolean();
        }
        let ts: Vec<T> = ar.iter().map(|x| self.ex_place(&x.1)).collect();
        match w {
            "old" => ts[0].clone(),
            "ring" => slice(ts[1].clone()),
            "written" | "objects_of" | "depth_of" => usize_(),
            "given" | "given_empty" | "elements" => T::Any,
            _ => boolean(),
        }
    }
    fn make_case(&mut self, t: &T, n: Name, ar: &Args, l: usize) -> T {
        let Some(i) = t.decl().filter(|i| self.c.d(*i).kind == "union") else {
            self.all_any(ar);
            return t.clone();
        };
        let b = self.c.bound_of(t);
        let params: Fields = self.c.case(i, n).unwrap_or_default();
        let params: Fields = params.iter().map(|(n, x)| (*n, self.c.subst(x, &b))).collect();
        let named = params.iter().all(|p| !p.0.is_empty());
        let given = Given { what: format!(".{n}"), params: &params, ctor: named, to_level: None, strip: false };
        self.arguments(&given, ar, l, &mut Bound::new());
        t.clone()
    }
    /// `Record(field: value)`
    /// `locked.new` makes the kind of lock that its place has.
    fn lock_kind(&mut self, i: Di, want: &T) -> Di {
        let d = self.c.d(i);
        if d.owner != Some("locked") || d.name != "new" || !matches!(want.n(), "spin_locked" | "rw_locked") {
            return i;
        }
        self.method(want, "new").map_or(i, |m| m.0)
    }
    fn make(&mut self, e: &Ep, i: Di, ar: &Args, want: &T) -> T {
        let (mut i, l) = (i, e.l);
        let mut d = self.c.d(i);
        if d.kind == "type" {
            let t = self.c.typ(d.node.the("type"), d.m, &[], None);
            let Some(j) = t.decl() else { return T::Any };
            (i, d) = (j, self.c.d(j));
        }
        if d.kind == "union" {
            self.err(l, "type-mismatch", format!("{} is a union", d.name));
            return T::Any;
        }
        let private = |x: &crate::base::tree::Np| x.one("type").is_some() && !self.c.member_visible(x, d.m, self.m);
        if d.m != self.m && d.has("sealed") {
            self.err(l, "access-private", format!("{} is made in its module", d.name));
        } else if d.m != self.m && d.kind == "record" && d.node.all(&["member"]).any(private) {
            self.err(l, "access-private", format!("{} has private fields", d.name));
        }
        let mut b = if want.n() == d.name { self.c.bound_of(want) } else { Bound::new() };
        b.retain(|_, v| !v.is_any());
        let params = self.c.fields(i);
        self.c.i_mut(e).ctor = Some(i);
        // A name alone given to this record stands for the field of that name, and a field
        // with a constant of this record takes it where the call leaves it out. Both are
        // of this declaration, in its module, never of a record of the same name elsewhere.
        let mut ar = ar.clone();
        if let Some((Some(n), _)) = ar.iter().find(|a| a.0.is_some()).filter(|a| a.0 == a.1.id()) {
            self.err(l, "argument-mismatch", format!("{}: {n} alone says {n}: {n}", d.name));
        }
        for (n, x) in &mut ar {
            if n.is_none() {
                if let Some(f) = x.id().filter(|f| params.iter().any(|p| p.0 == *f)) {
                    *n = Some(f);
                }
            }
        }
        if d.kind == "record" {
            let mut given = BTreeSet::new();
            let mut at = 0;
            for (n, _) in &ar {
                match n {
                    Some(n) => {
                        given.insert(*n);
                    }
                    None => {
                        if let Some(p) = params.get(at) {
                            given.insert(p.0);
                        }
                        at += 1;
                    }
                }
            }
            for m in d.node.all(&["member"]).filter(|m| !m.has("invariant")) {
                let f = m.names()[0];
                if !given.contains(&f) {
                    if let Some(v) = m.one("expr") {
                        ar.push((Some(f), crate::base::ast::expr(v)));
                    }
                }
            }
        }
        let named = self.arguments(&Given { what: d.name.into(), params: &params, ctor: true, to_level: None, strip: false }, &ar, l, &mut b);
        let t = n_of(d.name, filled(&d, &b), Some(i));
        let info = self.c.i_mut(e);
        (info.bound, info.named) = (Some(Arc::new(b)), Some(Arc::new(named)));
        info.filled = Some(ar.clone());
        t
    }
    /// The moves of a protocol, from its text: state, then (sends, message, next state) seen from `.first`.
    fn protocol_moves(&self, proto: Di) -> Vec<(String, Vec<(bool, String, String)>)> {
        let text = self.c.d(proto).node.text();
        let Some((_, rest)) = text.split_once('{') else { return vec![] };
        let inner = rest.rsplit_once('}').map_or(rest, |(a, _)| a);
        let mut out: Vec<(String, Vec<(bool, String, String)>)> = vec![];
        for stmt in inner.split(';') {
            let Some((state, moves)) = stmt.split_once(':') else { continue };
            let state = state.trim().trim_start_matches('.').to_string();
            if state.is_empty() {
                continue;
            }
            let mut ms = vec![];
            for m in moves.split('|') {
                let m = m.trim();
                if m.is_empty() {
                    continue;
                }
                let send = m.starts_with("send");
                if !send && !m.starts_with("receive") {
                    continue;
                }
                let Some((dir, to)) = m.split_once("->") else { continue };
                let msg = dir.trim_start_matches("send").trim_start_matches("receive").trim().to_string();
                ms.push((send, msg, to.trim().trim_start_matches('.').to_string()));
            }
            out.push((state, ms));
        }
        out
    }
    /// The type a protocol move names, in the module of the protocol.
    fn move_type(&mut self, proto: Di, text: &str) -> T {
        let text = text.trim();
        let (head, args) = match text.split_once('[') {
            Some((h, a)) => (h.trim(), a.trim_end_matches(']').split(',').map(str::trim).collect::<Vec<_>>()),
            None => (text, vec![]),
        };
        let m = self.c.d(proto).m;
        let Some(d) = self.c.find_d(m, head) else { return T::Any };
        let dcl = self.c.d(d);
        let args: Vec<T> = args
            .iter()
            .filter(|a| !a.is_empty())
            .map(|a| {
                if a.starts_with('.') || a.chars().all(|c| c.is_ascii_digit()) {
                    constant(a)
                } else {
                    self.move_type(proto, a)
                }
            })
            .collect();
        if dcl.kind == "type" {
            match dcl.node.one("type") {
                Some(t) => {
                    let t = self.c.typ(t, dcl.m, &dcl.gen_names(), None);
                    let b = dcl.gen_names().into_iter().zip(args).collect();
                    self.c.subst(&t, &b)
                }
                None => n_of(name(head), args, Some(d)),
            }
        } else {
            n_of(name(head), args, Some(d))
        }
    }
    /// The union `receive` stands for at a state of a side: one case per message that
    /// can arrive there, with its value and the next state of the link.
    fn received_union(&mut self, proto: Di, proto_ty: &T, state: &str, side: &str, recvs: &[(String, String)]) -> Di {
        let key = (proto, state.to_string(), side.to_string());
        if let Some(d) = self.c.received_cache.get(&key) {
            return *d;
        }
        let mut cases: Vec<(Name, Vec<(Name, T)>)> = vec![];
        for (msg, next) in recvs {
            let head = msg.split('[').next().unwrap().trim();
            let mut case = head.to_string();
            case.replace_range(..1, &head[..1].to_lowercase());
            let case = name(&case);
            if cases.iter().any(|(n, _)| *n == case) {
                continue;
            }
            let value = self.move_type(proto, msg);
            let next_ty = n_of(
                name("link"),
                vec![proto_ty.clone(), constant(&format!(".{next}")), constant(&format!(".{side}"))],
                None,
            );
            cases.push((case, vec![(name("value"), value), (name("next"), next_ty)]));
        }
        let node = self.c.d(proto).node.clone();
        let at = self.c.d(proto).at;
        let mut d = self.c.blank_decl("union", self.c.d(proto).m, name("received"), &node);
        d.at = at;
        let di = self.c.add_decl(d);
        self.c.synth_cases.insert(di, cases);
        self.c.received_cache.insert(key, di);
        di
    }
    /// A draw of a pipeline: it stands in a batch and takes the parameters of both
    /// stages, an image for the result and one for depth where the pipeline tests it.
    fn draw_call(&mut self, e: &Ep, what: &str, recv: &Ep, ar: &Args, _fail: Fail) -> T {
        let l = e.l;
        if !matches!(what, "draw" | "draw_indexed" | "indirect") {
            self.err(l, "name-unknown", format!("{what} of a pipeline"));
            self.all_any(ar);
            return T::Any;
        }
        let on = self
            .d
            .on
            .as_ref()
            .and_then(|o| o.id().or_else(|| o.call().and_then(|c| c.0.id())))
            .unwrap_or("");
        if on != "batch" {
            self.err(l, "kernel-form", format!("{} stands in a batch", what));
        }
        let Some(ent) = recv.id().and_then(|n| self.c.find_d(self.m, n)) else {
            self.all_any(ar);
            return T::Any;
        };
        let text = self.c.d(ent).node.text();
        let mut stage = |kind: &str| -> Option<Di> {
            let at = text.find(&format!("{kind}:"))?;
            let name: String = text[at + kind.len() + 1..].chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect();
            self.c.find_d(self.c.d(ent).m, &name).filter(|d| self.c.d(*d).kind == "fn")
        };
        let (Some(vertex), Some(fragment)) = (stage("vertex"), stage("fragment")) else {
            self.all_any(ar);
            return T::Any;
        };
        let (vs, fs) = (self.c.signature(vertex), self.c.signature(fragment));
        let image = |t: &T| borrow("mut", t.deref().clone());
        let any_image = || borrow("mut", self.c.core_t("image", vec![T::Any, T::Any]));
        let mut params: Vec<(Name, T)> = vec![];
        match what {
            "draw" => params.push(("count", usize_())),
            "draw_indexed" => {
                params.push(("indices", slice(array("3", u("u32")))));
                params.push(("instances", usize_()));
            }
            _ => params.push(("counts", borrow("", self.c.core_t("atomic", vec![array("2", u("u32"))])))),
        }
        if what == "draw" {
            params.push(("instances", usize_()));
        }
        params.extend(vs.params.iter().cloned());
        params.extend(fs.params.iter().skip(1).cloned());
        if !fs.result.is_unit() {
            params.push(("color", fs.params.get(1).map_or_else(any_image, |p| image(&p.1))));
        }
        if text.contains("depth:") && !text.contains("depth:.none") {
            params.push(("depth", any_image()));
        }
        if text.contains("stencil:") {
            params.push(("stencil", any_image()));
            params.push(("reference", u("u8")));
        }
        let mut b = Bound::new();
        let given = Given { what: format!("{what} of a pipeline"), params: &params, ctor: false, to_level: None, strip: false };
        self.arguments(&given, ar, l, &mut b);
        let info = self.c.i_mut(e);
        (info.func, info.derived) = (Some(vertex), Some(name(what)));
        info.bound = Some(Arc::new(b));
        unit()
    }
    /// A step of a link whose protocol and state are known: the state must have the move, a
    /// message must be of the type the move names, and `close` stands only at the first state
    /// or where no move stands. The side a link stands for is kept in its type.
    fn session_link(&mut self, e: &Ep, what: &str, recv: &Ep, ar: &Args, fail: Fail) -> Option<T> {
        let rt = self.c.i(recv).ty.clone();
        let (proto_ty, side, state) = if what == "open" {
            if rt.n() != "session" {
                return None;
            }
            let side = recv
                .id()
                .and_then(|n| self.c.find_d(self.m, n))
                .is_some_and(|d| self.c.d(d).node.text().contains(".second"));
            (rt.arg(0).clone(), if side { "second" } else { "first" }.to_string(), String::new())
        } else {
            if rt.n() != "link" {
                return None;
            }
            let side = if rt.args().len() > 2 { rt.arg(2).to_string() } else { "first".to_string() };
            (rt.arg(0).clone(), side.trim_start_matches('.').to_string(), rt.arg(1).to_string().trim_start_matches('.').to_string())
        };
        let proto = proto_ty.decl()?;
        let states = self.protocol_moves(proto);
        if states.is_empty() {
            return None;
        }
        if what != "open" && recv.id().is_some() {
            self.take(recv, &rt);
        }
        let first = states[0].0.clone();
        let link_ty = |st: &str| n_of(name("link"), vec![proto_ty.clone(), constant(&format!(".{st}")), constant(&format!(".{side}"))], None);
        // The moves of a state from this side: `send` and `receive` trade places on the other side.
        let moves = |send: bool| -> Vec<(String, String)> {
            let mine = send == (side == "first");
            states
                .iter()
                .find(|(s, _)| *s == state)
                .map(|(_, ms)| ms.iter().filter(|(sd, _, _)| *sd == mine).map(|(_, m, n)| (m.clone(), n.clone())).collect())
                .unwrap_or_default()
        };
        let waiting = |this: &mut Self, e: &Ep, what: &str, fail: Fail| {
            this.c.i_mut(e).error = u("Timeout");
            this.uses.insert(("wait", "event"));
            let held = this.no_event.last().map(|h| h.to_string());
            if let Some(h) = held.or_else(|| this.no_wait.last().map(|w| w.1.clone())) {
                let text = format!("{} waits for the outside while {h} is held", what);
                this.err(e.l, "wait-misplaced", text);
            }
            if fail == Fail::Nobody {
                this.err(e.l, "failure-unhandled", what.to_string());
            }
        };
        match what {
            "open" => {
                self.all_any(ar);
                waiting(self, e, what, fail);
                Some(link_ty(&first))
            }
            "send" => {
                let ty = ar.first().map(|(_, x)| self.ex(x, &T::Any)).unwrap_or(T::Any);
                for (_, x) in ar.iter().skip(1) {
                    self.ex(x, &T::Any);
                }
                let cand = moves(true);
                let head = |m: &str| m.split('[').next().unwrap().trim().to_string();
                let chosen =
                    cand.iter().find(|(m, _)| head(m) == ty.n()).or_else(|| cand.first().filter(|_| cand.len() == 1));
                match chosen {
                    Some((m, next)) if head(m) == ty.n() => Some(link_ty(next)),
                    Some((m, _)) => {
                        self.err(e.l, "type-mismatch", format!("{state} sends {m}, not {}", ty.n()));
                        Some(link_ty(&state))
                    }
                    None => {
                        self.err(e.l, "type-mismatch", format!("{state} has no send"));
                        Some(link_ty(&state))
                    }
                }
            }
            "receive" => {
                self.all_any(ar);
                let recvs = moves(false);
                waiting(self, e, what, fail);
                if recvs.is_empty() {
                    self.err(e.l, "type-mismatch", format!("{state} has no receive"));
                    Some(T::Any)
                } else {
                    let di = self.received_union(proto, &proto_ty, &state, &side, &recvs);
                    Some(n_of(name("received"), vec![proto_ty.clone(), constant(&format!(".{state}"))], Some(di)))
                }
            }
            "close" => {
                self.all_any(ar);
                let any = states.iter().find(|(s, _)| *s == state).map_or(false, |(_, ms)| !ms.is_empty());
                if state != first && any {
                    self.err(e.l, "type-mismatch", format!("{state} cannot close in the middle"));
                }
                Some(unit())
            }
            _ => None,
        }
    }
    /// The steps of a session and of a link, where the protocol and state are not known.
    fn session_step(&mut self, e: &Ep, f: &Decl, recv: &Ep, ar: &Args, fail: Fail) -> T {
        if let Some(t) = self.session_link(e, f.name, recv, ar, fail) {
            return t;
        }
        self.all_any(ar);
        if recv.id().is_some_and(|n| self.get(n).is_some()) {
            let t = self.c.i(recv).ty.clone();
            self.take(recv, &t);
        }
        if matches!(f.name, "open" | "receive") {
            self.c.i_mut(e).error = u("Timeout");
            self.uses.insert(("wait", "event"));
            let held = self.no_event.last().map(|h| h.to_string());
            if let Some(h) = held.or_else(|| self.no_wait.last().map(|w| w.1.clone())) {
                let text = format!("{} waits for the outside while {h} is held", f.name);
                self.err(e.l, "wait-misplaced", text);
            }
            if fail == Fail::Nobody {
                self.err(e.l, "failure-unhandled", f.name);
            }
        }
        if f.name == "close" { unit() } else { T::Any }
    }
    /// A call of the system: its declaration says what it is, the platform what it does with the arguments.
    fn outside_call(&mut self, e: &Ep, f: &Ep, ft: Di, ar: &Args, want: &T, fail: Fail) -> T {
        let g = self.c.function_of(ft);
        let entity = Self::txt(f);
        self.uses.insert(self.c.canonical_use(self.m, ("ask", entity)));
        let i = match self.c.find(self.m, super::first_part(entity)) {
            Some(Named::M(m)) => entity.split('.').nth(1).and_then(|n| self.c.m(m).d.get(n).copied()),
            Some(Named::D(d)) => Some(d),
            None => None,
        };
        let call = i.and_then(|i| called_name(&self.c.d(i)));
        let mut clauses = vec![];
        if let Some(call) = &call {
            let params = self.c.signature(g).params.clone();
            let system = self.c.system.clone();
            clauses.extend(system.arguments(call, &params).1.iter().map(|c| ("requires", self.c.reader.clause(c))));
        }
        let at_once = call.is_some_and(|c| self.c.system.at_once.contains(name(&c)));
        self.c.change(g, |d| {
            d.name = entity;
            d.clauses.extend(clauses);
            if !at_once {
                d.uses.push(("wait", "event"));
            }
        });
        self.apply(e, g, None, ar, None, want, fail)
    }
    /// Checks the arguments against the parameters; returns the names that arguments stand under.
    pub fn arguments(&mut self, g: &Given, ar: &Args, l: usize, b: &mut Bound) -> Bound {
        let what = &g.what;
        let (mut got, mut i) = (BTreeSet::new(), 0);
        let mut texts = BTreeSet::new();
        let mut was_named = std::mem::take(&mut self.named_before);
        let begun = self.waiting.len();
        for (n, x) in ar {
            let n = match n {
                Some(n) => {
                    let here = !was_named && g.params.get(i).is_some_and(|p| p.0 == *n);
                    if here && x.id() == Some(*n) && (!g.ctor || what.starts_with('.')) {
                        self.err(l, "argument-mismatch", format!("{what}: {n} alone says {n}: {n}"));
                    }
                    was_named = true;
                    *n
                }
                None => {
                    if was_named {
                        self.err(l, "argument-mismatch", format!("{what}: unnamed after named"));
                    }
                    let Some(p) = g.params.get(i) else {
                        self.err(l, "argument-mismatch", format!("{what}: surplus argument"));
                        self.ex(x, &T::Any);
                        continue;
                    };
                    i += 1;
                    if g.ctor && x.id() != Some(p.0) {
                        self.err(l, "argument-mismatch", format!("{what}: fields are named"));
                    }
                    // `true` alone does not say what it decides.
                    let says = matches!(x.k, K::Lit(_, "true" | "false")) && !g.ctor && !g.what.starts_with('.');
                    if says && !self.clause && p.1 == boolean() {
                        self.err(l, "argument-mismatch", format!("{what}: {} is written with its name", p.0));
                    }
                    let bare = if let K::Un(_, y) = &x.k { y.id() } else { x.id() };
                    // The name may stand for its own parameter as well: `multiply(&mut c, &a, &a)`.
                    let own = |b: Name| {
                        let at = g.params.iter().position(|q| q.0 == b);
                        at.and_then(|at| ar.get(at)).is_some_and(|y| {
                            let y = if let K::Un(_, z) = &y.1.k { z.id() } else { y.1.id() };
                            y == Some(b)
                        })
                    };
                    let swapped = |b: &Name| *b != p.0 && !self.clause && g.params.iter().any(|q| q.0 == *b) && !own(b);
                    if let Some(other) = bare.filter(swapped) {
                        self.err(l, "argument-mismatch", format!("{what}: {other} stands for {}", p.0));
                    }
                    p.0
                }
            };
            let Some((_, p)) = g.params.iter().find(|p| p.0 == n) else {
                self.err(l, "argument-mismatch", format!("{what}: no parameter {n}"));
                self.ex(x, &T::Any);
                continue;
            };
            if !got.insert(n) {
                self.err(l, "argument-mismatch", format!("{what}: {n} twice"));
            }
            // A type of the header that names the parameter names the place behind its borrow.
            let place = if let K::Un("&" | "&mut", a) = &x.k { a } else { x };
            if matches!(place.k, K::Id(_) | K::Fld(..)) {
                b.entry(n).or_insert(T::Const(Self::txt(place)));
                texts.insert(n);
            }
            self.argument(what, n, p, x, l, b, g.to_level, g.strip);
            self.waits_for_call(x);
        }
        self.waiting.truncate(begun);
        for (n, p) in g.params {
            let empty = p.is_unit() || matches!(p, T::Gen(q) if b.get(q).is_some_and(T::is_unit));
            if !got.contains(n) && !empty {
                let kind = if *n == "until" { "deadline-missing" } else { "argument-mismatch" };
                self.err(l, kind, format!("{what}: {n} is missing"));
            }
        }
        texts.into_iter().map(|n| (n, b[n].clone())).collect()
    }
    fn argument(&mut self, what: &str, n: Name, p: &T, x: &Ep, l: usize, b: &mut Bound, to_level: Option<Name>, strip: bool) {
        let w = self.c.subst(p, b);
        let open = matches!(p, T::Gen(g) if !b.contains_key(g));
        let hint = if open { T::Nil } else { self.c.subst(&p.open_but(&|g| b.contains_key(g)), b) };
        let mut t = self.ex(x, &hint);
        if self.c.dispatching && w.is_ref() {
            t = match t.n() {
                "moving" => borrow("mut", t.arg(0).clone()),
                "lent" if matches!(p.deref(), T::Gen(_)) && !(w.is_mut() && t.lent_for() == ".read") => {
                    borrow("mut", t.arg(0).clone())
                }
                "lent" => borrow("mut", t),
                "own" if self.c.running && t.arg(1).n() == "pages" => borrow("mut", t.arg(0).clone()),
                _ if t.is_any() || t.is_nil() || matches!(t.deref().n(), "lent" | "resources") => t,
                _ => return self.err(l, "type-mismatch", format!("{what} {n}: {t} is not lent to the device")),
            };
        }
        // Behind a writing borrow a generic parameter is bound with the level of
        // the place: what stands there keeps its label. A concrete parameter of a
        // labelled operation stands for labelled memory there (§13.1).
        let strip = strip && !(matches!(p.mode(), Some("mut" | "out")) && p.has_gen());
        if strip && w.unlabelled() == w {
            t = t.unlabelled();
        }
        let is_function = matches!(t, T::Fn(_));
        if is_function {
            if self.c.function_type(&w).is_some() {
                self.expect(&w, &t, l, "");
            }
            t = T::Any;
        }
        let wanted = |f: &mut Self, kind: Name, b: &Bound| {
            let p = f.c.subst(p, b);
            f.err(l, kind, format!("{what} {n}: expected {p} got {t}"));
        };
        if t.is_ref() && !p.is_ref() && !matches!(p, T::Gen(_) | T::Any) {
            return wanted(self, "type-mismatch", b);
        }
        if x.id().is_some() && t.mode() == Some("") && w.is_mut() {
            return self.err(l, "assign-immutable", format!("{what} {n}"));
        }
        self.check_dyn(&w, &t, l);
        if w.is_mut() && t.is_mut() && !w.has_gen() && super::expr::inner_range(w.deref()) != super::expr::inner_range(t.deref()) {
            return self.err(l, "type-mismatch", format!("{what} {n}: the elements have another range"));
        }
        let q = if p.has_gen() { p } else { &w };
        // To a channel or question of its level, a labelled value is the plain one (§22.6 rule 6).
        let to_its_party = to_level.is_some_and(|lv| {
            t.n() == "secret"
                && w.n() != "secret"
                && self.c.fits(&w, t.arg(0))
                && crate::sem::Sem::level_const(&t).is_some_and(|have| self.c.level_le(have, lv))
        });
        if !to_its_party && !self.c.unify(q, &t, b) && !(what.ends_with("has") && matches!(t, T::With(..))) {
            let kind = mismatch(&self.c.subst(p, b), &t);
            wanted(self, kind, b);
        }
    }
    /// Every processor, or the unit before a device, has to confirm.
    pub fn confirm(&mut self, l: usize, n: &str) {
        self.uses.insert(("wait", "confirmation"));
        if let Some(h) = self.spinning.last() {
            let text = format!("{n} waits until the holder is stopped while {h} is held");
            self.err(l, "wait-misplaced", text);
        }
        if let Some((kind, h)) = self.no_wait.last().cloned() {
            self.err(l, kind, format!("{n} waits while {h} is held"));
        }
    }
    #[allow(clippy::too_many_arguments)]
    /// A by-value argument a call without `@ends` takes where the caller
    /// still reaches — behind its receiver or a `&mut`/`&out` argument —
    /// stands there for the `@ends` account of this function.
    fn store_kept(&mut self, c: &Call, ar: &Args, receiver: Option<&Ep>) {
        if self.clause || c.d.has("ends") || c.d.interface.is_some_and(|i| self.c.d(i).has("ends")) {
            return;
        }
        fn root_of(mut e: &Ep) -> Option<Name> {
            loop {
                match &e.k {
                    K::Fld(a, _) | K::Idx(a, _) | K::Idxn(a, _) | K::Un(_, a) => e = a,
                    K::Id(n) => return Some(*n),
                    _ => return None,
                }
            }
        }
        let sig = self.c.signature(c.f);
        let skip = usize::from(receiver.is_some() && sig.params.first().is_some_and(|p| p.0 == "self"));
        let mut dests: Vec<Name> = vec![];
        if let Some(recv) = receiver {
            if let Some(r) = root_of(recv) {
                if c.own.is_ref() || self.caller_roots.contains(&r) || self.guards.contains_key(&r) {
                    dests.push(r);
                }
            }
        }
        let param_of = |i: usize, an: &Option<Name>| -> Option<T> {
            if let Some(n) = an {
                return sig.params.iter().find(|p| p.0 == *n).map(|p| p.1.clone());
            }
            sig.params.get(i + skip).map(|p| p.1.clone())
        };
        for (i, (an, ax)) in ar.iter().enumerate() {
            if let Some(pt) = param_of(i, an) {
                if matches!(pt.mode(), Some("mut" | "out")) {
                    if let Some(r) = root_of(ax) {
                        dests.push(r);
                    }
                }
            }
        }
        if dests.is_empty() {
            return;
        }
        for (i, (an, ax)) in ar.iter().enumerate() {
            let by_value = param_of(i, an).is_some_and(|pt| pt.mode().is_none() && !pt.is_ref());
            if !by_value {
                continue;
            }
            let h = self.expr_holds(ax);
            if h.is_empty() {
                continue;
            }
            for d in &dests {
                self.kept.entry(*d).or_default().extend(h.iter().copied());
                self.ever.entry(*d).or_default().extend(h.iter().copied());
            }
        }
    }
    fn apply(
        &mut self, e: &Ep, f: Di, receiver: Option<(&Ep, T)>, ar: &Args, given: Option<&[crate::base::tree::Np]>,
        want: &T, fail: Fail,
    ) -> T {
        let before = self.uses.clone();
        let d = self.c.d(f);
        let b = if d.interface.is_some() { self.c.known(f).given.clone() } else { Bound::new() };
        let (receiver, own) = receiver.map_or((None, T::Nil), |(r, t)| (Some(r), t));
        let mut c = Call { e, f, d, receiver, own, b, named: Bound::new(), label: false, strip: false, joined: None, join_bad: false };
        let info = self.c.i_mut(e);
        (info.func, info.receiver) = (Some(f), receiver.cloned());
        let r = self.apply_to(&mut c, ar, given, want, fail);
        self.store_kept(&c, ar, receiver);
        let info = self.c.i_mut(e);
        (info.bound, info.named) = (Some(Arc::new(c.b)), Some(Arc::new(c.named)));
        self.hide_state(&c.d, c.receiver, f, &before);
        if self.c.i(e).never {
            self.fatal.extend(self.uses.difference(&before).copied());
        } else {
            for x in self.c.uses_of(f).iter() {
                self.fatal.remove(x);
            }
        }
        r
    }
    /// State behind another module is used `of` the module.
    fn hide_state(&mut self, d: &Decl, receiver: Option<&Ep>, f: Di, before: &Uses) {
        if d.m == self.m || self.c.m(d.m).is_std() || d.interface.is_some() {
            return;
        }
        let uses = self.c.uses_of(f);
        let hidden: Vec<Use> = uses.iter().filter(|u| self.c.hidden(d.m, **u)).copied().collect();
        if !hidden.is_empty() {
            self.uses.retain(|x| before.contains(x) || !hidden.contains(x));
        }
        let of_parameter = |x: &Ep| self.c.signature(self.i).params.iter().any(|p| p.0 == super::first_part(Self::txt(x)) && p.1.is_ref());
        let shared = receiver.is_some_and(of_parameter);
        let fields = shared && d.uses.iter().any(|u| self.c.private_field(f, u.1, self.m));
        if fields || !hidden.is_empty() {
            // The module of the called function, whole: a marker by its last
            // part would stand for every module ending in that name alike.
            self.uses.insert(("of", self.c.m(d.m).name));
        }
    }
    fn apply_to(
        &mut self, c: &mut Call, ar: &Args, given: Option<&[crate::base::tree::Np]>, want: &T, fail: Fail,
    ) -> T {
        let (l, d) = (c.e.l, c.d.clone());
        self.c.copying = d.name == "copy" && self.c.mod_name(&d) == "gabbro.accelerator";
        self.check_entry_call(c);
        let s = self.c.signature(c.f);
        let mut params = &s.params[..];
        if let (Some(("self", own)), Some(_)) = (params.first(), c.receiver) {
            self.receive(c, own);
            params = &params[1..];
        }
        if let Some(given) = given {
            self.bind_given(c, given);
        }
        if d.name == "build" && self.c.mod_name(&d) == "gabbro.simd" {
            let want = c.b.get("T").cloned().unwrap_or(T::Nil);
            ar.iter().for_each(|x| {
                self.ex(&x.1, &want);
            });
            return self.c.subst(&s.result, &c.b);
        }
        if matches!(d.owner, Some("device_address" | "device_part")) && d.name == "write" && ar.len() > 1 {
            return self.write_bits(c, ar);
        }
        if d.owner == Some("register") && (d.name == "change" || matches!(d.name, "write" | "show") && has_name(ar)) {
            return self.write_bits(c, ar);
        }
        let ar: Args =
            ar.iter().filter(|a| !matches!(a.0, Some("scope" | "where_true" | "after_ticket"))).cloned().collect();
        let first_mut = self.label_arguments(c, &ar);
        if d.name == "wait_all" {
            ar.iter().for_each(|x| {
                self.ex(&x.1, &T::Nil);
            });
            self.uses.insert(("wait", ""));
            self.c.i_mut(c.e).error = self.c.subst(&s.error, &c.b);
            if fail == Fail::Nobody {
                self.err(l, "failure-unhandled", d.name);
            }
            return unit();
        }
        if s.result.has_gen() && !want.is_nil() && !want.is_any() {
            let mut wanted = Bound::new();
            if self.c.unify(&s.result, want, &mut wanted) {
                wanted.retain(|_, v| !v.is_any());
                wanted.into_iter().for_each(|(k, v)| {
                    c.b.entry(k).or_insert(v);
                });
            }
        }
        let (params, ar) = self.functions_given(c, params, ar);
        let params = &params[..];
        // A channel or question of level `l` takes `secret[T, l]` for its `T` (§22.6 rule 6):
        // the value may be labelled up to the level the receiver may learn.
        let to_level = match (d.owner, d.name) {
            (Some("channel"), "send") | (Some("question" | "signed_question"), "ask") => c.receiver.and_then(|recv| {
                let entity = super::first_part(Self::txt(recv));
                self.c.find(self.m, entity).and_then(|named| match named {
                    crate::sem::Named::D(i) => Some(self.c.entity_level(&self.c.d(i))),
                    _ => None,
                })
            }),
            _ => None,
        };
        let g = Given { what: d.name.into(), params, ctor: false, to_level, strip: c.strip };
        let begun = self.waiting.len();
        if let (Some(recv), Some(("self", own))) = (c.receiver, s.params.first()) {
            if !own.is_ref() {
                self.waits_for_call(recv);
            }
        }
        if c.label {
            // A labelled call writes labelled values: what it writes through `&mut` or
            // `&out` must stand in memory whose elements are labelled themselves.
            let written = |f: &mut Self, pt: &T, at: &T| {
                if matches!(pt.mode(), Some("mut" | "out")) {
                    let elem = at.deref().clone();
                    if !f.c.fully_labelled(&elem) {
                        f.err(l, "flow-forbidden", format!("{} writes labelled values through {pt} into unlabelled memory", d.name));
                    }
                }
            };
            for (idx, (an, ax)) in ar.iter().enumerate() {
                let pname = an.or_else(|| params.get(idx).map(|p| p.0));
                if let Some((_, pt)) = pname.and_then(|n| params.iter().find(|p| p.0 == n)) {
                    let at = self.c.i(ax).ty.clone();
                    let pt = pt.clone();
                    written(self, &pt, &at);
                }
            }
            if let (Some(recv), Some((_, own))) = (c.receiver, s.params.first()) {
                let at = self.c.i(recv).ty.clone();
                let own = own.clone();
                written(self, &own, &at);
            }
        }
        c.named = self.arguments(&g, &ar, l, &mut c.b);
        self.waiting.truncate(begun);
        self.default_gens(c);
        self.associate(c);
        self.make_literals(c);
        self.check_gens(c, &ar);
        self.check_bounds(c);
        self.check_free(c);
        self.join_levels(c, &ar);
        let fx = self.effects(c, &ar);
        self.check_waits(c, &fx, params);
        self.entity_uses(c, &fx);
        self.note_stored(c, &ar);
        self.result(c, &ar, &fx, first_mut, fail)
    }
    /// The join of the levels of receiver and arguments: a labelled operation gives it,
    /// whichever of its inputs the level came from.
    fn join_levels(&mut self, c: &mut Call, ar: &Args) {
        let mut types: Vec<T> = ar.iter().map(|x| self.c.i(&x.1).ty.clone()).collect();
        if let Some(recv) = c.receiver {
            types.push(self.c.i(recv).ty.clone());
        }
        types.push(c.own.clone());
        let (mut joined, mut bad) = (None::<Name>, false);
        for t in &types {
            let d = t.deref().clone();
            bad |= self.c.has_param_level(&d);
            for lv in self.c.deep_levels(&d) {
                joined = match joined {
                    None => Some(lv),
                    Some(j) => match self.c.level_join(j, lv) {
                        Some(u) => Some(u),
                        None => {
                            bad = true;
                            None
                        }
                    },
                };
            }
        }
        (c.joined, c.join_bad) = (joined, bad);
    }
    /// Functions among the arguments fix the type of their parameter; the others are what the call hands over.
    fn functions_given(&mut self, c: &mut Call, params: &[(Name, T)], mut ar: Args) -> (Vec<(Name, T)>, Args) {
        let mut rest = params.to_vec();
        for (i, (n, p)) in params.iter().enumerate().rev() {
            if !self.c.takes_function(&c.d, p) {
                continue;
            }
            let T::Gen(g) = p else { continue };
            rest.remove(i);
            let at = ar.iter().enumerate().position(|(j, a)| a.0.map_or(j == i, |m| m == *n));
            let Some(at) = at else {
                self.err(c.e.l, "argument-mismatch", format!("{}: {n} is missing", c.d.name));
                continue;
            };
            let (_, x) = ar.remove(at);
            let t = match &x.k {
                K::Fun(z) => self.c.literal(z),
                K::Id(f) if self.get(f).is_none() => T::Const(f),
                _ => self.ex(&x, &T::Nil),
            };
            self.c.i_mut(&x).ty = T::Const("function");
            c.b.insert(g, t);
        }
        (rest, ar)
    }
    fn check_entry_call(&mut self, c: &Call) {
        let kind = |o: &Option<Ep>| {
            o.as_ref().map(|o| match &o.k {
                K::Call(f, _) => Self::txt(f),
                _ => Self::txt(o),
            })
        };
        let batch = matches!(kind(&c.d.on), Some("grid" | "batch")) && kind(&self.d.on) == Some("batch");
        if c.d.on.is_some() && !batch {
            self.err(c.e.l, "entry-called", c.d.name);
        }
    }
    /// The value before the dot stands for `self`.
    fn receive(&mut self, c: &mut Call, own: &T) {
        let (l, d, recv) = (c.e.l, c.d.clone(), c.receiver.unwrap());
        let base = c.own.deref().clone();
        let q = own.deref();
        // A receiver taken for writing holds memory of exactly its level.
        let var = if matches!(own.mode(), Some("mut" | "out")) {
            super::unify::Var::Inv
        } else {
            super::unify::Var::Cov
        };
        let mut ok = match (q, &base) {
            (T::Slice(x), T::Array(_, y)) => self.c.unify_v(x, y, &mut c.b, var),
            _ => self.c.unify_v(q, &base, &mut c.b, var),
        };
        let holder = matches!(base.n(), "own" | "lent" | "common" | "smooth" | "flat" | "secret");
        if !ok && holder && !base.args().is_empty() {
            let inner = base.arg(0);
            ok = self.c.unify(q, inner, &mut c.b)
                || matches!(inner.n(), "common" | "own") && self.c.unify(q, inner.arg(0), &mut c.b);
        }
        let general = matches!(base, T::Any | T::Gen(_) | T::Dyn(_)) || matches!(q, T::Gen(_)) || base.n() == "driver";
        let written = d.interface.is_some() && (d.body.is_some() || q.n() == "Self");
        if !ok && !general && !written && !matches!(d.owner, Some("integer" | "place" | "value")) {
            self.err(l, mismatch(q, &base), format!("{}: self is {q}, got {base}", d.name));
        }
        if let (T::Slice(x), T::Array(_, y)) = (q, &base) {
            if let T::Gen(g) = **x {
                c.b.insert(g, (**y).clone());
            }
        }
        c.b.entry("Self").or_insert(base.clone());
        if d.owner == Some(q.n()) && q.n() == base.n() && !q.has_gen() {
            for (g, v) in self.c.bound_of(&base) {
                c.b.entry(g).or_insert(v);
            }
        }
        // With `K` of `Map[K, V]` the arguments of type `K.N` are known.
        self.associate(c);
        let text = Self::txt(recv);
        let given = self.c.i(recv).ty.clone();
        let shared = self.c.i(recv).shared || given.deref().exposed();
        if shared
            && !self.clause
            && !matches!(d.owner, Some("atomic" | "lent" | "register" | "device_address" | "device_part"))
            && !matches!(q.n(), "lent" | "atomic")
        {
            if !VIEWS.contains(&d.name) && !d.has("field") {
                self.err(l, "shared-access", format!("{text}.{}", d.name));
            }
            self.shared_result = true;
        }
        if matches!(d.name, "cancel" | "detach") && base.n() == "started" {
            self.check_no_linear(l, &base);
        }
        match own.mode() {
            Some("mut") if !given.is_mut() && !self.mutable(recv) => {
                self.err(l, "assign-immutable", format!("{text}.{} changes {text}", d.name));
            }
            Some(_) => {}
            None => {
                if given.is_ref() && self.c.linear(given.deref()) {
                    self.err(l, "value-leaked", format!("{text}.{} consumes a borrow", d.name));
                }
                if !matches!(recv.k, K::Call(..) | K::Try(_)) {
                    self.take(recv, &given);
                }
            }
        }
    }
    /// The arguments in brackets: `name::[u32, 4]`.
    fn bind_given(&mut self, c: &mut Call, given: &[crate::base::tree::Np]) {
        let gens = c.d.gen_names();
        if given.len() > gens.len() {
            self.err(c.e.l, "argument-mismatch", format!("{}: too many generic arguments", c.d.name));
        }
        if c.d.name == "lock_when" && gens.contains(&"K") {
            c.b.entry("K").or_insert(T::Const(".inside"));
        }
        let mut free: Vec<Name> = gens.clone();
        if c.receiver.is_some() {
            free.retain(|g| !c.b.contains_key(g));
            if free.is_empty() && gens.first().is_some_and(|g| c.b.contains_key(g)) {
                free = gens.clone();
            }
            // A parameter of the owner that its `self` fixes to one type, as `pages`, is not among those to give.
            let text = c.d.node.text();
            let own: Vec<&str> = rx(r"fn[\w.]+\[([^\]]*)\]").cap(&text).map_or(vec![], |x| x.g(1).split(',').collect());
            let own: Vec<&str> = own.iter().map(|x| x.split(':').next().unwrap().trim()).collect();
            if free.len() > given.len() && !own.is_empty() {
                free.retain(|g| own.contains(g));
            }
        }
        let own = (!self.own.is_nil()).then(|| self.own.clone());
        for (g, z) in free.into_iter().zip(given) {
            let t = self.c.argument(z, self.m, &self.gs, own.as_ref());
            let ranged = matches!(&t, T::N(_, _, _, Some(x)) if x.range.is_some());
            let bounds = c.d.gens.iter().find(|x| x.0 == g).map(|x| x.1.clone()).unwrap_or_default();
            if ranged && c.d.name != "convert" && bounds.iter().any(|b| computes(b)) {
                self.err(c.e.l, "type-mismatch", format!("{}: {t} with a range does not compute", c.d.name));
            }
            c.b.insert(g, t);
        }
    }
    fn write_bits(&mut self, c: &Call, ar: &Args) -> T {
        let bits = c.receiver.and_then(|r| self.c.i(r).register.clone()).unwrap_or_default();
        for (i, (n, x)) in ar.iter().enumerate() {
            let value = c.receiver.filter(|_| i == 0 && n.is_none()).map(|r| self.c.i(r).ty.deref());
            let value = value.map(|t| if t.n() == "register" { t.arg(0).clone() } else { t.clone() });
            let part = value.filter(|t| matches!(t.n(), "device_address" | "device_part"));
            let t = part.as_ref().or_else(|| n.and_then(|n| bits.get(n)));
            if t.is_none() {
                self.err(c.e.l, "argument-mismatch", format!("register field {}", n.unwrap_or("")));
            }
            self.ex(x, t.unwrap_or(&T::Any));
        }
        unit()
    }
    /// Operations that take the same time for every value take labelled ones and give a labelled result.
    fn label_arguments(&mut self, c: &mut Call, ar: &Args) -> bool {
        let d = &c.d;
        let std = self.c.m(d.m).is_std();
        let simple = matches!(self.c.mod_name(d), "gabbro.bits" | "gabbro.simd")
            || std && matches!(d.name, "select" | "wrap" | "bits_as" | "min" | "max")
            || d.has("constant_time");
        if !simple && !self.takes_label(c, ar) {
            return false;
        }
        if !std {
            self.c.constant_time.insert(c.f);
        }
        let mut ts: Vec<T> = ar.iter().map(|x| self.ex(&x.1, &T::Any)).collect();
        if simple {
            // A labelled receiver counts as a labelled argument: `sx.min(7)` is secret.
            if let Some(recv) = c.receiver {
                ts.push(self.c.i(recv).ty.clone());
            }
        }
        c.label = ts.iter().any(|t| t.unlabelled() != *t);
        c.strip = c.label;
        ts.first().is_some_and(T::is_mut)
    }
    /// A private function of the module without uses is checked once more for a labelled argument.
    fn takes_label(&self, c: &Call, ar: &Args) -> bool {
        let d = &c.d;
        let own = d.kind == "fn" && d.m == self.m && !self.c.m(self.m).is_std() && !d.public;
        if !own || d.on.is_some() || c.receiver.is_some() || !d.uses.is_empty() {
            return false;
        }
        let labelled = |x: &Ep| {
            let t = &self.c.i(x).ty;
            let t = if t.is_nil() { x.id().and_then(|n| self.get(n)).map_or(t, |v| &v.t) } else { t };
            t.n() == "secret"
        };
        let sig = self.c.known(c.f).sig.as_ref();
        ar.iter().any(|x| labelled(&x.1))
            && !sig.is_some_and(|s| s.params.iter().any(|p| p.1.to_string().contains("secret")))
    }
    fn default_gens(&mut self, c: &mut Call) {
        let gens = c.d.gen_names();
        for g in &gens {
            if !c.b.contains_key(g) {
                if let Some(t) = self.c.default_of(&c.d, g) {
                    c.b.insert(g, t);
                }
            }
        }
        if self.c.mod_name(&c.d) == "gabbro.core" {
            for (g, d) in [("K", ".inside"), ("H", "heap")] {
                if gens.contains(&g) {
                    c.b.entry(g).or_insert(T::Const(d));
                }
            }
        }
        if let Some(r) = c.receiver.filter(|_| c.d.owner == Some("pool") && gens.contains(&"P")) {
            let pool = self.behind_guard(r);
            c.b.entry("P").or_insert(T::Const(pool));
        }
    }
    /// A type implements an interface once, so with `S` the `T` of `S: Walk[T]` is known.
    fn associate(&mut self, c: &mut Call) {
        // In a function that an interface writes, `Self.T` is that of the interfaces behind its colon.
        if let (Some(i), Some(own)) = (c.d.interface, c.b.get("Self").cloned()) {
            for q in self.c.parents(i) {
                let q = self.c.d(q);
                let given = self.interface_arguments(&own, q.name);
                for (n, t) in q.gen_names().into_iter().zip(given) {
                    c.b.entry(super::joined("Self", n)).or_insert(t);
                }
            }
        }
        for (g, bounds) in c.d.gens.clone() {
            let Some(v) = c.b.get(g).cloned() else { continue };
            for x in bounds {
                let (head, of) = x.split_once('[').unwrap_or((x, ""));
                let given = self.interface_arguments(&v, head.trim());
                if of.is_empty() {
                    // `S: Walk` alone: the parameters of the interface are `S.T`.
                    let Some(i) = self.c.find_kind(c.d.m, head, "interface") else { continue };
                    for (n, t) in self.c.d(i).gen_names().into_iter().zip(given) {
                        c.b.insert(super::joined(g, n), t);
                    }
                    continue;
                }
                let of: Vec<Name> = of.trim_end_matches(']').split(',').map(|y| name(y.trim())).collect();
                for (n, t) in of.into_iter().zip(given) {
                    if c.d.gens.iter().any(|q| q.0 == n) {
                        c.b.entry(n).or_insert(t);
                    }
                }
            }
        }
    }
    /// With `S` of `[S: Walk]` its `S.T` is known.
    pub fn add_associated(&mut self, gens: &[(Name, Vec<Name>)], m: super::Mi, b: &mut Bound) {
        for (g, bounds) in gens {
            let Some(q) = b.get(g).cloned() else { continue };
            for x in bounds.iter().filter(|x| !x.contains('[')) {
                let Some(of) = self.c.find_kind(m, x, "interface") else { continue };
                let given = self.interface_arguments(&q, x);
                for (n, t) in self.c.d(of).gen_names().into_iter().zip(given) {
                    b.insert(super::joined(g, n), t);
                }
            }
        }
    }
    pub fn interface_arguments(&mut self, v: &T, head: &str) -> Vec<T> {
        if let T::Gen(g) = v {
            if self.bounds(g).contains(&head) {
                let i = self.c.find_kind(self.m, head, "interface");
                return i.map_or(vec![], |i| self.c.d(i).gen_names().iter().map(|n| T::Gen(super::joined(g, n))).collect());
            }
            let own = self.bounds(g).iter().find_map(|b| b.split_once('[').filter(|b| b.0.trim() == head).map(|b| b.1));
            return own.map_or(vec![], |b| b.trim_end_matches(']').split(',').map(|y| T::Gen(name(y.trim()))).collect());
        }
        if v.n() == "passes" && head == "Walk" || v.n() == "drain" && head == "Sequence" {
            return vec![v.arg(0).clone()];
        }
        let impls = self.c.impls.clone();
        let (own, all): (Vec<_>, Vec<_>) =
            impls.iter().filter(|i| i.interface == head).partition(|i| i.target == v.n());
        // The implementation of the type itself goes before one for a type parameter.
        for i in own.into_iter().chain(all) {
            let bounds = super::load::gens(&i.node);
            let gens: Vec<Name> = bounds.iter().map(|g| g.0).collect();
            if i.target != v.n() {
                let of = bounds.iter().find(|g| g.0 == i.target);
                if !of.is_some_and(|g| g.1.iter().all(|b| self.meets(v, b, i.m))) {
                    continue;
                }
            }
            let target = self.c.typ(i.node.the("type"), i.m, &gens, None);
            let mut b = Bound::new();
            if !self.c.unify(&target, v, &mut b) {
                continue;
            }
            self.add_associated(&super::load::gens(&i.node), i.m, &mut b);
            for g in &gens {
                b.entry(g).or_insert(T::Any);
            }
            let mut types: Vec<T> = vec![];
            if let Some(args) = i.node.the("name_type").one("generic_args") {
                let args: Vec<_> = args.all(&["generic_arg"]).map(|a| a.one("type").cloned()).collect();
                types = args.iter().flatten().map(|t| self.c.typ(t, i.m, &gens, None)).collect();
                types = types.iter().map(|t| self.c.subst(t, &b)).collect();
            }
            // What the header leaves out stands at its default, as at a use of the interface.
            if let Some(face) = self.c.find_kind(i.m, head, "interface") {
                let face = self.c.d(face);
                for (j, g) in face.gen_names().into_iter().enumerate() {
                    if j >= types.len() {
                        let Some(t) = self.c.default_of(&face, g) else { break };
                        types.push(self.c.subst(&t, &b));
                    }
                }
            }
            return types;
        }
        vec![]
    }
    /// Every type parameter is fixed by the call.
    fn check_gens(&mut self, c: &Call, ar: &Args) {
        let (l, d) = (c.e.l, &c.d);
        let s = self.c.signature(c.f);
        let unknown = ar.iter().any(|x| self.c.i(&x.1).ty.is_any());
        for g in d.gen_names() {
            match c.b.get(g) {
                None if !unknown && d.kind == "fn" => {
                    let in_params = s.params.iter().any(|p| p.1.mentions(g));
                    let checked = || {
                        let t = d.node.text();
                        t.contains("ensures") || !t.contains("requires")
                    };
                    if s.result.mentions(g) || !self.c.m(d.m).is_std() && !in_params && checked() {
                        self.err(l, "type-needed", format!("{}: {g}", d.name));
                    }
                }
                Some(v) if v.is_literal() && !self.clause => {
                    self.err(l, "type-needed", format!("{}: a literal does not fix {g}", d.name));
                }
                _ => {}
            }
        }
        if self.clause {
            return;
        }
        for (_, p) in s.params.iter().filter(|p| matches!(p.1.mode(), Some("mut" | "out"))) {
            let mut z = p.deref();
            while let Some(x) = z.element() {
                z = x;
            }
            if let T::Gen(g) = z {
                if let Some(v) = c.b.get(g).filter(|v| self.c.has_place(v)) {
                    self.err(l, "place-named", format!("{}: {g} = {v}", d.name));
                }
            }
        }
    }
    fn check_bounds(&mut self, c: &Call) {
        if c.d.name == "first" && self.c.m(c.d.m).name == "gabbro.tasks" {
            for g in c.b.values().cloned().collect::<Vec<_>>() {
                self.check_no_linear(c.e.l, &super::ty::n_of("started", vec![g], None));
            }
        }
        if self.clause {
            return;
        }
        let (l, d) = (c.e.l, c.d.clone());
        self.label_fits = c.label;
        for (g, bounds) in &d.gens {
            let Some(v) = c.b.get(g).cloned() else { continue };
            for x in bounds {
                let head = x.split('[').next().unwrap();
                if head == "fields" && !matches!(v, T::Gen(_)) {
                    let i = name(x["fields[".len()..].trim_end_matches(']'));
                    let mut parts: Vec<T> = self.c.members(&v).iter().map(|m| m.1.clone()).collect();
                    parts.extend(v.element().cloned());
                    let bad = parts.is_empty().then_some(v.clone()).or_else(|| parts.into_iter().find(|p| !self.meets(p, i, d.m)));
                    if let Some(p) = bad {
                        self.err(l, "type-mismatch", format!("{}: {g} = {v}: {p} is not {i}", d.name));
                    }
                    continue;
                }
                let ft = if let T::Const(f) = v { self.c.find_d(d.m, head).map(|q| (q, f)) } else { None };
                if let Some((q, f)) = ft.filter(|q| self.c.is_function_type(q.0)) {
                    self.check_function_argument(c, (g, x), q, f, l);
                } else if matches!(head, "function" | "predicate" | "later") && self.c.signature(c.f).params.iter().any(|(_, t)| matches!(t, T::Gen(x) if *x == *g)) {
                    // A function handed over under such a bound runs inside
                    // the call; its failure must be one the call states
                    // itself. allocate_with states else OutOfMemory, so an
                    // element function failing with its own error is refused.
                    // A bound that stands only in a receiver's type
                    // (started[F]) is not handed over here: started.wait
                    // fails as F does, by its own statement.
                    let z = match &v {
                        T::Fn(z) => Some(*z),
                        T::Const(f) => self.c.find_kind(self.m, f, "fn"),
                        _ => None,
                    };
                    if let Some(z) = z {
                        let eb = self.c.signature(z).error.clone();
                        if !eb.is_nil() && !eb.has_gen() {
                            let raw = self.c.signature(c.f).error.clone();
                            if !raw.mentions(*g) {
                                let ea = self.c.subst(&raw, &c.b);
                                if ea != eb {
                                    let es = if ea.is_nil() { "no failure".to_string() } else { ea.to_string() };
                                    self.err(l, "contract-mismatch", format!("{} fails with {eb}, but {} states {es}", self.c.d(z).name, d.name));
                                }
                            }
                        }
                    }
                } else if matches!(d.name, "as_slice" | "as_slice_mut" | "as_layout" | "as_layout_mut" | "typed" | "typed_common")
                    && self.c.m(d.m).is_std()
                    && !self.c.any_bits(&v)
                {
                    // What comes in from outside memory: every bit pattern must be a value (12.2).
                    self.err(l, "outside-type", format!("{}: not every bit pattern is a {v}", d.name));
                } else if !self.meets(&v, head, d.m) {
                    let atomic = head == "wire" && self.c.atomic_inside(&v);
                    let kind = if atomic { "atomic-width" } else { "type-mismatch" };
                    self.err(l, kind, format!("{}: {g} = {v} is not {x}", d.name));
                }
            }
        }
    }
    fn check_function_argument(&mut self, c: &Call, (g, x): (Name, Name), q: Di, f: Name, l: usize) {
        match self.c.find_kind(self.m, f, "fn") {
            Some(z) => {
                let words = rx(r"[\w.]+").all(x);
                let args = words[1..].iter().map(|y| {
                    let y = name(y.g(0));
                    c.b.get(y).cloned().unwrap_or(T::Gen(y))
                });
                let t = n_of(self.c.d(q).name, args.collect(), Some(q));
                self.expect(&t, &T::Fn(z), l, "");
            }
            None if !self.gs.contains(&f) => {
                self.err(l, "type-mismatch", format!("{}: {g} = {f} is no {x}", c.d.name));
            }
            None => {}
        }
    }
    /// Memory is freed only when what it holds is gone.
    fn check_free(&mut self, c: &Call) {
        let (l, d) = (c.e.l, c.d.clone());
        let Some(recv) = c.receiver else { return };
        let t = self.c.i(recv).ty.clone();
        if d.name == "free" && d.owner == Some("own") && t.n() == "own" {
            let z = t.arg(0);
            let inner = z.element().filter(|_| matches!(z, T::Slice(_))).unwrap_or(z);
            if matches!(z, T::Slice(_)) && inner.n() == "optional" && self.c.linear(inner) {
                self.c.i_mut(c.e).func = self.c.method_at(self.c.owner_key(&t), "free_empty");
            } else if matches!(z, T::Dyn(i) if self.c.ends_itself(i)) {
                self.err(l, "value-leaked", format!("{z} ends by a function of its interface"));
            } else if self.c.linear(inner)
                && !matches!(z.n(), "offsets" | "decoder" | "encoder")
                && !self.emptied(Self::txt(recv), z)
            {
                self.err(l, "value-leaked", format!("free of {z}, which holds linear values"));
            }
        }
        if d.name == "free_all" && d.owner == Some("own") && self.c.lost_by_free_all(t.deref()) {
            self.err(l, "value-leaked", format!("free_all of {t}, which holds linear values that are no owners"));
        }
        if matches!(d.name, "take_back" | "free" | "allow" | "split" | "into_common" | "finish")
            && !self.clause
            && matches!(t.deref().n(), "lent" | "batch_of")
        {
            self.confirm(l, d.name);
        }
    }
    /// Has every linear field of the record been taken out?
    fn emptied(&mut self, at: Name, z: &T) -> bool {
        let open = z.decl().map(|d| self.c.d(d)).is_some_and(|d| d.kind == "record" && !d.has("opaque"));
        if !open {
            return false;
        }
        let text = self.d.node.text();
        // By rule 5 of section 11.4 a record with `given` holds nothing where its atomics say so.
        let gives = z.decl().is_some_and(|d| self.c.d(d).node.text().contains("given_empty("));
        if gives && rx(r"requires\w*self\.\w+==self\.\w+").is(&text) {
            return true;
        }
        self.c.members(z).iter().filter(|(_, t)| self.c.linear(t)).all(|(n, t)| {
            self.has_moved(&format!("{at}.{n}"))
                || self.has_moved(&format!("{at}.{n}=none"))
                || t.element().is_some() && rx(&format!(r"\b{n}\[\w+\]\.take\(\)")).is(&text)
        })
    }
    fn result(&mut self, c: &Call, ar: &Args, fx: &Uses, first_mut: bool, fail: Fail) -> T {
        let (l, d) = (c.e.l, c.d.clone());
        let s = self.c.signature(c.f);
        let module = self.c.mod_name(&d);
        let returns = !(s.result.is_never() && s.error.is_nil());
        if !returns && !self.held.is_empty() && !self.clause {
            let text = format!("{} never returns while {} is held", d.name, self.held.last().unwrap());
            self.err(l, "wait-misplaced", text);
        }
        if module.ends_with("power") && d.name == "suspend" {
            for (n, v) in self.vars.concat() {
                let t = v.t.deref();
                let held = t.n() == "lent" || t.n() == "own" && t.arg(0).n() == "device";
                if held && !self.gone(n) {
                    self.err(l, "suspend-with-live-device", format!("{n}: {}", v.t));
                }
            }
        }
        if fx.contains(&("finish", "")) && !self.clause {
            for (n, v) in self.vars.concat() {
                if self.c.linear(&v.t) && !self.has_moved(n) && !self.taken_apart(n, &v.t) {
                    self.err(l, "value-leaked", format!("{n}: {} at {}, which ends the thread", v.t, d.name));
                }
            }
        }
        let mut error = self.c.subst(&s.error, &c.b);
        let mut r = self.c.subst(&s.result, &c.b);
        if c.label && r.n() != "secret" {
            if c.join_bad && !matches!(r, T::Any | T::N("unit" | "never", ..)) {
                self.err(l, "flow-forbidden", format!("{}: no level stands above its labelled inputs", d.name));
            }
            r = self.labelled_at(&r, c.joined);
        }
        self.check_special(c, ar, &r);
        if let Some(recv) = c.receiver {
            r = self.result_of_receiver(c, recv, r);
        }
        if module == "gabbro.simd" && d.name == "rest" && first_mut {
            if let T::Ref(_, x) = &r {
                r = borrow("mut", (**x).clone());
            }
        }
        r = self.outcome(r);
        if std::mem::take(&mut self.shared_result) {
            r = self.expose(r);
        }
        if let Some(recv) = c.receiver {
            r = self.after_method(c, recv, r);
        }
        let vector = d.gen_names().into_iter().filter_map(|g| c.b.get(g)).find(|t| matches!(t.n(), "vec" | "tile"));
        if let Some(v) = vector.filter(|_| matches!(s.result, T::Gen(_)) && r.is_number()) {
            r = v.with_args([&[r], &v.args()[1..]].concat());
        }
        if r.n() == "passes" {
            if let Some((_, x)) = ar.first() {
                let mode = self.c.i(x).ty.mode().unwrap_or("");
                self.c.i_mut(c.e).source_mode = Some(mode);
            }
        }
        if let T::Outcome(t, e2) = r {
            r = (*t).clone();
            if error.is_nil() {
                error = (*e2).clone();
            }
        }
        if c.label && r.n() == "secret" {
            if let Some(rl) = crate::sem::Sem::level_const(&r) {
                if c.join_bad {
                    self.err(l, "flow-forbidden", format!("{}: no level stands above its labelled inputs", d.name));
                } else if let Some(j) = c.joined {
                    match self.c.level_join(rl, j) {
                        Some(up) if up != rl => {
                            r = self.c.core_t("secret", vec![r.arg(0).clone(), constant(up)]);
                        }
                        Some(_) => {}
                        None => {
                            self.err(l, "flow-forbidden", format!("{}: no level stands above its labelled inputs", d.name));
                        }
                    }
                }
            }
        }
        self.c.i_mut(c.e).error = error.clone();
        if !error.is_nil() && fail == Fail::Nobody && !self.clause {
            self.err(l, "failure-unhandled", format!("{} can fail with {error}", d.name));
        }
        if error.is_nil() && fail == Fail::Else {
            self.err(l, "type-mismatch", format!("else after {}, which cannot fail", d.name));
        }
        if r.is_never() && error.is_nil() {
            self.c.i_mut(c.e).never = true;
        }
        r
    }
    fn labelled_at(&self, t: &T, lv: Option<Name>) -> T {
        match t {
            T::Any | T::N("unit" | "never", ..) => t.clone(),
            T::Ref(..) | T::Slice(_) | T::Array(..) | T::Tuple(_) => {
                t.map(&mut |x| self.labelled_at(x, lv))
            }
            _ if t.n() == "secret" => {
                // Already labelled: raise its level to the join, never wrap it twice.
                match (lv, crate::sem::Sem::level_const(t)) {
                    (Some(lv), Some(have)) => match self.c.level_join(have, lv) {
                        Some(at) if at != have => self.c.core_t("secret", vec![t.arg(0).clone(), constant(at)]),
                        _ => t.clone(),
                    },
                    _ => t.clone(),
                }
            }
            _ => match lv {
                Some(lv) => self.c.core_t("secret", vec![t.clone(), constant(lv)]),
                None => self.c.core_t("secret", vec![t.clone()]),
            },
        }
    }
    /// `result_of[f]` and `either[...]` lead to the results of functions.
    fn outcome(&mut self, r: T) -> T {
        match r.n() {
            "result_of" => match self.c.find_d(self.m, &r.arg(0).to_string()) {
                Some(f) => {
                    let s = self.c.signature(f);
                    T::Outcome(s.result.clone().into(), s.error.clone().into())
                }
                None => T::Any,
            },
            "either" => {
                let parts = r.args().iter().map(|x| match self.outcome(x.clone()) {
                    T::Outcome(t, _) => (*t).clone(),
                    t => t,
                });
                let parts = parts.collect();
                r.with_args(parts)
            }
            _ => r,
        }
    }
    /// A task whose result is dropped returns nothing that must be consumed.
    fn check_no_linear(&mut self, l: usize, t: &T) {
        let Some(f) = self.c.find_d(self.m, &t.arg(0).to_string()) else { return };
        let (s, n) = (self.c.signature(f), self.c.d(f).name);
        for z in [&s.result, &s.error] {
            if self.c.linear(z) {
                self.err(l, "value-leaked", format!("the task {n} may return {z}"));
            }
        }
    }
}

fn has_name(ar: &Args) -> bool {
    ar.first().is_some_and(|a| a.0.is_some())
}

/// The type arguments that the call fixed.
fn filled(d: &Decl, b: &Bound) -> Vec<T> {
    d.gens.iter().map(|g| b.get(g.0).cloned().unwrap_or(T::Any)).collect()
}

/// The name of the system call that an `outside_call` declares.
pub fn called_name(d: &Decl) -> Option<String> {
    rx(r#"name:"(\w+)""#).cap(&d.node.text()).map(|c| c.g(1).to_string())
}
/// An interface with operations whose results leave a range.
fn computes(b: &str) -> bool {
    matches!(b, "number" | "integer" | "floating" | "atomic_word" | "register_word" | "word")
}
