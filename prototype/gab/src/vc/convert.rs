//! From the checked program to the form that the conditions are read from. Every thread makes its own.
use super::prog::*;
use crate::base::ast::{self, Args as Arguments, Body, Ep, K as Form, S as Statement, Sk as Kind};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::base::tree::Np;
use crate::sem::fun::{Change, Fun, Var};
use crate::sem::ty::{boolean, Di, Mi, T};
use crate::sem::{is_std, Named, Sem};
use crate::vc::fast::HashMap;
use std::sync::Arc;

pub fn program(s: &mut Sem) -> Prog {
    let own = own_names(s);
    let mut c = Convert { s, m: Mi(0), cur: Di(0), gens: vec![], texts: HashMap::default(), words: HashMap::default(), own };
    let values = c.s.values.clone();
    let mut d: Vec<Decl> = vec![];
    // A function type inside a declaration is a declaration of its own, made when the type is read.
    while d.len() < c.s.decls.len() {
        let next = c.declaration(Di(d.len() as u32));
        d.push(next);
    }
    let fnvalues = c.function_values(values, &mut d);
    let (order, statics) = c.asked(&d);
    let implconst = c.implemented_constants();
    let methods = c.s.methods.clone().into_iter().map(|(((m, o), n), d)| (((m.0 as usize, c.str(o)), c.str(n)), at(d))).collect();
    let m = c.s.all_mods().map(|m| c.module(m)).collect();
    let core = c.s.core.0 as usize;
    let mut called = vec![false; d.len()];
    for i in 0..c.s.decls.len() {
        let Some(body) = c.s.known(Di(i as u32)).body.clone() else { continue };
        crate::base::ast::each_expr(&body, &mut |e| {
            if let Some(f) = c.s.i(e).func {
                if (f.0 as usize) < called.len() {
                    called[f.0 as usize] = true;
                }
            }
        });
    }
    let floats = with_floats(&d);
    Prog::new(d, m, c.texts, methods, order, statics, fnvalues, implconst, core, floats, called)
}

/// Types that share their name with another one. From here on types are told apart by their names, and the emitter
/// knows the types of the language by them; so of several types with one name the language's own keeps it, else the
/// first, and every other one carries its module behind an `@`, which stands in no name of a program.
fn own_names(s: &Sem) -> HashMap<Di, Str> {
    let mut first: HashMap<Name, (bool, Di)> = HashMap::default();
    let types = |d: &crate::sem::Decl| matches!(d.kind, "record" | "union" | "layout" | "type");
    let all = s.decls.iter().enumerate().filter(|(_, d)| types(d)).map(|(i, d)| (Di(i as u32), d));
    let all: Vec<_> = all.map(|(i, d)| (i, d.name, s.m(d.m).is_std(), d.m)).collect();
    for &(i, n, std, _) in &all {
        let at = first.entry(n).or_insert((std, i));
        if std && !at.0 {
            *at = (std, i);
        }
    }
    let other = |&&(i, n, ..): &&(Di, Name, bool, Mi)| first[&n].1 != i;
    all.iter().filter(other).map(|&(i, n, _, m)| (i, format!("{n}@{}", s.m(m).name).into())).collect()
}

/// The bits of a computed NaN are chosen anew each time. So a body that computes with floats gives the same result for
/// the same arguments only where that is no NaN, and one that also looks at bits promises nothing of the kind.
fn with_floats(d: &[Decl]) -> Vec<(bool, bool)> {
    use super::{prog::K, run::may_be_nan, walk::{walk, At}};
    const LOOK: [&str; 4] = ["same_bits", "bits_as", "bytes_of", "copy_sign"];
    const KEEP: [&str; 5] = ["min", "max", "abs", "copy_sign", "bits_as"];
    let mut all: Vec<(bool, bool)> = d
        .iter()
        .map(|d| {
            let float = d.sig.as_ref().is_some_and(|s| may_be_nan(&Some(s.1.clone())));
            (d.body.is_none() && float && !KEEP.contains(&&*d.name), LOOK.contains(&&*d.name))
        })
        .collect();
    let mut over: Vec<Vec<usize>> = vec![vec![]; d.len()];
    for (i, d) in d.iter().enumerate() {
        let Some(body) = &d.body else { continue };
        walk(body, &mut |x| {
            let e = match x {
                At::E(e) => e,
                At::S(s) => {
                    if let Sk::Assign(x, o, ..) = &s.k {
                        all[i].0 |= &**o != "=" && may_be_nan(&x.ty);
                    }
                    return;
                }
            };
            match &e.k {
                K::Bin(o, ..) if matches!(&**o, "+" | "-" | "*" | "/") => all[i].0 |= may_be_nan(&e.ty),
                K::As(..) => all[i].0 |= may_be_nan(&e.ty),
                K::Call(c) => match c.fun {
                    Some(f) => over[i].push(f),
                    None if c.ctor.is_none() && may_be_nan(&e.ty) => all[i] = (true, true),
                    None => {}
                },
                _ => {}
            }
        });
    }
    loop {
        let before = all.clone();
        for i in 0..all.len() {
            for f in &over[i] {
                let f = all[*f];
                all[i] = (all[i].0 | f.0, all[i].1 | f.1);
            }
        }
        if all == before {
            return all;
        }
    }
}

fn at(d: Di) -> usize {
    d.0 as usize
}

/// The value of a number literal in decimal digits.
fn decimal(t: &str) -> String {
    let t = t.replace('_', "");
    let value = match t.get(..2) {
        Some("0x") => u128::from_str_radix(&t[2..], 16),
        Some("0b") => u128::from_str_radix(&t[2..], 2),
        _ => t.parse(),
    };
    value.map_or(t, |v| v.to_string())
}

/// The characters that a literal in quotes stands for.
fn unquoted(t: &str) -> Vec<char> {
    let (mut all, mut it) = (vec![], t[1..t.len() - 1].chars());
    while let Some(c) = it.next() {
        all.push(match c {
            '\\' => match it.next() {
                Some('n') => '\n',
                Some('t') => '\t',
                Some('r') => '\r',
                Some('0') => '\0',
                Some(c) => c,
                None => break,
            },
            c => c,
        });
    }
    all
}

/// A function as a value: its type, the function, the place.
type Value = (Di, Di, (Name, usize), usize, Mi);

struct Convert<'a> {
    s: &'a mut Sem,
    /// The module and the generic names of the declaration that is converted.
    m: Mi,
    cur: Di,
    gens: Vec<Name>,
    texts: HashMap<Str, Option<Ex>>,
    words: HashMap<Name, Str>,
    own: HashMap<Di, Str>,
}

impl Convert<'_> {
    fn str(&mut self, n: Name) -> Str {
        self.words.entry(n).or_insert_with(|| n.into()).clone()
    }
    /// A length or an argument that stands as text: what it says is kept beside it.
    fn text(&mut self, n: Name) -> Str {
        let t = self.str(n);
        if !n.starts_with('.') && !self.texts.contains_key(&t) {
            self.texts.insert(t.clone(), None);
            if let Some(x) = self.parsed(n) {
                self.texts.insert(t.clone(), Some(x));
            }
        }
        t
    }
    fn parsed(&mut self, t: &str) -> Option<Ex> {
        let x = self.s.reader.clone().try_clause(t)?;
        let e = ast::expr(&x);
        Some(self.checked(&e, &[]))
    }
    /// An expression rebuilt from a syntax tree is read by `sem` like any other,
    /// so a record built in it takes the constants of the fields it leaves out
    /// (`sem::make`, in `filled`); without this the field would stand for nothing.
    fn checked(&mut self, e: &Ep, vars: &[(Name, T)]) -> Ex {
        let errors = self.s.errs.len();
        {
            let mut f = Fun::new(self.s, self.cur);
            f.vars = vec![variables(vars)];
            f.clause = true;
            f.free = true;
            f.ex(e, &T::Nil);
        }
        self.s.errs.truncate(errors);
        self.expr(e)
    }
    fn some(&mut self, t: &T) -> Option<Ty> {
        (!t.is_nil()).then(|| self.ty(t))
    }
    fn ty(&mut self, t: &T) -> Ty {
        let word = |k: &str, n: &str| Tk::X(k.into(), n.into());
        Arc::new(match t {
            T::Nil | T::Any => Tk::Any,
            T::Int | T::Float => Tk::Lit,
            // A label changes no value: it is judged by the reader, and the conditions hold as without it.
            T::N(n, a, ..) if *n == "secret" && !a.is_empty() => return self.ty(&a[0]),
            T::N(n, a, d, x) => {
                let range = x.as_ref().and_then(|x| {
                    let (r, m) = x.range.as_ref()?;
                    let side = |c: &mut Self, i: usize| c.checked(&ast::expr(r.c[i].node().unwrap()), &[]);
                    let (lo, hi) = (side(self, 0), side(self, 2));
                    let bnd = x.bound.iter().map(|(k, v)| (self.str(k), self.some(v))).collect();
                    let op = self.str(r.c[1].node().unwrap().c[0].t());
                    Some(Arc::new(Rt { lo, op, hi, m: m.0 as usize, bnd }))
                });
                let own = d.and_then(|d| self.own.get(&d).filter(|_| self.s.d(d).name == *n).cloned());
                Tk::N(own.unwrap_or_else(|| self.str(n)), a.iter().map(|t| self.ty(t)).collect(), d.map(at), range)
            }
            T::Ref(m, t) => Tk::R(self.str(m), self.ty(t)),
            T::Slice(t) => Tk::S(self.ty(t)),
            T::Dyn(t) => Tk::D(self.ty(t)),
            T::Array(n, t) => Tk::A(self.text(n), self.ty(t)),
            T::Const(n) => Tk::C(self.text(n)),
            T::Gen(n) => Tk::G(self.str(n)),
            T::Tuple(p) => Tk::Tup(self.fields(p)),
            T::Case(_, n) => word("case", n),
            T::Mod(m) => word("mod", self.s.m(*m).name),
            T::Param(n) => word("type", n),
            T::Fn(_) => word("fn", ""),
            T::Ctor(_) => word("ctor", ""),
            T::Platform(di) => {
                // A platform value stands for a value of its inner type: the
                // type keeps the inner declaration, so the emitter can read
                // a board's fields.
                let nm = self.s.d(*di).name;
                let inner = Arc::new(Tk::N(self.str(nm), vec![], Some(at(*di)), None));
                Tk::N("platform".into(), vec![inner], Some(at(*di)), None)
            }
            _ => word("other", ""),
        })
    }
    fn fields(&mut self, p: &[(Name, T)]) -> Vec<(Str, Ty)> {
        p.iter().map(|(n, t)| (self.str(n), self.ty(t))).collect()
    }
    fn maybe(&mut self, e: Option<&Ep>) -> Option<Ex> {
        e.map(|e| self.expr(e))
    }
    fn exprs(&mut self, e: &[Ep]) -> Vec<Ex> {
        e.iter().map(|e| self.expr(e)).collect()
    }
    fn args(&mut self, a: &Arguments) -> Args {
        a.iter().map(|(n, e)| (n.map(|n| self.str(n)), self.expr(e))).collect()
    }
    fn expr(&mut self, e: &Ep) -> Ex {
        let mut ty = self.s.i(e).ty.clone();
        // An expression in a type was read with the type, so nothing is noted of it.
        if let (true, Form::As(_, t)) = (ty.is_nil(), &e.k) {
            ty = self.s.typ(t, self.m, &self.gens.clone(), None);
        }
        let ty = self.some(&ty);
        let k = match &e.k {
            Form::Lit(kind, t) => self.literal(kind, t),
            Form::Id(n) if self.s.i(e).ty == T::Const("function") => {
                // A constant that names a function keeps its name, so the call that gives
                // it can say which function it stands for; other function values stand
                // at their giving place alone.
                let constant = matches!(self.s.find(self.m, n), Some(crate::sem::Named::D(d)) if self.s.d(d).kind == "const");
                if constant { K::Id(self.str(n)) } else { K::Uninit }
            }
            Form::Id(n) => K::Id(self.str(n)),
            Form::Dot(n) => K::Dot(self.str(n)),
            Form::Uninit => K::Uninit,
            Form::OrElse(a, b) => K::Orelse(self.expr(a), self.expr(b)),
            Form::Arr(a) => K::Arr(self.exprs(a)),
            Form::Rep(a, b) => K::Rep(self.expr(a), self.expr(b)),
            Form::Quant(w, n, a, b) => {
                let names = n.iter().map(|n| self.str(n)).collect();
                K::Quant(*w == "forall", names, self.expr(a), self.expr(b))
            }
            Form::Sum(n, a, b) => K::Sum(self.str(n), self.expr(a), self.expr(b)),
            Form::Un(o, a) => K::Un(self.str(o), self.expr(a)),
            Form::As(a, t) => K::As(self.expr(a), t.text().into()),
            Form::Bin(o, a, b) => K::Bin(self.str(o), self.expr(a), self.expr(b)),
            Form::Lend(a, b, c) => K::Lend(self.expr(a), self.expr(b), self.expr(c)),
            Form::Try(a) => K::Try(self.expr(a)),
            Form::Rng(o, a, b) => K::Rng(self.str(o), self.expr(a), self.expr(b)),
            Form::Gen(a, g) => K::Gen(self.expr(a), g.iter().map(|z| self.generic(z)).collect()),
            Form::Idx(a, b) => K::Idx(self.expr(a), self.expr(b)),
            Form::Idxn(a, b) => K::Idxn(self.expr(a), self.exprs(b)),
            Form::Fld(a, n) => K::Fld(self.expr(a), self.str(n)),
            Form::Call(f, a) => self.call(e, f, a),
            Form::Fun(_) => K::Uninit,
        };
        Arc::new(E { k, l: e.l as i64, ty, steps: crate::base::ast::own_steps(e) })
    }
    fn literal(&mut self, kind: Name, t: Name) -> K {
        let (text, length) = match kind {
            "INT" => (decimal(t).into(), 0),
            "CHAR" => ((unquoted(t)[0] as u32).to_string().into(), 0),
            "STRING" => (self.str(t), unquoted(t).len() as i64),
            _ => (self.str(t), 0),
        };
        K::Lit(self.str(kind), text, length)
    }
    fn generic(&mut self, z: &Np) -> Option<Ty> {
        let t = self.s.argument(z, self.m, &self.gens.clone(), None);
        self.some(&t)
    }
    fn call(&mut self, e: &Ep, f: &Ep, a: &Arguments) -> K {
        let i = self.s.i(e).clone();
        let bound = i.bound.as_deref().cloned().unwrap_or_default();
        // A constructor call stands as written in the tree; `sem` has read it with the
        // constants of the fields it leaves out, and those arguments are the ones to read.
        let mut filled;
        let a = if let Some(f) = &i.filled {
            filled = f.clone();
            &filled
        } else {
            a
        };
        // A call that `sem` has not read (rebuilt from a syntax tree, above all
        // chances missed) still builds its record whole: a field it leaves out
        // stands at its constant, as `sem::make` would have written it.
        let mut ctor = i.ctor;
        let mut extra = vec![];
        if i.filled.is_none() {
            if ctor.is_none() {
                if let Form::Id(n) = &f.k {
                    if let Some(Named::D(d)) = self.s.find(self.m, n) {
                        if self.s.d(d).kind == "record" {
                            ctor = Some(d);
                        }
                    }
                }
            }
            if let Some(d) = ctor {
                let dd = self.s.d(d);
                if dd.kind == "record" {
                    let params: Vec<Name> = self.s.fields(d).iter().map(|p| p.0).collect();
                    let mut given: Vec<Name> = vec![];
                    let mut at = 0;
                    for (n, _) in a.iter() {
                        match n {
                            Some(n) => given.push(*n),
                            None => {
                                if let Some(p) = params.get(at) {
                                    given.push(*p);
                                }
                                at += 1;
                            }
                        }
                    }
                    for m in dd.node.all(&["member"]).filter(|m| !m.has("invariant")) {
                        let fname = m.names()[0];
                        if !given.contains(&fname) {
                            if let Some(v) = m.one("expr") {
                                extra.push((Some(self.str(fname)), self.expr(&ast::expr(v))));
                            }
                        }
                    }
                }
            }
        }
        let mut av = self.args(a);
        av.extend(extra);
        K::Call(Call {
            f: self.expr(f),
            a: av,
            fun: i.func.map(at),
            ctor: ctor.map(at),
            recv: self.maybe(i.receiver.as_ref()),
            drv: i.derived.map(|n| self.str(n)),
            failt: self.some(&i.error),
            never: i.never,
            b: bound.iter().map(|(n, t)| (self.str(n), self.ty(t))).collect(),
        })
    }
    fn bind(&mut self, b: &ast::Bind) -> Bd {
        match b {
            ast::Bind::Skip => Bd::Skip,
            ast::Bind::Name { n, .. } => Bd::V(self.str(n)),
            ast::Bind::Parts(p) => Bd::Tup(p.iter().map(|b| self.bind(&b.1)).collect()),
        }
    }
    fn end(&mut self, e: &ast::End) -> End {
        match e {
            ast::End::None => End::None,
            ast::End::Val(e) => End::Val(self.expr(e)),
            ast::End::Block(n, b) | ast::End::Arm(n, b) => End::Block(n.map(|n| self.str(n)), self.block(b)),
        }
    }
    fn block(&mut self, b: &Body) -> Blk {
        Arc::new(b.iter().map(|s| S { l: s.l as i64, check: s.check, k: self.statement(s) }).collect())
    }
    fn other(&mut self, b: &Option<Body>) -> Option<Blk> {
        b.as_ref().map(|b| self.block(b))
    }
    fn statement(&mut self, s: &Statement) -> Sk {
        match &s.k {
            Kind::Let { b, t, v, end } => {
                let t = t.as_ref().map_or(T::Nil, |t| self.s.typ(t, self.m, &self.gens.clone(), None));
                Sk::Let(self.bind(b), self.some(&t), self.maybe(v.as_ref()), self.end(end))
            }
            Kind::Assign { p, op, v, end } => {
                let overwrites = if self.s.overwrites.contains(&s.id) { "!" } else { "" };
                let op = format!("{op}{overwrites}").into();
                Sk::Assign(self.expr(p), op, self.expr(v), self.end(end))
            }
            Kind::Expr { e, end } => Sk::Expr(self.expr(e), self.end(end)),
            // What a function without code says of its arguments.
            Kind::Assert(e) if e.call().is_some() && self.s.i(e).ty.is_unit() => Sk::Expr(self.expr(e), End::None),
            Kind::Assert(e) => Sk::Assert(self.expr(e)),
            Kind::Defer { b, on_error } => Sk::Defer(self.block(b), *on_error),
            Kind::Block(b) => Sk::Block(self.block(b)),
            Kind::If { c, a, e, when: true, .. } => Sk::When(self.expr(c), self.block(a), self.other(e)),
            Kind::If { c, a, e, .. } => Sk::If(self.expr(c), self.block(a), self.other(e)),
            Kind::Match { e, arms, .. } => {
                let e = self.expr(e);
                let arm = |a: &ast::Arm| (a.pats.iter().map(|p| self.pattern(p)).collect(), self.block(&a.b));
                Sk::Match(e, arms.iter().map(arm).collect())
            }
            Kind::With { guards, b, e, .. } => Sk::With(self.args(guards), self.block(b), self.other(e)),
            Kind::Return { v, end, err, parts } => {
                let part = |p: &(Name, Ep)| (self.str(p.0), self.expr(&p.1));
                let parts = parts.as_ref().map(|p| p.iter().map(part).collect());
                Sk::Return(self.maybe(v.as_ref()), self.end(end), self.maybe(err.as_ref()), parts)
            }
            Kind::Loop(x) => Sk::Loop(self.looped(x)),
            Kind::Jump { word, label } => {
                let label = label.map(|n| self.str(n));
                if *word == "break" { Sk::Break(label) } else { Sk::Continue(label) }
            }
            // One run decides the values; where two differ, the block behind `else` runs instead.
            Kind::Repeated { b, e, .. } => {
                let other = e.as_ref().map(|e| self.block(&e.1));
                Sk::With(vec![], self.block(b), other)
            }
        }
    }
    fn pattern(&mut self, p: &ast::Pat) -> Pat {
        match p {
            ast::Pat::Skip | ast::Pat::Rest | ast::Pat::Unmet | ast::Pat::Unfit => Pat::Any,
            ast::Pat::Val(v) => Pat::Val(v.iter().filter_map(|x| self.parsed(&x.text())).collect()),
            ast::Pat::Case(n, parts) => {
                let part = |p: &(Option<Name>, ast::Bind)| (p.0.map(|n| self.str(n)), self.bind(&p.1));
                let parts = parts.iter().flatten().filter(|p| !matches!(p.1, ast::Bind::Skip)).map(part).collect();
                Pat::Case(self.str(n), parts)
            }
        }
    }
    fn looped(&mut self, x: &ast::Loop) -> Loop {
        Loop {
            kind: self.str(x.kind),
            label: x.label.map(|n| self.str(n)),
            cl: {
                let mut cl: Vec<_> = x.clauses.iter().map(|(k, c)| (self.str(k), self.expr(c))).collect();
                for e in x.left.iter().filter(|e| self.s.measures.contains(&e.id)).collect::<Vec<_>>() {
                    cl.push((self.str("left"), self.expr(e)));
                }
                cl
            },
            b: self.block(&x.b),
            e: self.other(&x.e),
            c: self.maybe(x.c.as_ref()),
            v: x.v.as_ref().map(|v| self.bind(v)),
            n: x.n.map(|n| self.str(n)),
            down: x.down,
            src: self.maybe(x.src.as_ref()),
            each: x.src.as_ref().and_then(|e| self.s.i(e).each.clone()).map(|t| self.ty(&t)),
            meets: match (&x.on, &x.lanes) {
                (Some(_), _) => Meets::Workers,
                (_, Some(_)) => Meets::Lanes,
                _ if starts(&x.b) => Meets::Jobs,
                _ => Meets::None,
            },
        }
    }
}

/// Do the statements, those of inner loops left out, start a job?
fn starts(b: &ast::Body) -> bool {
    let start = |e: &ast::Ep| {
        let mut r = false;
        e.visit(&mut |x| r |= matches!(&x.k, ast::K::Call(f, _) if matches!(&f.k, ast::K::Fld(_, n) if *n == "start_job")));
        r
    };
    b.iter().any(|s| {
        s.exprs().into_iter().any(start) || !matches!(s.k, ast::Sk::Loop(_)) && s.bodies().into_iter().any(starts)
    })
}

impl Convert<'_> {
    fn takes(&mut self, d: &crate::sem::Decl) -> Vec<Str> {
        let mut all = vec![];
        d.node.visit(&mut |x| {
            if x.n == "param" && x.all(&["path"]).next().is_some() {
                all.push(x.names()[0]);
            }
        });
        all.iter().map(|n| self.str(n)).collect()
    }
    fn declaration(&mut self, i: Di) -> Decl {
        let d = self.s.d(i);
        (self.m, self.cur, self.gens) = (d.m, i, d.gen_names());
        let mut o = Decl {
            kind: self.str(d.kind),
            m: d.m.0 as usize,
            name: self.str(d.name),
            owner: self.str(d.owner.unwrap_or("")),
            gens: d.gens.iter().map(|(g, b)| (self.str(g), b.iter().map(|n| self.str(n)).collect())).collect(),
            attrs: d.attrs.iter().map(|a| self.str(a)).collect(),
            from: crate::pass::sources(&d).iter().map(|f| self.str(f.split('.').next().unwrap())).collect(),
            takes: self.takes(&d),
            public: d.public,
            at: (self.str(d.at.0), d.at.1 as i64),
            line: d.node.l as i64,
            sig: None,
            cl: vec![],
            body: None,
            on: None,
            uses: d.uses.iter().map(|u| self.str(u.0)).collect(),
            imp: d.implements.map(at),
            waits: false,
            std: is_std(self.s.mod_name(&d)),
            fns: vec![],
            fields: vec![],
            field_at: vec![],
            cases: vec![],
            codes: vec![],
            open: None,
            inv: vec![],
            last: None,
            places: vec![],
            stated: None,
            ty: None,
            val: None,
        };
        match d.kind {
            "fn" => self.function(i, &mut o),
            "interface" => o.fns = d.parts.iter().map(|(n, f)| (self.str(n), at(*f))).collect(),
            "record" | "layout" | "union" => self.data(i, &mut o),
            "const" | "static" => self.constant(i, &mut o),
            "declare" => o.uses = vec![d.text().into()],
            _ => {}
        }
        o
    }
    fn function(&mut self, i: Di, o: &mut Decl) {
        let d = self.s.d(i);
        let uses = self.s.effects(i);
        if d.body.is_none() && !d.clauses.is_empty() && self.s.known(i).clauses.is_empty() {
            Fun::new(self.s, i).run();
        }
        let sig = self.s.signature(i);
        self.type_entry(i, &d.on);
        o.sig = Some((self.fields(&sig.params), self.ty(&sig.result), self.some(&sig.error)));
        let known = self.s.known(i).clone();
        o.cl = known.clauses.iter().map(|(k, c)| (self.str(k), self.expr(c))).collect();
        o.body = known.body.map(|b| self.block(&b));
        o.on = self.maybe(d.on.as_ref());
        let waits = ["wait", "ask", "allocate", "random", "clock", "machine"];
        o.waits = d.body.is_some() && uses.iter().any(|u| waits.contains(&u.0));
    }
    /// The values in the brackets of `on` get their types.
    fn type_entry(&mut self, i: Di, on: &Option<Ep>) {
        let Some((_, args)) = on.as_ref().and_then(|e| e.call()) else { return };
        let (params, errors) = (self.s.signature(i).params.clone(), self.s.errs.len());
        let mut f = Fun::new(self.s, i);
        f.vars = vec![variables(&params)];
        (f.free, f.clause) = (true, true);
        for (_, x) in args {
            let all = if let Form::Arr(a) = &x.k { &a[..] } else { std::slice::from_ref(x) };
            for y in all.iter().filter(|y| !matches!(y.k, Form::Dot(_))) {
                f.ex(y, &T::Nil);
            }
        }
        self.s.errs.truncate(errors);
    }
    fn data(&mut self, i: Di, o: &mut Decl) {
        let d = self.s.d(i);
        let fields = self.s.fields(i);
        o.fields = self.fields(&fields);
        if d.kind == "union" {
            o.cases = self.s.cases(i).iter().map(|(n, f)| (self.str(n), self.fields(f))).collect();
            o.codes = self.s.codes_of(i);
            if let Some(tnode) = d.node.one("type") {
                let t = self.s.typ(tnode, d.m, &[], None);
                o.ty = self.some(&t);
            }
            if d.node.one("type").is_some() {
                o.open = d.node.all(&["case"]).position(|c| c.one("expr").is_none());
            }
        }
        let errors = self.s.errs.len();
        for part in d.node.all(&["member", "place"]).filter(|p| p.c[0].is(&["invariant"])) {
            let x = ast::expr(part.c[1].node().unwrap());
            let mut f = Fun::new(self.s, i);
            f.vars = vec![variables(&fields)];
            f.clause = true;
            f.ex(&x, &boolean());
            o.inv.push(self.expr(&x));
        }
        self.s.errs.truncate(errors);
        if d.kind == "layout" {
            let places: Vec<_> = d.node.all(&["place"]).collect();
            o.places = fields
                .iter()
                .map(|(n, _)| {
                    let t = places.iter().filter(|p| p.names().first() == Some(n)).last()?.text();
                    let c = rx(r"at(0x[0-9A-Fa-f_]+|\d+)[;{]").cap(&t)?;
                    decimal(c.g(1)).parse().ok()
                })
                .collect();
            o.last = o.places.last().copied().flatten();
        }
        let size = format!(r"@size\((\d+)\)\s*(?:pub )?layout {}\b", d.name);
        o.stated = rx(&size).cap(&self.s.m(d.m).text).and_then(|c| c.g(1).parse().ok()).filter(|_| d.kind == "layout");
        if d.kind == "layout" {
            for (fname, _) in o.fields.iter().map(|x| (x.0.clone(), ())).collect::<Vec<_>>() {
                let place = d.node.all(&["place"]).filter(|pp| pp.names().first() == Some(&fname.as_ref()) && pp.one("type").is_some()).last();
                let mut at = None;
                if let Some(pp) = place {
                    if let Some(xn) = pp.one("expr") {
                        let errors = self.s.errs.len();
                        let x = ast::expr(xn);
                        let mut f = Fun::new(self.s, i);
                        f.vars = vec![variables(&fields)];
                        f.clause = true;
                        f.ex(&x, &T::Nil);
                        at = Some(self.expr(&x));
                        self.s.errs.truncate(errors);
                    }
                }
                o.field_at.push(at);
            }
        }
    }
    fn constant(&mut self, i: Di, o: &mut Decl) {
        let d = self.s.d(i);
        let Some(t) = d.node.one("type") else { return };
        let t = self.s.typ(t, d.m, &[], None);
        o.ty = self.some(&t);
        if let Some(x) = d.node.one("expr") {
            let (x, errors) = (ast::expr(x), self.s.errs.len());
            let mut f = Fun::new(self.s, i);
            f.vars = vec![vec![]];
            f.ex(&x, &t);
            self.s.errs.truncate(errors);
            o.val = Some(self.expr(&x));
        }
    }
    /// Functions that stand as values: the type of the function says what its caller may expect.
    fn function_values(&mut self, values: Vec<Value>, d: &mut [Decl]) -> Vec<FnValue> {
        let mut all = vec![];
        for (g, f, (file, line), l, m) in values {
            (d[at(g)].on, d[at(g)].body) = (None, None);
            all.push((at(g), at(f), (self.str(file), line as i64), l as i64, m.0 as usize));
        }
        all
    }
    fn implemented_constants(&mut self) -> Vec<(Str, Str, Ex, usize)> {
        let mut all = vec![];
        for i in self.s.impls.clone().iter() {
            for p in i.node.all(&["implement_part"]).flat_map(|p| p.list("const_item")) {
                let (saved, e) = (self.cur, ast::expr(p.the("expr")));
                if let Some(d) = self.s.find_d(i.m, i.target) {
                    self.cur = d;
                }
                let x = self.checked(&e, &[]);
                self.cur = saved;
                let m = self
                    .s
                    .m(i.m)
                    .d
                    .get(i.target)
                    .copied()
                    .or_else(|| self.s.core_d(i.target))
                    .map(|d| self.s.d(d).m.0 as usize)
                    .unwrap_or(self.s.core.0 as usize);
                all.push((self.str(i.target), self.str(p.names()[0]), x, m));
            }
        }
        all
    }
    /// The functions and the constants whose conditions are asked, in the order of the text.
    fn asked(&mut self, d: &[Decl]) -> (Vec<usize>, Vec<usize>) {
        // Every body is asked, of the library as of a program; a signature without a body has no conditions.
        let own = |i: &Di| self.s.d(*i).body.is_some();
        let order = crate::pass::functions(self.s).into_iter().filter(own).map(at).collect();
        let all = self.s.all_mods().flat_map(|m| self.s.m(m).all());
        let statics = all.map(|i| at(i)).filter(|i| d[*i].val.is_some()).collect();
        (order, statics)
    }
    fn module(&mut self, m: Mi) -> Mod {
        let own = self.s.m(m).clone();
        let mut names = HashMap::default();
        for n in own.uses.iter().map(|u| u.0).chain(own.order.iter().copied()) {
            let e = match self.s.find(m, n) {
                Some(Named::D(d)) => Ent::D(at(d)),
                Some(Named::M(m)) => Ent::M(m.0 as usize),
                None => continue,
            };
            names.insert(self.str(n), e);
        }
        let d = own.d.iter().map(|(n, d)| (self.str(n), at(*d))).collect();
        let steps = self.s.policy_number(m, "clause_effort").map(|e| e.saturating_mul(crate::vc::step::CLAUSE_STEPS));
        let whole = self.s.policy_number(m, "function_effort").map(|e| e.saturating_mul(crate::vc::step::CLAUSE_STEPS));
        let size = None;
        Mod { name: self.str(name(own.name)), d, names, std: own.is_std(), steps, size, whole }
    }
}

fn variables(all: &[(Name, T)]) -> Vec<(Name, Var)> {
    all.iter().map(|(n, t)| (*n, Var { t: t.clone(), change: Change::No, l: 0 })).collect()
}
