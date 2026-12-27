//! Does a value of one type stand where another is expected? Type parameters are bound on the way.
use super::ty::*;
use super::{last_part, Sem};
use crate::base::rx::rx;

/// The rights that satisfy a wanted right.
fn grants(want: &str, got: &str) -> bool {
    match want {
        ".any" => matches!(got, ".read" | ".write" | ".read_write" | ".shared" | ".execute" | ".watched"),
        ".read" => matches!(got, ".read" | ".read_write" | ".shared" | ".execute" | ".watched"),
        ".write" => matches!(got, ".write" | ".read_write"),
        _ => false,
    }
}

fn is_digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// Forms of storing a value that change nothing about it.
const STORED: [&str; 6] = ["le", "be", "inverted", "cleared", "smooth", "flat"];

/// Types that are written through by their nature: a level in their arguments is exact,
/// whatever their methods are called.
const ALWAYS_WRITTEN: [&str; 20] = [
    "atomic",
    "locked",
    "spin_locked",
    "rw_locked",
    "own",
    "lent",
    "common",
    "channel",
    "question",
    "signed_question",
    "session",
    "link",
    "unwritten",
    "exposed",
    "List",
    "Map",
    "Ring",
    "Deque",
    "Queue",
    "monitor",
];

fn is_stored(t: &T) -> bool {
    STORED.contains(&t.n())
}
fn is_varying(t: &T) -> bool {
    matches!(t.n(), "smooth" | "flat")
}

fn constant_fits(want: &str, a: &T, b: &Bound) -> bool {
    if matches!(a, T::Gen(_)) || b.contains_key(want) {
        return true;
    }
    let s = a.to_string();
    if is_digits(want) && is_digits(&s) || want.starts_with('.') && s.starts_with('.') {
        return want == s || grants(want, &s);
    }
    let path = rx(r"[a-z_.]+");
    want == s || last_part(want) == last_part(&s) || !(path.full(want).is_some() && path.full(&s).is_some())
}

/// A borrow of public memory taken as one of labelled memory, where the callee could store.
fn raises(x: &T, y: &T, mode: &str) -> bool {
    let (x, y) = (x.core_element(), y.core_element());
    matches!(x.n(), "secret" | "labeled")
        && matches!(y, T::N(..))
        && !matches!(y.n(), "secret" | "labeled" | "unwritten")
        && (mode == "mut" || y.n() == "atomic")
}

/// Where a value stands, for its level: copied or read (`Cov`), a level may rise to the
/// level expected; written through (`Inv`) — behind `&mut` or `&out`, in an atomic, a lock,
/// a list or a map, in a slice that is written, in any argument of a type that can be
/// written through — it is exactly the same, for whoever writes there puts their level
/// into the place the caller holds. Where a function type stands, its parameters go the
/// other way round, which the places that compare function types say themselves.
#[derive(Clone, Copy, PartialEq)]
pub enum Var {
    Cov,
    Inv,
}

impl Sem {
    pub fn fits(&self, p: &T, a: &T) -> bool {
        self.unify(p, a, &mut Bound::new())
    }
    pub fn unify(&self, p: &T, a: &T, b: &mut Bound) -> bool {
        self.unify_v(p, a, b, Var::Cov)
    }
    pub fn unify_v(&self, p: &T, a: &T, b: &mut Bound, var: Var) -> bool {
        if p.is_nil() || a.is_nil() || p.is_any() || a.is_any() || *a == u("never") {
            return true;
        }
        if *p == T::Int && (a.is_literal() || a.is_number()) {
            return *a != T::Float;
        }
        if let Some(v) = self.stored.get(&self.owner_key(p)).filter(|_| p.n() != a.n()) {
            return self.unify_v(v, a, b, var);
        }
        if let Some(v) = self.stored.get(&self.owner_key(a)).filter(|_| p.n() != a.n() && !matches!(p, T::Gen(_))) {
            return self.unify_v(p, v, b, var);
        }
        if p.n() == "texel" {
            let q = self.subst(p, b);
            if q.n() == "texel" && q != *a {
                return a.is_number() || matches!(a.n(), "vec" | "texel");
            }
            return self.unify_named(&q, a, b, var);
        }
        self.unify_named(p, a, b, var)
    }
    fn unify_named(&self, p: &T, a: &T, b: &mut Bound, var: Var) -> bool {
        let scalar = a.is_literal()
            || matches!(a, T::Gen(_))
            || matches!(a, T::N(..))
                && !is_stored(a)
                && !matches!(a.n(), "vec" | "tile" | "secret");
        if matches!(p.n(), "vec" | "tile") && !p.args().is_empty() && scalar {
            return self.unify_v(p.arg(0), a, b, var);
        }
        if let T::Gen(g) = p {
            return self.bind_gen(g, a, b, var);
        }
        if a.is_literal() {
            return self.literal_fits(p, a, b, var);
        }
        if let T::Const(c) = p {
            return constant_fits(c, a, b);
        }
        if matches!(a, T::Gen(_)) {
            return false;
        }
        match (p, a) {
            (T::Ref(pm, x), T::Ref(am, y)) => self.unify_borrow((pm, x), (am, y), b, var),
            (T::Ref(..), _) => false,
            (T::Slice(x), T::Slice(y)) | (T::Dyn(x), T::Dyn(y)) => self.unify_v(x, y, b, var),
            (T::Slice(_) | T::Dyn(_), _) => false,
            (T::Array(n, x), T::Array(k, y)) => {
                if rx(r"^[A-Z]\w*$").is(n) {
                    b.entry(n).or_insert(T::Const(k));
                } else if is_digits(n) && is_digits(k) && n != k {
                    return false;
                }
                self.unify_v(x, y, b, var)
            }
            (T::Array(..), _) => false,
            (T::N("own", x, ..), T::N("own", ..)) if matches!(x.first(), Some(T::Dyn(_))) => true,
            (T::N(..), _) => self.unify_type(p, a, b, var),
            (T::Tuple(x), T::Tuple(y)) if x.len() == y.len() => {
                x.iter().zip(y.iter()).all(|((_, u), (_, v))| self.unify_v(u, v, b, var))
            }
            (T::Tuple(_), _) => matches!(a, T::Tuple(_)),
            _ => true,
        }
    }
    fn bind_gen(&self, g: &'static str, a: &T, b: &mut Bound, var: Var) -> bool {
        match b.get(g).cloned() {
            Some(t) if t.is_literal() => {
                b.insert(g, a.clone());
                true
            }
            // A parameter of the caller stands for one type, unknown here: it is no other.
            Some(T::Gen(own)) if !a.is_literal() => a.is_nil() || a.is_any() || *a == T::Gen(own),
            Some(t) => self.unify_v(&t, a, &mut Bound::new(), var),
            None => {
                b.insert(g, a.clone());
                true
            }
        }
    }
    fn literal_fits(&self, p: &T, a: &T, b: &mut Bound, var: Var) -> bool {
        if is_varying(p) {
            return self.unify_v(p.arg(0), a, b, var);
        }
        if *a == T::Float {
            return p.is_float();
        }
        p.is_number() || p.n() == "rounding" || p.n() == "secret" && self.unify_v(p.arg(0), a, b, var)
    }
    fn unify_borrow(
        &self,
        (pm, x): (&'static str, &T),
        (am, y): (&'static str, &T),
        b: &mut Bound,
        var: Var,
    ) -> bool {
        if pm != am && !(pm.is_empty() && am == "mut") {
            return false;
        }
        // Behind a borrow for writing the level is exactly the same; behind one for
        // reading what stands around it stands.
        let var = if matches!(pm, "mut" | "out") { Var::Inv } else { var };
        let (xn, yn) = (x.n(), y.n());
        if matches!(xn, "quiet" | "steady") && matches!(yn, "quiet" | "paused") && xn != yn {
            return pm.is_empty() || am == "mut" && xn == "quiet";
        }
        if xn == "exposed" {
            if !y.exposed() {
                return false;
            }
            return match (x.arg(0), y.arg(0)) {
                (T::Slice(x), T::Array(_, y)) => self.unify_v(x, y, b, var),
                (x, y) => self.unify_v(x, y, b, var),
            };
        }
        let generic = matches!(x, T::Gen(_));
        if yn == "exposed" || y.exposed() && xn != "lent" && !generic && !self.copying || raises(x, y, pm) {
            return false;
        }
        if let (T::Slice(x), T::Array(_, y)) = (x, y) {
            return self.unify_v(x, y, b, var);
        }
        if yn == "own" && xn != "own" && !generic {
            return !y.arg(0).is_ref() && self.unify_v(x, y.arg(0), b, var);
        }
        if yn == "common" && xn != "common" && !generic && y.arg(0).n() != "pages" {
            return self.unify_v(x, y.arg(0), b, var);
        }
        if yn == "lent" && xn != "lent" && !generic {
            return self.may_use_loan(pm, am, y)
                && self.unify_v(&borrow(pm, x.clone()), &borrow(am, y.arg(0).clone()), b, var);
        }
        matches!(x, T::Dyn(_)) || self.unify_v(x, y, b, var)
    }
    /// Lent memory stands for a borrow only as far as the loan leaves it to the lender.
    fn may_use_loan(&self, pm: &str, am: &str, y: &T) -> bool {
        let right = y.lent_for();
        if self.dispatching {
            return !(right == ".read" && pm == "mut");
        }
        if am == "mut" {
            return !(pm == "mut" && matches!(right, ".read" | ".write" | ".read_write" | ".execute"));
        }
        !matches!(right, ".write" | ".read_write")
    }
    /// The language names some of its types in two places; those of one name are one there.
    fn one_type(&self, x: super::ty::Di, y: super::ty::Di) -> bool {
        let of = |d| self.mod_name(&self.d(d));
        super::is_std(of(x)) && super::is_std(of(y))
    }
    fn unify_type(&self, p: &T, a: &T, b: &mut Bound, var: Var) -> bool {
        // Two declarations of one name are two types.
        let same = p.n() == a.n() && !matches!((p.decl(), a.decl()), (Some(x), Some(y)) if x != y && !self.one_type(x, y));
        if is_varying(p) && same {
            return self.unify_v(p.arg(0), a.arg(0), b, var);
        }
        if is_stored(p) {
            return self.unify_v(p.arg(0), a, b, var);
        }
        if is_stored(a) {
            return self.unify_v(p, a.arg(0), b, var);
        }
        if !matches!(a, T::N(..)) {
            return false;
        }
        if !same {
            if matches!(p.n(), "secret" | "labeled") && !p.args().is_empty() {
                // Behind a place that is written, public memory is not labelled memory.
                return var != Var::Inv && self.unify_v(p.arg(0), a, b, var);
            }
            if var == Var::Inv && a.n() == "secret" {
                return false;
            }
            return p.decl().is_some_and(|d| self.d(d).kind == "type");
        }
        if same && p.n() == "secret" {
            // Where a value is copied or read, a label rises: the level held may be at or
            // below the level expected, never above it. Where it is written through, the
            // levels are the same. A level that is a parameter stands for no level: where
            // a named level is expected, such a value is refused (binding decides the
            // other way round, below, where the parameter is the one expected).
            match (Self::level_const(p), Self::level_const(a)) {
                (Some(want), Some(have)) => {
                    let ok = match var {
                        Var::Cov => self.level_le(have, want),
                        Var::Inv => have == want,
                    };
                    if !ok {
                        return false;
                    }
                }
                (Some(_), None) if matches!(a.args().get(1), Some(T::Gen(_))) => return false,
                _ => {}
            }
        }
        for (i, (x, y)) in p.args().iter().zip(a.args()).enumerate() {
            if let (T::Const(c), T::Const(d)) = (x, y) {
                if p.n() == "lent" && i == 2 && c != d {
                    return false;
                }
            }
            // The level argument of a label is compared above, not for equality.
            let skipped = matches!(x, T::Const(_)) && !matches!(y, T::Const(_))
                || p.n() == "secret" && i == 1 && matches!(x, T::Const(_)) && matches!(y, T::Const(_));
            if skipped {
                continue;
            }
            // An argument of a type that can be written through stands exactly.
            let gen = p.decl().and_then(|d| self.d(d).gens.get(i).map(|g| g.0));
            let key = self.owner_key(p);
            let written = ALWAYS_WRITTEN.contains(&p.n())
                || self.writable.contains(&(key, ""))
                || gen.is_some_and(|g| self.writable.contains(&(key, g)));
            let child = if written { Var::Inv } else { var };
            if !self.unify_v(x, y, b, child) {
                return false;
            }
        }
        if p.n() == "secret" && p.args().len() == 2 && a.args().len() == 1 && matches!(p.arg(1), T::Gen(_)) {
            // `secret[T]` names the level `.secret` without writing it.
            return self.unify_v(p.arg(1), &constant(".secret"), b, var);
        }
        if p.n() == "own" && p.args().len() != a.args().len() && !p.args().is_empty() && !a.args().is_empty() {
            // An owner that names no heap has that of `memory`.
            let (more, less) = if p.args().len() > 1 { (p.arg(1), a) } else { (a.arg(1), p) };
            let of = if less.arg(0).n() == "common" { less.arg(0).arg(0) } else { less.arg(0) };
            let whole = matches!(of.n(), "pages" | "block" | "table" | "execution" | "Module");
            return match more {
                T::Gen(_) => std::ptr::eq(less, p) || self.unify_v(more, &u("heap"), b, var),
                t => whole || t.is_any() || t.to_string() == "heap",
            };
        }
        true
    }
}
