//! Types, and the questions about them that need no declaration.
use crate::base::ast::Ep;
use crate::base::name::{name, Name};
use crate::base::tree::Np;
use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

/// The number of a declaration.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Di(pub u32);
/// The number of a module.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Mi(pub u32);

pub type Bound = BTreeMap<Name, T>;
pub type Fields = Vec<(Name, T)>;

/// What a number type carries beside its name: its range, or the fields of a register that was read.
#[derive(Default)]
pub struct Extra {
    pub range: Option<(Np, Mi)>,
    pub bound: Bound,
    pub fields: Option<Bound>,
}

#[derive(Clone)]
pub enum T {
    /// No type at all.
    Nil,
    /// A type that is not known; it fits everywhere.
    Any,
    /// The type of a number literal.
    Int,
    Float,
    N(Name, Arc<[T]>, Option<Di>, Option<Arc<Extra>>),
    /// A borrow with its mode: "", "mut", "out".
    Ref(Name, Arc<T>),
    Slice(Arc<T>),
    Array(Name, Arc<T>),
    /// A constant that stands as an argument.
    Const(Name),
    Tuple(Arc<Fields>),
    Dyn(Arc<T>),
    /// A type parameter.
    Gen(Name),
    // What names denote that are no values.
    Fn(Di),
    Ctor(Di),
    /// A word of a clause such as `grid`.
    Word(Name),
    Mod(Mi),
    Platform(Di),
    Case(Di, Name),
    Param(Name),
    Entry(Di, Name),
    Method(Di, Ep, Arc<T>),
    /// A step of a session or an unfinished call: its name, receiver and type.
    Session(Name, Ep, Arc<T>),
    With(Arc<T>, Arc<[Np]>),
    /// The result and the error of another function.
    Outcome(Arc<T>, Arc<T>),
}

impl PartialEq for T {
    fn eq(&self, o: &T) -> bool {
        use T::*;
        match (self, o) {
            (Nil, Nil) | (Any, Any) | (Int, Int) | (Float, Float) => true,
            (N(a, x, d, _), N(b, y, e, _)) => a == b && d == e && x == y,
            (Ref(a, x), Ref(b, y)) | (Array(a, x), Array(b, y)) => a == b && x == y,
            (Slice(x), Slice(y)) | (Dyn(x), Dyn(y)) => x == y,
            (Const(a), Const(b)) | (Gen(a), Gen(b)) | (Param(a), Param(b)) | (Word(a), Word(b)) => a == b,
            (Tuple(a), Tuple(b)) => a == b,
            (Fn(a), Fn(b)) | (Ctor(a), Ctor(b)) | (Platform(a), Platform(b)) => a == b,
            (Mod(a), Mod(b)) => a == b,
            (Case(a, x), Case(b, y)) | (Entry(a, x), Entry(b, y)) => a == b && x == y,
            _ => false,
        }
    }
}

/// The borrow that a type holds, if any: nothing, one for reading, or one for writing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Hold {
    Nothing,
    Reads,
    Writes,
}

pub fn u(n: Name) -> T {
    T::N(n, Arc::new([]), None, None)
}
pub fn n_of(n: Name, mut args: Vec<T>, d: Option<Di>) -> T {
    if n == "own" && args.len() == 2 && matches!(args[1], T::Const("heap")) {
        // `own[T]` is short for `own[T, heap]`.
        args.pop();
    }
    T::N(n, args.into(), d, None)
}
pub fn borrow(mode: Name, t: T) -> T {
    T::Ref(mode, Arc::new(t))
}
pub fn slice(t: T) -> T {
    T::Slice(Arc::new(t))
}
pub fn array(n: Name, t: T) -> T {
    T::Array(n, Arc::new(t))
}
pub fn constant(s: &str) -> T {
    T::Const(name(s))
}
pub fn unit() -> T {
    u("unit")
}
pub fn boolean() -> T {
    u("bool")
}
pub fn usize_() -> T {
    u("usize")
}

impl fmt::Display for T {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            T::Nil => write!(f, "-"),
            T::Any => write!(f, "any"),
            T::Int => write!(f, "int"),
            T::Float => write!(f, "float"),
            T::N(n, a, ..) => {
                f.write_str(n)?;
                for (i, x) in a.iter().enumerate() {
                    write!(f, "{}{x}", if i == 0 { "[" } else { ", " })?;
                }
                f.write_str(if a.is_empty() { "" } else { "]" })
            }
            T::Ref(m, t) => write!(f, "&{m}{}{t}", if m.is_empty() { "" } else { " " }),
            T::Slice(t) => write!(f, "[]{t}"),
            T::Array(n, t) => write!(f, "[{n}]{t}"),
            T::Const(c) | T::Gen(c) | T::Param(c) | T::Word(c) | T::Session(c, ..) => f.write_str(c),
            T::Tuple(p) => {
                let parts: Vec<String> = p.iter().map(|(n, t)| format!("{n}: {t}")).collect();
                write!(f, "({})", parts.join(", "))
            }
            T::Dyn(t) => write!(f, "dyn {t}"),
            T::Fn(_) | T::Method(..) | T::Entry(..) => write!(f, "a function"),
            T::Ctor(_) | T::Case(..) => write!(f, "a type"),
            T::Mod(_) => write!(f, "a module"),
            T::Platform(_) => write!(f, "a platform"),
            T::With(t, _) => write!(f, "{t}"),
            T::Outcome(t, _) => write!(f, "{t}"),
        }
    }
}

pub fn is_int(n: Name) -> bool {
    if n == "usize" || n == "isize" {
        return true;
    }
    let least = match n.as_bytes().first() {
        Some(b'u') => 1,
        Some(b'i') => 2,
        _ => return false,
    };
    !n[1..].starts_with('0') && n[1..].parse().is_ok_and(|w: u32| (least..=128).contains(&w))
}
pub fn is_unsigned(n: Name) -> bool {
    is_int(n) && n.starts_with('u')
}
pub fn is_float(n: Name) -> bool {
    matches!(n, "f16" | "bf16" | "f32" | "f64" | "f8" | "f8_wide" | "flushed")
}
pub fn is_number(n: Name) -> bool {
    is_int(n) || is_float(n)
}
pub fn is_primitive(n: Name) -> bool {
    is_number(n) || matches!(n, "bool" | "unit" | "never" | "type")
}
/// Bits of a number type.
pub fn width(n: Name) -> u32 {
    if n == "usize" || n == "isize" { 64 } else { n[1..].parse().unwrap_or(0) }
}

impl T {
    pub fn is_nil(&self) -> bool {
        matches!(self, T::Nil)
    }
    pub fn is_any(&self) -> bool {
        matches!(self, T::Any)
    }
    pub fn is_literal(&self) -> bool {
        matches!(self, T::Int | T::Float)
    }
    /// The name of a named type, otherwise empty.
    pub fn n(&self) -> Name {
        match self {
            T::N(n, ..) => n,
            _ => "",
        }
    }
    pub fn args(&self) -> &[T] {
        match self {
            T::N(_, a, ..) => a,
            _ => &[],
        }
    }
    pub fn arg(&self, i: usize) -> &T {
        self.args().get(i).unwrap_or(&T::Nil)
    }
    pub fn decl(&self) -> Option<Di> {
        match self {
            T::N(_, _, d, _) => *d,
            _ => None,
        }
    }
    pub fn extra(&self) -> Option<&Arc<Extra>> {
        match self {
            T::N(_, _, _, x) => x.as_ref(),
            _ => None,
        }
    }
    pub fn is_ref(&self) -> bool {
        matches!(self, T::Ref(..))
    }
    /// The mode of a borrow, None for all else.
    pub fn mode(&self) -> Option<Name> {
        match self {
            T::Ref(m, _) => Some(m),
            _ => None,
        }
    }
    pub fn is_mut(&self) -> bool {
        self.mode() == Some("mut")
    }
    /// What stands behind all borrows.
    pub fn deref(&self) -> &T {
        match self {
            T::Ref(_, t) => t.deref(),
            t => t,
        }
    }
    /// The element of a slice or an array.
    pub fn element(&self) -> Option<&T> {
        match self {
            T::Slice(t) | T::Array(_, t) => Some(t),
            _ => None,
        }
    }
    pub fn is_int(&self) -> bool {
        is_int(self.n())
    }
    pub fn is_unsigned(&self) -> bool {
        is_unsigned(self.n())
    }
    pub fn is_float(&self) -> bool {
        is_float(self.n())
    }
    pub fn is_number(&self) -> bool {
        is_number(self.n())
    }
    pub fn is_unit(&self) -> bool {
        self.n() == "unit"
    }
    pub fn is_never(&self) -> bool {
        self.n() == "never"
    }
    /// The same named type with other arguments.
    pub fn with_args(&self, args: Vec<T>) -> T {
        match self {
            T::N(n, _, d, x) => T::N(n, args.into(), *d, x.clone()),
            t => t.clone(),
        }
    }
    /// Shared memory of processes or of the outside.
    pub fn exposed(&self) -> bool {
        self.n() == "exposed" || self.n() == "lent" && self.lent_for() == ".shared"
    }
    /// The purpose a page is lent for.
    pub fn lent_for(&self) -> Name {
        match self.arg(2) {
            T::Const(c) => c,
            _ => "",
        }
    }
    pub fn has_gen(&self) -> bool {
        match self {
            T::Gen(_) => true,
            T::N(_, a, ..) => a.iter().any(T::has_gen),
            T::Ref(_, t) | T::Slice(t) | T::Dyn(t) | T::Array(_, t) => t.has_gen(),
            T::Tuple(p) => p.iter().any(|x| x.1.has_gen()),
            _ => false,
        }
    }
    pub fn mentions(&self, g: Name) -> bool {
        match self {
            T::Gen(n) => *n == g,
            T::N(_, a, ..) => a.iter().any(|x| x.mentions(g)),
            T::Ref(_, t) | T::Slice(t) | T::Dyn(t) => t.mentions(g),
            T::Array(n, t) => *n == g || t.mentions(g),
            _ => false,
        }
    }
    /// The type with each type inside mapped; the outermost stays.
    pub fn map(&self, f: &mut dyn FnMut(&T) -> T) -> T {
        match self {
            T::N(n, a, d, x) => T::N(n, a.iter().map(&mut *f).collect(), *d, x.clone()),
            T::Ref(m, t) => borrow(m, f(t)),
            T::Slice(t) => slice(f(t)),
            T::Dyn(t) => T::Dyn(Arc::new(f(t))),
            T::Array(n, t) => array(n, f(t)),
            T::Tuple(p) => T::Tuple(Arc::new(p.iter().map(|(n, t)| (*n, f(t))).collect())),
            t => t.clone(),
        }
    }
    /// Type parameters become unknown types.
    pub fn open(&self) -> T {
        match self {
            T::Gen(_) => T::Any,
            T::Tuple(_) => self.clone(),
            _ => self.map(&mut |t| t.open()),
        }
    }
    /// The same for those that `known` does not bind.
    pub fn open_but(&self, known: &dyn Fn(Name) -> bool) -> T {
        match self {
            T::Gen(g) if known(g) => self.clone(),
            T::Gen(_) => T::Any,
            T::Tuple(_) => self.clone(),
            _ => self.map(&mut |t| t.open_but(known)),
        }
    }
    /// The type without the label `secret`.
    pub fn unlabelled(&self) -> T {
        match self {
            T::N("secret", a, ..) if !a.is_empty() => a[0].unlabelled(),
            T::N(..) | T::Dyn(_) => self.clone(),
            _ => self.map(&mut |t| t.unlabelled()),
        }
    }
    /// The innermost element behind slices, arrays and holders of memory.
    pub fn core_element(&self) -> &T {
        match self {
            T::Slice(t) | T::Array(_, t) => t.core_element(),
            T::N("own" | "lent" | "common", a, ..) if !a.is_empty() => a[0].core_element(),
            t => t,
        }
    }
}

/// The refusal that a mismatch of these two types has.
pub fn mismatch(want: &T, got: &T) -> Name {
    let (a, b) = (want.deref().n(), got.deref().n());
    if a == b && a == "key" {
        return "key-misuse";
    }
    if b == "exposed" && a != "exposed" || a != "lent" && got.deref().exposed() {
        return "shared-access";
    }
    if a == b && matches!(a, "slot" | "handle") {
        return "type-mismatch";
    }
    if a == b && a == "register" {
        return "register-access";
    }
    if b == "secret" && a != "secret" {
        return "flow-forbidden";
    }
    if a == "secret" && b == "secret" {
        // The same contents at another level: a flow to a lower level, not a plain mismatch.
        let (wa, ga) = (want.deref().args(), got.deref().args());
        if wa.first() == ga.first() && wa.get(1..) != ga.get(1..) {
            return "flow-forbidden";
        }
    }
    "type-mismatch"
}
