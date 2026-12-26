//! What a term is under chosen values, computed from its text alone: exact numbers, unknown functions as random ones.
//! It shares nothing with `eval`, which the search uses, and simplifies nothing.
use crate::base::rng::Rng;
use crate::vc::{big::Big, term::*};
use std::cell::{Cell, RefCell};
use crate::vc::fast::{HashMap, HashSet};
use std::rc::Rc;

pub const WIDTHS: [usize; 5] = [8, 16, 32, 64, 128];

type Call = (Rc<str>, Vec<Big>);

pub struct World {
    seed: u64,
    /// Where the values of the unknowns come from.
    pub pool: Rc<Vec<Big>>,
    pub set: HashMap<T, Big>,
    pub calls: HashMap<Call, Big>,
    /// Terms whose values a property is asked at too.
    pub places: Rc<Vec<T>>,
    memo: RefCell<HashMap<T, Big>>,
    /// How many terms may still be computed; the values mean nothing once it is 0.
    pub left: Cell<usize>,
}

/// The numbers around the ends of words, and a few small ones.
pub fn borders(rng: &mut Rng) -> Vec<Big> {
    let w = rng.of(&WIDTHS);
    let near = |p: Big| [p.sub(&Big::from(1)), p.clone(), p.add(&Big::from(1)), p.neg()];
    let mut v: Vec<Big> = [0, 1, -1, 2, 3, 7].map(Big::from).to_vec();
    v.extend(near(Big::pow2(w)));
    v.extend(near(Big::pow2(w - 1)));
    v.push(random(rng, w));
    v
}

/// A number of at most `w` bits.
pub fn random(rng: &mut Rng, w: usize) -> Big {
    let word = |rng: &mut Rng| Big::from((rng.next() >> 32) as i64);
    let all = (0..w.div_ceil(32)).fold(Big::from(0), |x, _| x.mul(&Big::pow2(32)).add(&word(rng)));
    all.divmod(&Big::pow2(w)).expect("a power of two").1
}

fn truth(b: bool) -> Big {
    Big::from(b as i64)
}

/// The operations of a word and the quotients, bit by bit and by their definition; the rest is unknown.
fn defined(f: &str, a: &[Big]) -> Option<Big> {
    let half = |x: &Big, i: usize| x.divmod(&Big::pow2(i)).expect("a power of two").0;
    let odd = |x: &Big| !x.divmod(&Big::from(2)).expect("2").1.is_zero();
    let of: fn(bool, bool) -> bool = match f {
        "mul!" => return Some(a[0].mul(&a[1])),
        "div!" => return a[0].divmod(&a[1]).map(|x| x.0),
        "mod!" => return a[0].divmod(&a[1]).map(|x| x.1),
        "bit!" => return Some(truth(odd(&half(&a[0], a[1].small()? as usize)))),
        "f:shr" if !a[0].is_neg() && !a[1].is_neg() => {
            return Some(a[1].small().filter(|k| *k < 5000).map_or(Big::from(0), |k| half(&a[0], k as usize)));
        }
        "f:and" => |x, y| x && y,
        "f:w|" => |x, y| x || y,
        "f:w^" => |x, y| x != y,
        _ => return None,
    };
    if a[0].is_neg() || a[1].is_neg() {
        return None;
    }
    let bits = 0..a[0].bits().max(a[1].bits());
    let set = bits.filter(|i| of(a[0].bit(*i), a[1].bit(*i)));
    Some(set.fold(Big::from(0), |r, i| r.add(&Big::pow2(i))))
}

impl World {
    pub fn new(seed: u64, pool: Rc<Vec<Big>>, places: Rc<Vec<T>>) -> World {
        World { seed, pool, set: HashMap::default(), calls: HashMap::default(), places, memo: RefCell::default(), left: Cell::new(usize::MAX) }
    }

    pub fn put(&mut self, t: T, v: Big) {
        let n = node(t);
        if let Op::App(f) = &n.op {
            let a = n.a.iter().map(|x| self.of(*x)).collect();
            self.calls.insert((f.clone(), a), v);
        } else {
            self.set.insert(t, v);
        }
        self.memo.borrow_mut().clear();
    }

    pub fn holds(&self, t: T) -> bool {
        !self.of(t).is_zero()
    }

    pub fn of(&self, t: T) -> Big {
        self.at(t, &mut vec![])
    }

    fn any(&self, sort: Sort, key: &impl std::hash::Hash) -> Big {
        use std::hash::Hasher;
        let mut h = std::hash::DefaultHasher::new();
        key.hash(&mut h);
        let r = Rng(self.seed ^ h.finish()).next() as usize;
        match sort {
            Sort::Int => self.pool[r % self.pool.len()].clone(),
            Sort::Bool => truth(r % 2 == 0),
            Sort::V => Big::from((r % 3) as i64),
        }
    }

    fn at(&self, t: T, env: &mut Vec<(T, Big)>) -> Big {
        let n = node(t);
        let closed = n.bound.is_empty();
        if let Some(v) = self.memo.borrow().get(&t).filter(|_| closed) {
            return v.clone();
        }
        if self.left.get() == 0 {
            return Big::from(0);
        }
        self.left.set(self.left.get() - 1);
        let v = self.compute(t, &n, env);
        if closed {
            self.memo.borrow_mut().insert(t, v.clone());
        }
        v
    }

    fn compute(&self, t: T, n: &Node, env: &mut Vec<(T, Big)>) -> Big {
        let mut arg = |i: usize| self.at(n.a[i], env);
        match &n.op {
            Op::Num(v) => v.clone(),
            Op::Tru(v) => truth(*v),
            Op::Const(name) => self.set.get(&t).cloned().unwrap_or_else(|| self.any(n.sort, name)),
            Op::Bound(_) => env.iter().rev().find(|e| e.0 == t).expect("a bound name").1.clone(),
            Op::Add => arg(0).add(&arg(1)),
            Op::Mul => arg(0).mul(&arg(1)),
            Op::Div => arg(0).divmod(&arg(1)).map_or(Big::from(0), |r| r.0),
            Op::Mod => arg(0).divmod(&arg(1)).map_or(Big::from(0), |r| r.1),
            Op::Le => truth(arg(0) <= arg(1)),
            Op::Eq => truth(arg(0) == arg(1)),
            Op::Not => truth(arg(0).is_zero()),
            Op::And => truth((0..n.a.len()).all(|i| !arg(i).is_zero())),
            Op::Or => truth((0..n.a.len()).any(|i| !arg(i).is_zero())),
            Op::Ite => {
                let i = if arg(0).is_zero() { 2 } else { 1 };
                arg(i)
            }
            Op::App(f) => {
                let a: Vec<Big> = (0..n.a.len()).map(arg).collect();
                self.call(f, a, n.sort)
            }
            Op::All(names) => truth(self.all(names, n.a[0], env)),
        }
    }

    fn call(&self, f: &Rc<str>, a: Vec<Big>, sort: Sort) -> Big {
        defined(f, &a).unwrap_or_else(|| {
            let key = (f.clone(), a);
            self.calls.get(&key).cloned().unwrap_or_else(|| self.any(sort, &key))
        })
    }

    /// The values that stand for all of a sort.
    pub fn domain(&self, sort: Sort) -> Vec<Big> {
        let mut v: Vec<Big> = match sort {
            Sort::Bool => vec![truth(false), truth(true)],
            Sort::V => (0..3).map(Big::from).collect(),
            Sort::Int => (-1..4).map(Big::from).collect(),
        };
        let more = self.places.iter().filter(|t| crate::vc::term::sort(**t) == sort).map(|t| self.of(*t));
        v.extend(more);
        v.sort();
        v.dedup();
        v
    }

    fn all(&self, names: &[T], body: T, env: &mut Vec<(T, Big)>) -> bool {
        let Some((x, rest)) = names.split_first() else {
            return !self.at(body, env).is_zero();
        };
        self.domain(sort(*x)).into_iter().all(|v| {
            env.push((*x, v));
            let r = self.all(rest, body, env);
            env.pop();
            r
        })
    }
}

/// How many terms one search computes.
const WORK: usize = 60_000;

/// A formula and the truth it has in a clause.
pub type Side = (T, bool);

/// A search for values under which no side of the clause holds. It climbs: one unknown after the other gets the value
/// that makes more sides false.
pub struct Falsifier<'a> {
    pub sides: &'a [Side],
    /// The unknowns of each side.
    free: Vec<Vec<T>>,
    pool: Rc<Vec<Big>>,
    places: Rc<Vec<T>>,
}

fn constants(t: T, seen: &mut HashSet<T>, o: &mut Vec<Big>) {
    if seen.insert(t) {
        o.extend(val(t));
        node(t).a.iter().for_each(|x| constants(*x, seen, o));
    }
}

impl<'a> Falsifier<'a> {
    pub fn new(sides: &'a [Side], places: Vec<T>, rng: &mut Rng) -> Falsifier<'a> {
        let (mut seen, mut known) = (HashSet::default(), vec![]);
        sides.iter().for_each(|s| constants(s.0, &mut seen, &mut known));
        known.truncate(24);
        let mut pool = borders(rng);
        pool.extend(known.iter().flat_map(|k| [-1, 0, 1].map(|d| k.add(&Big::from(d)))));
        pool.sort();
        pool.dedup();
        let free = sides.iter().map(|s| open(s.0)).collect();
        Falsifier { sides, free, pool: Rc::new(pool), places: Rc::new(places) }
    }

    fn standing(&self, w: &World) -> Vec<usize> {
        (0..self.sides.len()).filter(|i| w.holds(self.sides[*i].0) == self.sides[*i].1).collect()
    }

    /// The values for one unknown that are worth a try for this side.
    fn values(&self, w: &World, side: T, x: T, rng: &mut Rng) -> Vec<Big> {
        let mut o = vec![rng.of(&self.pool)];
        if sort(x) != Sort::Int {
            return (0..2).map(Big::from).collect();
        }
        let mut n = node(side);
        if n.op == Op::Not {
            n = node(n.a[0]);
        }
        if matches!(n.op, Op::Le | Op::Eq) && sort(n.a[0]) == Sort::Int {
            let (now, gap) = (w.of(x), w.of(n.a[0]).sub(&w.of(n.a[1])));
            for d in [-1, 0, 1] {
                let d = gap.add(&Big::from(d));
                o.extend([now.add(&d), now.sub(&d)]);
            }
            // products of such numbers would grow without end
            o.retain(|v| v.bits() <= 400);
        }
        o
    }

    fn climb(&self, w: &mut World, rng: &mut Rng, tries: usize) -> bool {
        let mut open = self.standing(w);
        for _ in 0..tries {
            let Some(&i) = open.get(rng.to(open.len().max(1))) else { return true };
            if self.free[i].is_empty() {
                return false;
            }
            let x = rng.of(&self.free[i]);
            let was = w.of(x);
            for v in self.values(w, self.sides[i].0, x, rng) {
                w.put(x, v);
                let now = self.standing(w);
                if now.len() < open.len() || now.len() == open.len() && rng.x(0.3) {
                    open = now;
                    break;
                }
                w.put(x, was.clone());
            }
        }
        open.is_empty()
    }

    /// Values that make every side false, as text.
    pub fn run(&self, rng: &mut Rng, starts: usize) -> Option<String> {
        let mut left = WORK;
        for _ in 0..starts {
            let mut w = World::new(rng.next(), self.pool.clone(), self.places.clone());
            w.left.set(left);
            let found = self.climb(&mut w, rng, 24);
            left = w.left.get();
            if left == 0 {
                return None;
            }
            if found {
                let mut all: Vec<T> = self.free.concat();
                all.sort();
                all.dedup();
                let text = |t: &T| format!("{} = {}", tshow(*t), w.of(*t).text());
                return Some(all.iter().map(text).collect::<Vec<_>>().join(", "));
            }
        }
        None
    }
}

/// The unknowns of a term that no property binds: names and calls of functions that nothing defines.
fn open(t: T) -> Vec<T> {
    let mut o = vec![];
    unknowns(t, &mut HashSet::default(), &mut o);
    let defined = |f: &str| matches!(f, "mul!" | "div!" | "mod!" | "bit!" | "f:and" | "f:w|" | "f:w^" | "f:shr");
    o.retain(|t| {
        let n = node(*t);
        n.bound.is_empty() && !matches!(&n.op, Op::App(f) if defined(f))
    });
    o
}
