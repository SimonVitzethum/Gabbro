//! Flow fuzz: small random programs over secret and public inputs, written as Gabbro text for the
//! checker (`sem`, `bor`, `rules`) and run in the tiny interpreter below for four observers
//! (`.public`, `.secret`, `.hi`, and the incomparable `.other`): each pair of runs agrees on
//! everything at or below the observer's level and differs only above it, and what that
//! observer sees must not differ. Everything the outside sees is traced there: the public
//! result, branch, match and loop choices, indices, allocation sizes, the cost of divisions,
//! failures, sends on a public channel and what a freed container still holds. The interpreter
//! carries its own taint per value (public, released by a declared reveal, and the levels
//! `.secret`, `.hi`, `.other` with their joins) and shares no decision code with the checker;
//! templates for the level errors a review planted carry the taint the old checker claimed,
//! so a run that differs above an observer is a finding, printed shrunk to its smallest shape
//! the command here still finds. `vc` is not asked:
//! it reads `secret[T]` as `T`, so it cannot refuse a flow, only unrelated bounds.
//! Most statements are self-contained templates over the probe's parameters: safe ones use
//! `select`, a `@constant_time` call, wraps, secret containers, a declared reveal through
//! `judgeish` and erasure; risky ones let a secret steer a branch, a match, a loop bound or a
//! break, an index, a division, a failure, an allocation size, a public send, a lock, an `&out`, a
//! `defer`, a closure, a generic call, a copy through a container, or an equality or `same_bits`
//! over a composite that holds a label, expecting the checker to refuse them. What the outside
//! learns without a value is traced too: how many messages a loop sends, which lock a branch
//! takes, whether an allocation fails, how much of an array is written, how deep a recursion
//! goes, whether a wait times out, an early exit of a callee whose label is only inferred, a
//! compound shift, and a secret `else` value nested in an expression.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::bor;
use crate::pass::rules;
use crate::sem;
use std::collections::HashMap;
use std::sync::Arc;

pub(crate) const PREAMBLE: &str = r#"declare app: domain(level: .secret, memory: 1 << 20);
declare hi: level(above: .secret);
declare other: level(above: .secret);
declare friend: party(level: .secret);
declare anybody: party;
declare open_line: channel[u64] to anybody;
declare letters: channel[u64] to friend;
declare ask_friend: question[u64, u64] to friend;
declare verdict: reveal(from_level: .secret, by: judgeish, times: 1 << 40);

use std.list.List;

record GR[T: type] { pub x: T; }
fn fillhi(l: &mut List[secret[u64, .hi]], v: secret[u64, .hi]) else Failed { l.push(v) else fail Failed(); }
record R { pub s: secret[u64]; pub p: u64; }
record W { pub r: R; pub q: u64; }
union U { a(secret[u64]); b(u64); }

fn judgeish(x: secret[u64]) -> u64 {
    let b = verdict.open(x == 3) else return 0;
    if b { return 1; }
    return 0;
}

@constant_time fn ct_mix(a: u64, b: u64) -> u64 { return (a ^ b) +% 1; }
@constant_time fn ct_store(y: &mut u64, v: u64) { *y = v; }
fn idg[T: plain](v: T) -> T { return v; }
fn put_out_pub(y: &out u64, v: u64) { *y = v; }
fn put_out_sec(y: &out secret[u64], v: secret[u64]) { *y = v; }
fn idx_pub(xs: &[4]u64, i: usize) -> u64 { return xs[i]; }
fn setp(r: &mut R, v: u64) { r.p = v; }
type IncF = fn(v: u64) -> u64;
record Holder { pub f: IncF; }
fn fail_by(x: u64) -> u64 else Overflow { if x > 3 { fail Overflow(); } return x; }
fn early_pub(a: u64) -> u64 { if a > 3 { return 7; } return 0; }
fn depth_pub(n: u64) -> u64 { if n == 0 { return 0; } return depth_pub(n - 1) +% 1; }
fn ask_pub(x: u64) -> u64 uses ask ask_friend { let p = ask_friend.ask(x); return p.wait(until: time.seconds(1).from_now()) else 0; }
type IdS = fn(v: secret[u64]) -> secret[u64] uses label;
type Inc = fn(v: u64) -> u64;
fn apply_s[F: IdS](f: F, v: secret[u64]) -> secret[u64] { return f(v); }
fn apply_inc[F: Inc](f: F, v: u64) -> u64 { return f(v); }
static cell: locked[secret[u64]] = locked.new(0);
static pcell: locked[u64] = locked.new(0);

"#;

// ---------------- values and taint ----------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Taint {
    Pub = 0,
    Rel = 1,
    Sec = 2,
    Hi = 3,
    Other = 4,
    Top = 5,
}

fn join(a: Taint, b: Taint) -> Taint {
    use Taint::*;
    match (a, b) {
        (x, y) if x == y => x,
        (Pub, x) | (x, Pub) => x,
        (Rel, Pub) | (Pub, Rel) => Rel,
        (Rel, x) | (x, Rel) => x,
        (Sec, Hi) | (Hi, Sec) => Hi,
        (Top, _) | (_, Top) => Top,
        _ => Top,
    }
}

/// At or below `b` in the order of the observers: a declared reveal stands public.
fn le(a: Taint, b: Taint) -> bool {
    use Taint::*;
    match (a, b) {
        (Pub, _) | (Rel, _) => true,
        (Sec, Sec | Hi | Top) => true,
        (Hi, Hi | Top) => true,
        (Other, Other | Top) => true,
        (Top, Top) => true,
        _ => false,
    }
}

#[derive(Clone, Debug)]
enum Val {
    N(u64, Taint),
    B(bool, Taint),
    /// A record, array or list: the children carry their own taints.
    C(Vec<Val>),
    /// An optional: the child and the taint of its presence.
    O(Option<Box<Val>>, Taint),
}

fn taint_of(v: &Val) -> Taint {
    match v {
        Val::N(_, t) | Val::B(_, t) => *t,
        Val::C(xs) => xs.iter().fold(Taint::Pub, |a, x| join(a, taint_of(x))),
        Val::O(x, t) => x.as_ref().map_or(*t, |y| join(*t, taint_of(y))),
    }
}

fn eq_val(a: &Val, b: &Val) -> bool {
    match (a, b) {
        (Val::N(x, _), Val::N(y, _)) => x == y,
        (Val::B(x, _), Val::B(y, _)) => x == y,
        (Val::C(x), Val::C(y)) => x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| eq_val(p, q)),
        (Val::O(None, _), Val::O(None, _)) => true,
        (Val::O(Some(x), _), Val::O(Some(y), _)) => eq_val(x, y),
        _ => false,
    }
}

fn show_val(v: &Val) -> String {
    match v {
        Val::N(x, _) => x.to_string(),
        Val::B(x, _) => x.to_string(),
        Val::C(xs) => format!("[{}]", xs.iter().map(show_val).collect::<Vec<_>>().join(",")),
        Val::O(Some(x), _) => format!("some({})", show_val(x)),
        Val::O(None, _) => "none".into(),
    }
}

fn zeroed(v: &Val) -> Val {
    match v {
        Val::N(_, t) => Val::N(0, *t),
        Val::B(_, t) => Val::B(false, *t),
        Val::C(xs) => Val::C(xs.iter().map(zeroed).collect()),
        Val::O(Some(x), t) => Val::O(Some(Box::new(zeroed(x))), *t),
        Val::O(None, t) => Val::O(None, *t),
    }
}

fn sec(x: u64) -> Val {
    Val::N(x, Taint::Sec)
}
fn hiv(x: u64) -> Val {
    Val::N(x, Taint::Hi)
}
fn oth(x: u64) -> Val {
    Val::N(x, Taint::Other)
}
fn pubv(x: u64) -> Val {
    Val::N(x, Taint::Pub)
}
fn rec(s: u64, p: u64) -> Val {
    Val::C(vec![sec(s), pubv(p)])
}

/// The inputs of one run: `mask` bit k turns the inputs of the k-th level above `.public`
/// (`.secret`, `.hi`, `.other`) to their other values.
fn initial_env(mask: u8) -> HashMap<String, Val> {
    let second = mask & 1 != 0;
    let (sx, sy, sbig, si) = if second { (9, 7, 9, 3) } else { (2, 4, 300, 1) };
    let s0 = if second { 9 } else { 2 };
    let mut env = HashMap::new();
    let mut put = |n: &str, v: Val| {
        env.insert(n.to_string(), v);
    };
    put("sx", sec(sx));
    put("sy", sec(sy));
    put("sbig", sec(sbig));
    put("si", Val::N(si, Taint::Sec));
    put("sr0", rec(s0, 5));
    put("sr1", rec(2, 5));
    put("sw0", Val::C(vec![rec(s0, 5), pubv(1)]));
    put("sw1", Val::C(vec![rec(2, 5), pubv(1)]));
    let sa: Vec<Val> = if second { [9, 1, 7, 3] } else { [2, 4, 6, 8] }.iter().map(|x| sec(*x)).collect();
    put("sa", Val::C(sa));
    put("pa", Val::C([10, 20, 30, 40].iter().map(|x| pubv(*x)).collect()));
    put("px", pubv(10));
    put("pi", pubv(1));
    put("or0", Val::O(Some(Box::new(rec(s0, 5))), Taint::Pub));
    put("or1", Val::O(Some(Box::new(rec(2, 5))), Taint::Pub));
    put("os0", Val::O(Some(Box::new(sec(s0))), Taint::Pub));
    put("os1", Val::O(Some(Box::new(sec(2))), Taint::Pub));
    put("ra0", Val::C(vec![rec(s0, 5), rec(3, 6)]));
    put("ra1", Val::C(vec![rec(2, 5), rec(3, 6)]));
    put("uu0", Val::C(vec![sec(s0)]));
    put("uu1", Val::C(vec![sec(2)]));
    put("sb0", Val::C(vec![sec(if second { 9 } else { 2 }), sec(4)]));
    put("sb1", Val::C(vec![sec(2), sec(4)]));
    put("hx", hiv(if mask & 2 != 0 { 9 } else { 2 }));
    put("ox", oth(if mask & 4 != 0 { 9 } else { 2 }));
    put("sb", Val::B(true, Taint::Sec));
    put("acc", pubv(0));
    env
}

// ---------------- the interpreter ----------------

#[derive(Clone)]
struct Obs {
    kind: &'static str,
    text: String,
    taint: Taint,
}

struct Exec {
    env: HashMap<String, Val>,
    steps: [u64; 6],
    obs: Vec<Obs>,
    control: Vec<Taint>,
    stopped: bool,
    fail_taint: Taint,
    returned: Option<(u64, Taint)>,
    cell_sec: Val,
    cell_pub: Val,
    defers: Vec<(Vec<Stmt>, Vec<Taint>)>,
    touched: bool,
}

impl Exec {
    fn new(mask: u8) -> Exec {
        Exec {
            env: initial_env(mask),
            steps: [0; 6],
            obs: vec![],
            control: vec![],
            stopped: false,
            fail_taint: Taint::Pub,
            returned: None,
            cell_sec: sec(0),
            cell_pub: pubv(0),
            defers: vec![],
            touched: false,
        }
    }
    fn ctl(&self) -> Taint {
        self.control.iter().copied().fold(Taint::Pub, join)
    }
    fn tick(&mut self, involved: Taint) {
        let t = join(self.ctl(), involved);
        self.steps[t as usize] += 1;
    }
    fn extra(&mut self, n: u64, involved: Taint) {
        let t = join(self.ctl(), involved);
        self.steps[t as usize] += n;
    }
    fn touch(&mut self, t: Taint) {
        if !matches!(t, Taint::Pub | Taint::Rel) {
            self.touched = true;
        }
    }
    fn note(&mut self, kind: &'static str, text: String, taint: Taint) {
        let t = join(self.ctl(), taint);
        self.touch(t);
        self.obs.push(Obs { kind, text, taint: t });
    }
    fn get(&self, n: &str) -> Val {
        self.env.get(n).cloned().unwrap_or(pubv(0))
    }
    fn num(&self, n: &str) -> (u64, Taint) {
        match self.get(n) {
            Val::N(x, t) => (x, t),
            _ => (0, Taint::Pub),
        }
    }
    fn set(&mut self, n: &str, v: Val) {
        self.env.insert(n.to_string(), v);
    }
    fn acc_add(&mut self, v: Val) {
        let (a, ta) = self.num("acc");
        let t = taint_of(&v);
        let x = match &v {
            Val::N(x, _) => *x,
            Val::B(x, _) => u64::from(*x),
            _ => 0,
        };
        self.set("acc", Val::N(a.wrapping_add(x), join(ta, t)));
    }
    fn fail(&mut self, kind: &str, taint: Taint) {
        if self.stopped {
            return;
        }
        let t = join(self.ctl(), taint);
        self.note("failure", kind.to_string(), t);
        self.fail_taint = t;
        self.stopped = true;
        let defers = std::mem::take(&mut self.defers);
        if defers.is_empty() {
            return;
        }
        for (inner, ctl) in defers.iter().rev() {
            self.stopped = false;
            let saved = self.control.clone();
            self.control = ctl.clone();
            self.run_ops(inner);
            self.control = saved;
            self.stopped = false;
        }
        self.stopped = true;
    }
    fn run_ops(&mut self, ops: &[Stmt]) {
        for s in ops {
            if self.stopped {
                return;
            }
            self.exec(s);
        }
    }
    fn branch(&mut self, kind: &'static str, cond: &Val) -> bool {
        let (b, t) = match cond {
            Val::B(x, t) => (*x, *t),
            Val::N(x, t) => (*x != 0, *t),
            _ => (false, Taint::Pub),
        };
        self.note(kind, if b { "1".into() } else { "0".into() }, t);
        b
    }
    fn with_control(&mut self, t: Taint, f: &mut dyn FnMut(&mut Exec)) {
        self.control.push(t);
        f(self);
        self.control.pop();
    }
    fn exec(&mut self, s: &Stmt) {
        self.tick(Taint::Pub);
        match s {
            Stmt::SelSecret { id } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let c = Val::B(sx > sy, join(tx, ty));
                self.touch(c_taint(&c));
                let v = if sx > sy { sec(sx) } else { sec(sy) };
                let t = join(join(tx, ty), taint_of(&v));
                self.set(&format!("t{id}"), Val::N(match &v { Val::N(x, _) => *x, _ => 0 }, t));
            }
            Stmt::CtCall { id } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                self.touch(join(tx, ty));
                let r = Val::N((sx ^ sy).wrapping_add(1), join(tx, ty));
                self.set(&format!("t{id}"), r.clone());
                let (v, tv) = match &r { Val::N(x, t) => (*x, *t), _ => (0, Taint::Pub) };
                self.set(&format!("t{id}"), Val::N(sy, tv));
                let _ = v;
            }
            Stmt::WrapMin { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let v = sx.min(7);
                self.set(&format!("t{id}"), Val::N(v, tx));
            }
            Stmt::RevealSafe => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let b = Val::B(sx == 3, Taint::Rel);
                self.note("reveal", format!("{}", sx == 3), Taint::Rel);
                let mut out = 0u64;
                self.with_control(b_taint(&b), &mut |e| {
                    e.tick(Taint::Pub);
                    if sx == 3 {
                        out = 1;
                    }
                });
                self.acc_add(Val::N(out, Taint::Rel));
            }
            Stmt::RevealDirect { id } => {
                let (sx, _) = self.num("sx");
                let b = Val::B(sx == 3, Taint::Sec);
                self.note("reveal", format!("{}", sx == 3), Taint::Sec);
                let take = self.branch("branch", &b);
                let _ = id;
                if take {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::RecordStore { id } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let (px, tpx) = self.num("px");
                self.touch(join(tx, ty));
                let r = Val::C(vec![Val::N(sy, ty), Val::N(px, tpx)]);
                self.set(&format!("r{id}"), r);
                let _ = sx;
            }
            Stmt::SecretArrayLoop { id } => {
                let sa = self.get("sa");
                let mut accv = sec(0);
                let mut n = 0u64;
                if let Val::C(xs) = &sa {
                    for x in xs {
                        n += 1;
                        self.tick(Taint::Pub);
                        let (a, ta) = match &accv { Val::N(v, t) => (*v, *t), _ => (0, Taint::Pub) };
                        let (x, tx) = match x { Val::N(v, t) => (*v, *t), _ => (0, Taint::Pub) };
                        self.touch(tx);
                        accv = Val::N(a ^ x, join(ta, tx));
                    }
                }
                self.note("loop", n.to_string(), Taint::Pub);
                self.set(&format!("t{id}"), accv);
                let _ = tx0(self);
            }
            Stmt::SecretList { id, public_elem } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                self.touch(join(tx, ty));
                self.note("alloc", "4".into(), Taint::Pub);
                let elems = if *public_elem { vec![pubv(3)] } else { vec![Val::N(sx, tx), Val::N(sy, ty)] };
                self.set(&format!("l{id}"), Val::C(elems.clone()));
                self.freed(&elems, !*public_elem);
            }
            Stmt::OptMatch { id } => {
                let o = self.get("os0");
                let arm = match &o {
                    Val::O(Some(v), t) => {
                        self.note("match", "some".into(), *t);
                        let (x, tv) = match &**v { Val::N(a, b) => (*a, *b), _ => (0, Taint::Pub) };
                        self.touch(tv);
                        let (sx, tx) = self.num("sx");
                        self.set(&format!("t{id}"), Val::N(x.wrapping_add(sx), join(tv, tx)));
                        "some"
                    }
                    Val::O(None, t) => {
                        self.note("match", "none".into(), *t);
                        "none"
                    }
                    _ => "none",
                };
                let _ = arm;
            }
            Stmt::LockSecret { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.cell_sec = Val::N(sx, tx);
                self.set(&format!("t{id}"), self.cell_sec.clone());
                let _ = id;
            }
            Stmt::LockPublic { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.cell_pub = Val::N(sx, tx);
                self.note("lock-write", sx.to_string(), tx);
                self.acc_add(self.cell_pub.clone());
                let _ = id;
            }
            Stmt::OutSecret { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("t{id}"), Val::N(sx, tx));
            }
            Stmt::OutPublic { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("y{id}"), Val::N(sx, tx));
                self.acc_add(Val::N(sx, tx));
            }
            Stmt::MutRecField { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("r{id}"), Val::C(vec![sec(0), Val::N(sx, tx)]));
                self.acc_add(Val::N(sx, tx));
            }
            Stmt::CtMutPublic { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("y{id}"), Val::N(sx, tx));
                self.acc_add(Val::N(sx, tx));
            }
            Stmt::StoredClosure { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("h{id}"), Val::C(vec![pubv(1u64.wrapping_add(sx))]));
                self.acc_add(Val::N(1u64.wrapping_add(sx), tx));
            }
            Stmt::ListRecField { id } => {
                let r = self.get("sr0");
                self.set(&format!("l{id}"), Val::C(vec![r.clone()]));
                let f = match &r { Val::C(xs) if !xs.is_empty() => xs[0].clone(), _ => pubv(0) };
                self.touch(taint_of(&f));
                self.acc_add(f);
                self.freed(&[r], true);
            }
            Stmt::MinReceiver => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.acc_add(Val::N(sx.min(7), tx));
            }
            Stmt::ShiftSecret => {
                let (px, tpx) = self.num("px");
                let (si, tsi) = self.num("si");
                self.touch(tsi);
                let v = px.wrapping_shl((si % 64) as u32);
                self.acc_add(Val::N(v, join(tpx, tsi)));
            }
            Stmt::SliceSame => {
                let u = self.get("sb0");
                let v = self.get("sb1");
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let c = Val::B(eq_val(&u, &v), t);
                if self.branch("branch", &c) {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::ClosureSecret { id } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                self.touch(join(tx, ty));
                self.set(&format!("t{id}"), Val::N(sy ^ sx, join(tx, ty)));
            }
            Stmt::ClosureLeak { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("v{id}"), Val::N(1u64.wrapping_add(sx), tx));
                self.acc_add(Val::N(1u64.wrapping_add(sx), tx));
            }
            Stmt::EraseSecret { id } => {
                let v = self.get("sx");
                self.touch(taint_of(&v));
                self.note("freed", show_val(&zeroed(&v)), taint_of(&v));
                self.set(&format!("t{id}"), zeroed(&v));
            }
            Stmt::GenericSecret { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("t{id}"), Val::N(sx, tx));
                let r = self.get("sr0");
                self.set(&format!("r{id}"), r);
            }
            Stmt::GenericLeak { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("t{id}"), Val::N(sx, tx));
                self.acc_add(Val::N(sx, tx));
            }
            Stmt::AskPublic => {
                let (px, tpx) = self.num("px");
                self.note("ask", px.to_string(), tpx);
                self.acc_add(pubv(42));
            }
            Stmt::AskSecret { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.note("ask", sx.to_string(), tx);
                let _ = id;
                self.acc_add(pubv(42));
            }
            Stmt::SendPublic { id } => {
                let (px, tpx) = self.num("px");
                self.note("send", (px + *id as u64).to_string(), tpx);
            }
            Stmt::SendSecret => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.note("send", sx.to_string(), tx);
            }
            Stmt::SendRecField => {
                let r = self.get("sr0");
                let f = match &r { Val::C(xs) if !xs.is_empty() => xs[0].clone(), _ => pubv(0) };
                self.touch(taint_of(&f));
                self.note("send", show_val(&f), taint_of(&f));
            }
            Stmt::LoopPublicBreak { id } => {
                let (sx, tx) = self.num("sx");
                let mut n = 0u64;
                let mut accv = sec(0);
                for i in 0..9u64 {
                    self.tick(Taint::Pub);
                    if i == 2 {
                        self.note("branch", "break".into(), Taint::Pub);
                        break;
                    }
                    n += 1;
                    self.touch(tx);
                    if let Val::N(a, ta) = accv {
                        accv = Val::N(a ^ sx, join(ta, tx));
                    }
                }
                self.note("loop", n.to_string(), Taint::Pub);
                self.set(&format!("t{id}"), accv);
            }
            Stmt::EqBranch { a, b, kind } => {
                let u = self.get(a);
                let v = self.get(b);
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let e = eq_val(&u, &v);
                let c = Val::B(e, t);
                let take = self.branch(kind, &c);
                if take {
                    self.with_control(t, &mut |e2| {
                        e2.tick(Taint::Pub);
                        e2.acc_add(pubv(1));
                    });
                }
            }
            Stmt::EqSelect { a, b } => {
                let u = self.get(a);
                let v = self.get(b);
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let picked = if eq_val(&u, &v) { 1u64 } else { 0 };
                self.acc_add(Val::N(picked, t));
            }
            Stmt::EqIndex { a, b, id } => {
                let u = self.get(a);
                let v = self.get(b);
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let i = if eq_val(&u, &v) { 1u64 } else { 0 };
                self.set(&format!("i{id}"), Val::N(i, t));
                self.index_acc(i, t);
            }
            Stmt::EqDiv { a, b, id } => {
                let u = self.get(a);
                let v = self.get(b);
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let d = if eq_val(&u, &v) { 2u64 } else { 9 };
                self.set(&format!("d{id}"), Val::N(d, t));
                self.div_acc(d, t);
            }
            Stmt::SameBits { a, b } => {
                let u = self.get(a);
                let v = self.get(b);
                let t = join(taint_of(&u), taint_of(&v));
                self.touch(t);
                let c = Val::B(eq_val(&u, &v), t);
                if self.branch("branch", &c) {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::BranchSecret => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let c = Val::B(sx > sy, join(tx, ty));
                if self.branch("branch", &c) {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::BranchAndSecret => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let c = Val::B(sx > sy && sy > 1, join(tx, ty));
                if self.branch("branch", &c) {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::MatchSecret => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let arm = if sx == 2 { "2" } else { "_" };
                self.note("match", arm.into(), tx);
                if sx == 2 {
                    self.acc_add(pubv(1));
                }
            }
            Stmt::IndexSecret => {
                let (_, t) = self.num("si");
                let (i, _) = self.num("si");
                self.index_acc(i % 4, t);
            }
            Stmt::IndexHelper => {
                let (i, t) = self.num("si");
                self.index_acc(i % 4, t);
            }
            Stmt::DivSecret { oper } => {
                let (sx, tx) = self.num("sx");
                let (px, _) = self.num("px");
                if *oper == '%' {
                    self.touch(tx);
                    self.extra(1 + (sx % 3), tx);
                    self.note("divcost", format!("{}", 1 + (sx % 3)), tx);
                    self.acc_add(Val::N(px % sx.max(1), tx));
                } else {
                    self.touch(tx);
                    self.extra(1 + (sx % 3), tx);
                    self.note("divcost", format!("{}", 1 + (sx % 3)), tx);
                    self.acc_add(Val::N(px / sx.max(1), tx));
                }
            }
            Stmt::LoopBoundSecret { id } => {
                let (si, t) = self.num("si");
                self.touch(t);
                let mut n = 0u64;
                self.with_control(t, &mut |e| {
                    for _ in 0..si.min(16) {
                        e.tick(Taint::Pub);
                        n += 1;
                    }
                });
                self.note("loop", n.to_string(), t);
                self.acc_add(Val::N(n, t));
                let _ = id;
            }
            Stmt::WhileSecret { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let mut k = sx;
                let mut n = 0u64;
                loop {
                    let c = k > 3;
                    self.note("branch", if c { "1".into() } else { "0".into() }, tx);
                    if !c || n >= 9 {
                        break;
                    }
                    self.with_control(tx, &mut |e| {
                        e.tick(Taint::Pub);
                        e.acc_add(pubv(1));
                    });
                    k -= 1;
                    n += 1;
                }
                self.note("loop", n.to_string(), tx);
                let _ = id;
            }
            Stmt::LoopBreakSecret => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let t = join(tx, ty);
                let mut n = 0u64;
                for _ in 0..9u64 {
                    self.tick(Taint::Pub);
                    let c = Val::B(sx > sy, t);
                    if self.branch("branch", &c) {
                        break;
                    }
                    n += 1;
                    self.acc_add(pubv(1));
                }
                self.note("loop", n.to_string(), t);
            }
            Stmt::EarlyReturnSecret => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let c = Val::B(sx > sy, join(tx, ty));
                if self.branch("branch", &c) {
                    self.returned = Some((7, join(tx, ty)));
                    self.stopped = true;
                }
            }
            Stmt::TrySecret => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                if sx > 3 {
                    self.fail("Overflow", tx);
                } else {
                    self.set("tz", Val::N(sx, tx));
                }
            }
            Stmt::ConvertSecret => {
                let (sb, t) = self.num("sbig");
                self.touch(t);
                self.note("convert", sb.to_string(), t);
                if sb > 255 {
                    self.fail("Overflow", t);
                } else {
                    self.acc_add(Val::N(sb % 256, t));
                }
            }
            Stmt::AllocSecret { id } => {
                let (si, t) = self.num("si");
                self.touch(t);
                self.note("alloc", si.to_string(), t);
                self.freed(&[pubv(0)], false);
                let _ = id;
            }
            Stmt::AllocListSecret { id } => {
                let (si, t) = self.num("si");
                self.touch(t);
                self.note("alloc", si.to_string(), t);
                self.set(&format!("l{id}"), Val::C(vec![pubv(10)]));
                self.freed(&[pubv(10)], false);
            }
            Stmt::ContainerPublic { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let elems = vec![Val::N(sx, tx)];
                self.set(&format!("l{id}"), Val::C(elems.clone()));
                self.acc_add(Val::N(sx, tx));
                self.freed(&elems, false);
            }
            Stmt::FreeSelected { id } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let t = join(tx, ty);
                self.touch(t);
                let v = if sx > sy { 7u64 } else { 3 };
                let elems = vec![Val::N(v, t)];
                self.set(&format!("l{id}"), Val::C(elems.clone()));
                self.freed(&elems, false);
            }
            Stmt::ArrayPublic { id } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                self.set(&format!("a{id}"), Val::C(vec![Val::N(sx, tx), pubv(1)]));
                self.acc_add(Val::N(sx, tx));
            }
            Stmt::FieldPublic => {
                let r = self.get("sr0");
                let f = match &r { Val::C(xs) if !xs.is_empty() => xs[0].clone(), _ => pubv(0) };
                self.touch(taint_of(&f));
                self.acc_add(f);
            }
            Stmt::DeferElseSecret { inner } => {
                self.defers.push((inner.clone(), self.control.clone()));
            }
            Stmt::DeferBranch { inner } => {
                self.run_ops(inner);
            }
            Stmt::SendCount => {
                let (si, t) = self.num("si");
                let (px, tpx) = self.num("px");
                for _ in 0..si.min(16) {
                    self.note("send", px.to_string(), tpx);
                    self.tick(t);
                }
                let _ = t;
            }
            Stmt::LockOrder { .. } => {
                let (sx, tx) = self.num("sx");
                let (sy, ty) = self.num("sy");
                let t = join(tx, ty);
                self.note("lock", if sx > sy { "cell".into() } else { "pcell".into() }, t);
                self.tick(t);
            }
            Stmt::AllocFail { .. } => {
                let (si, t) = self.num("si");
                self.touch(t);
                self.note("alloc", si.to_string(), t);
                if si > 2 {
                    self.note("alloc-fail", "fail".into(), t);
                    self.acc_add(pubv(7));
                    self.stopped = true;
                }
            }
            Stmt::WrittenSecret { .. } => {
                let (sx, tx) = self.num("sx");
                let mut n = 0u64;
                for _ in 0..4u64 {
                    if sx > 3 {
                        break;
                    }
                    n += 1;
                }
                self.note("written", n.to_string(), tx);
                self.acc_add(pubv(n));
            }
            Stmt::RecursionDepth => {
                let (si, t) = self.num("si");
                self.touch(t);
                self.note("depth", si.to_string(), t);
                self.extra(si, t);
                self.acc_add(Val::N(si, t));
            }
            Stmt::WaitDeadlineSecret { .. } => {
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                let timeout = sx > 3;
                self.note("wait", if timeout { "timeout".into() } else { "ok".into() }, tx);
                self.acc_add(pubv(if timeout { 7 } else { 42 }));
            }
            Stmt::EarlyHelper => {
                let (sx, tx) = self.num("sx");
                let c = Val::B(sx > 3, tx);
                if self.branch("branch", &c) {
                    self.acc_add(pubv(7));
                }
            }
            Stmt::CompoundShift => {
                let (si, t) = self.num("si");
                let (acc, ta) = self.num("acc");
                self.touch(t);
                self.note("index", si.to_string(), t);
                self.set("acc", Val::N(acc.wrapping_shl((si % 64) as u32), join(ta, t)));
            }
            Stmt::NestedElse => {
                let (sx, tx) = self.num("sx");
                let (px, _) = self.num("px");
                self.touch(tx);
                if px > 3 {
                    self.note("else", sx.to_string(), tx);
                    self.acc_add(Val::N(sx, tx));
                } else {
                    self.acc_add(pubv(px));
                }
            }
            Stmt::TriggerFail => {
                let (px, tpx) = self.num("px");
                if px > 3 {
                    self.fail("Overflow", tpx);
                }
            }
            // The level templates: the value is computed honestly, the taint is the one the
            // unchecked level claimed (`.secret`), so a difference above `.secret` shows.
            Stmt::LevelMutRise { id } | Stmt::LevelMutArray { id } | Stmt::LevelRecordRise { id } | Stmt::LevelNestedRise { id } => {
                let (hx, _) = self.num("hx");
                self.touch(Taint::Sec);
                self.note("send", hx.to_string(), Taint::Sec);
                self.set(&format!("t{id}"), Val::N(hx, Taint::Sec));
            }
            Stmt::LevelMinJoin { id } => {
                let (sy, _) = self.num("sy");
                let (hx, _) = self.num("hx");
                self.touch(Taint::Sec);
                self.note("send", sy.min(hx).to_string(), Taint::Sec);
                self.set(&format!("t{id}"), Val::N(sy.min(hx), Taint::Sec));
            }
            Stmt::LevelCompoundShift { id } => {
                let (hx, _) = self.num("hx");
                self.touch(Taint::Sec);
                let v = 1u64.wrapping_shl((hx % 64) as u32);
                self.note("send", v.to_string(), Taint::Sec);
                self.set(&format!("t{id}"), Val::N(v, Taint::Sec));
            }
            Stmt::LevelSelectJoin { id } => {
                let (hx, _) = self.num("hx");
                self.touch(Taint::Sec);
                self.note("send", hx.to_string(), Taint::Sec);
                self.set(&format!("t{id}"), Val::N(hx, Taint::Sec));
            }
            Stmt::LevelListRise { id } => {
                let (hx, _) = self.num("hx");
                self.touch(Taint::Sec);
                self.note("send", hx.to_string(), Taint::Sec);
                self.set(&format!("t{id}"), Val::N(hx, Taint::Sec));
            }
            Stmt::LevelMatchHi { id } => {
                let (hx, _) = self.num("hx");
                let (sx, tx) = self.num("sx");
                self.touch(tx);
                if hx == 2 {
                    self.note("send", sx.to_string(), tx);
                }
                let _ = id;
            }
        }
    }
    fn index_acc(&mut self, i: u64, t: Taint) {
        self.touch(t);
        self.note("index", i.to_string(), t);
        let pa = self.get("pa");
        let v = match &pa {
            Val::C(xs) => xs.get(i as usize).cloned().unwrap_or(pubv(0)),
            _ => pubv(0),
        };
        self.acc_add(v);
    }
    fn div_acc(&mut self, d: u64, t: Taint) {
        self.touch(t);
        self.extra(1 + (d % 3), t);
        self.note("divcost", format!("{}", 1 + (d % 3)), t);
        let (px, _) = self.num("px");
        self.acc_add(Val::N(px / d.max(1), t));
    }
    fn freed(&mut self, elems: &[Val], labelled: bool) {
        let shown: Vec<Val> = if labelled { elems.iter().map(zeroed).collect() } else { elems.to_vec() };
        let t = elems.iter().fold(Taint::Pub, |a, x| join(a, taint_of(x)));
        self.touch(t);
        self.note("freed", show_val(&Val::C(shown)), t);
    }
}

fn c_taint(v: &Val) -> Taint {
    taint_of(v)
}
fn b_taint(v: &Val) -> Taint {
    taint_of(v)
}
fn tx0(_e: &Exec) -> Taint {
    Taint::Pub
}

#[derive(Clone, Debug)]
enum Stmt {
    SelSecret { id: usize },
    CtCall { id: usize },
    WrapMin { id: usize },
    RevealSafe,
    RevealDirect { id: usize },
    RecordStore { id: usize },
    SecretArrayLoop { id: usize },
    SecretList { id: usize, public_elem: bool },
    OptMatch { id: usize },
    LockSecret { id: usize },
    LockPublic { id: usize },
    OutSecret { id: usize },
    OutPublic { id: usize },
    MutRecField { id: usize },
    CtMutPublic { id: usize },
    StoredClosure { id: usize },
    ListRecField { id: usize },
    SliceSame,
    ShiftSecret,
    MinReceiver,
    ClosureSecret { id: usize },
    ClosureLeak { id: usize },
    EraseSecret { id: usize },
    GenericSecret { id: usize },
    GenericLeak { id: usize },
    AskPublic,
    AskSecret { id: usize },
    SendPublic { id: usize },
    SendSecret,
    SendRecField,
    LoopPublicBreak { id: usize },
    EqBranch { a: &'static str, b: &'static str, kind: &'static str },
    EqSelect { a: &'static str, b: &'static str },
    EqIndex { a: &'static str, b: &'static str, id: usize },
    EqDiv { a: &'static str, b: &'static str, id: usize },
    SameBits { a: &'static str, b: &'static str },
    BranchSecret,
    BranchAndSecret,
    MatchSecret,
    IndexSecret,
    IndexHelper,
    DivSecret { oper: char },
    LoopBoundSecret { id: usize },
    WhileSecret { id: usize },
    LoopBreakSecret,
    EarlyReturnSecret,
    TrySecret,
    ConvertSecret,
    AllocSecret { id: usize },
    AllocListSecret { id: usize },
    ContainerPublic { id: usize },
    FreeSelected { id: usize },
    ArrayPublic { id: usize },
    FieldPublic,
    DeferElseSecret { inner: Vec<Stmt> },
    DeferBranch { inner: Vec<Stmt> },
    SendCount,
    LockOrder { id: usize },
    AllocFail { id: usize },
    WrittenSecret { id: usize },
    RecursionDepth,
    WaitDeadlineSecret { id: usize },
    EarlyHelper,
    CompoundShift,
    NestedElse,
    TriggerFail,
    LevelMutRise { id: usize },
    LevelMinJoin { id: usize },
    LevelCompoundShift { id: usize },
    LevelMutArray { id: usize },
    LevelSelectJoin { id: usize },
    LevelListRise { id: usize },
    LevelRecordRise { id: usize },
    LevelNestedRise { id: usize },
    LevelMatchHi { id: usize },
}

fn run_one(ops: &[Stmt], mask: u8) -> (Exec, String, Taint) {
    let mut e = Exec::new(mask);
    e.run_ops(ops);
    if let Some((x, t)) = e.returned {
        (e, format!("return {x}"), t)
    } else if e.stopped && e.returned.is_none() {
        let t = e.fail_taint;
        (e, "fail".into(), t)
    } else {
        let (acc, t) = e.num("acc");
        (e, format!("return {acc}"), t)
    }
}

/// The observer `.public`, `.secret`, `.hi` and `.other` in turn: two runs that agree at or
/// below the observer differ only above it, and what the observer sees must agree — an
/// observation at or below the observer, a secret one (timing is seen by all), or the plain
/// result, which every caller sees.
fn compare(ops: &[Stmt]) -> Option<String> {
    use Taint::*;
    // (observer, inputs turned that stand above it)
    for (obs, mask) in [(Pub, 0b111u8), (Sec, 0b110), (Hi, 0b100), (Other, 0b011)] {
        if let Some(s) = compare_obs(ops, obs, mask) {
            return Some(format!("{s} (observer {obs:?})"));
        }
    }
    None
}

fn compare_obs(ops: &[Stmt], obs: Taint, mask: u8) -> Option<String> {
    use Taint::*;
    let (a, ra, ta) = run_one(ops, 0);
    let (b, rb, tb) = run_one(ops, mask);
    let seen = |t: Taint| le(t, obs) || t == Sec;
    for i in 0..a.obs.len().max(b.obs.len()) {
        match (a.obs.get(i), b.obs.get(i)) {
            (Some(x), Some(y)) => {
                if x.kind != y.kind || x.text != y.text {
                    let both = join(x.taint, y.taint);
                    if both == Rel || !seen(both) {
                        continue;
                    }
                    return Some(format!("{} {} / {} ({:?})", x.kind, x.text, y.text, both));
                }
            }
            (Some(x), None) | (None, Some(x)) => {
                if x.taint == Rel || !seen(x.taint) {
                    continue;
                }
                return Some(format!("{} trace length ({}): {}", x.kind, i, x.text));
            }
            _ => {}
        }
    }
    if a.steps[0] != b.steps[0] {
        return Some(format!("public steps {} / {}", a.steps[0], b.steps[0]));
    }
    if a.steps[2] != b.steps[2] {
        return Some(format!("secret steps {} / {}", a.steps[2], b.steps[2]));
    }
    if ra != rb {
        if join(ta, tb) == Rel {
            return None;
        }
        return Some(format!("result {ra} / {rb} ({:?})", join(ta, tb)));
    }
    None
}

fn touched(ops: &[Stmt]) -> bool {
    let (e, _, _) = run_one(ops, 0);
    e.touched
}

// ---------------- generation ----------------

#[derive(Clone)]
pub(crate) struct Prog {
    ops: Vec<Stmt>,
}

fn safe_stmt(rng: &mut Rng, id: usize) -> Stmt {
    match rng.to(18) {
        0 => Stmt::SelSecret { id },
        1 => Stmt::CtCall { id },
        2 => Stmt::WrapMin { id },
        3 => Stmt::RevealSafe,
        4 => Stmt::RecordStore { id },
        5 => Stmt::SecretArrayLoop { id },
        6 => Stmt::SecretList { id, public_elem: false },
        7 => Stmt::OptMatch { id },
        8 => Stmt::LockSecret { id },
        9 => Stmt::OutSecret { id },
        10 => Stmt::ClosureSecret { id },
        11 => Stmt::EraseSecret { id },
        12 => Stmt::GenericSecret { id },
        13 => Stmt::AskPublic,
        14 => Stmt::SendPublic { id },
        15 => Stmt::LoopPublicBreak { id },
        16 => Stmt::SecretList { id, public_elem: true },
        _ => Stmt::SelSecret { id },
    }
}

fn risky_stmt(rng: &mut Rng, id: usize) -> Stmt {
    match rng.to(59) {
        0 => Stmt::EqBranch { a: "sr0", b: "sr1", kind: "branch" },
        1 => Stmt::EqSelect { a: "sr0", b: "sr1" },
        2 => Stmt::EqBranch { a: "or0", b: "or1", kind: "branch" },
        3 => Stmt::EqBranch { a: "os0", b: "os1", kind: "branch" },
        4 => Stmt::EqBranch { a: "sw0", b: "sw1", kind: "branch" },
        5 => Stmt::EqBranch { a: "ra0", b: "ra1", kind: "branch" },
        6 => Stmt::EqBranch { a: "uu0", b: "uu1", kind: "branch" },
        7 => Stmt::SameBits { a: "sr0", b: "sr1" },
        8 => Stmt::SameBits { a: "ra0", b: "ra1" },
        9 => Stmt::SameBits { a: "os0", b: "os1" },
        10 => Stmt::BranchSecret,
        11 => Stmt::BranchAndSecret,
        12 => Stmt::MatchSecret,
        13 => Stmt::IndexSecret,
        14 => Stmt::IndexHelper,
        15 => Stmt::DivSecret { oper: '/' },
        16 => Stmt::DivSecret { oper: '%' },
        17 => Stmt::LoopBoundSecret { id },
        18 => Stmt::WhileSecret { id },
        19 => Stmt::LoopBreakSecret,
        20 => Stmt::EarlyReturnSecret,
        21 => Stmt::TrySecret,
        22 => Stmt::ConvertSecret,
        23 => Stmt::AllocSecret { id },
        24 => Stmt::AllocListSecret { id },
        25 => Stmt::SendSecret,
        26 => Stmt::SendRecField,
        27 => Stmt::RevealDirect { id },
        28 => Stmt::AskSecret { id },
        29 => Stmt::LockPublic { id },
        30 => Stmt::OutPublic { id },
        31 => Stmt::ClosureLeak { id },
        32 => Stmt::GenericLeak { id },
        33 => Stmt::FieldPublic,
        34 => Stmt::MutRecField { id },
        35 => Stmt::CtMutPublic { id },
        36 => Stmt::StoredClosure { id },
        37 => Stmt::ListRecField { id },
        38 => Stmt::SliceSame,
        39 => Stmt::ShiftSecret,
        40 => Stmt::MinReceiver,
        41 => Stmt::SendCount,
        42 => Stmt::LockOrder { id },
        43 => Stmt::AllocFail { id },
        44 => Stmt::WrittenSecret { id },
        45 => Stmt::RecursionDepth,
        46 => Stmt::WaitDeadlineSecret { id },
        47 => Stmt::EarlyHelper,
        48 => Stmt::CompoundShift,
        49 => Stmt::LevelMutRise { id },
        50 => Stmt::LevelMinJoin { id },
        51 => Stmt::LevelCompoundShift { id },
        52 => Stmt::LevelMutArray { id },
        53 => Stmt::LevelSelectJoin { id },
        54 => Stmt::LevelListRise { id },
        55 => Stmt::LevelRecordRise { id },
        56 => Stmt::LevelNestedRise { id },
        57 => Stmt::LevelMatchHi { id },
        _ => Stmt::NestedElse,
    }
}

fn risky_extra(rng: &mut Rng, id: usize) -> Option<Stmt> {
    // A small pool of compound risky statements, drawn only sometimes.
    match rng.to(10) {
        0 => Some(Stmt::EqIndex { a: "sr0", b: "sr1", id }),
        1 => Some(Stmt::EqDiv { a: "sr0", b: "sr1", id }),
        2 => Some(Stmt::ContainerPublic { id }),
        3 => Some(Stmt::FreeSelected { id }),
        4 => Some(Stmt::ArrayPublic { id }),
        5 => Some(Stmt::DeferElseSecret { inner: vec![Stmt::SendSecret] }),
        6 => Some(Stmt::SameBits { a: "sx", b: "sy" }),
        _ => None,
    }
}

pub(crate) fn gen_program(seed: u64) -> Prog {
    let mut rng = Rng(seed);
    let risky = rng.to(100) < 46;
    let mut ops = vec![];
    let mut id = 0usize;
    let fillers = 1 + rng.to(3);
    for _ in 0..fillers {
        id += 1;
        ops.push(safe_stmt(&mut rng, id));
    }
    if risky {
        id += 1;
        if rng.to(4) == 0 {
            match risky_extra(&mut rng, id) {
                Some(s) => ops.push(s),
                None => ops.push(risky_stmt(&mut rng, id)),
            }
        } else {
            ops.push(risky_stmt(&mut rng, id));
        }
        // `defer else` needs its trigger in the same template; the DeferBranch form
        // stands alone.
        if rng.to(6) == 0 {
            ops.push(Stmt::DeferBranch { inner: vec![Stmt::BranchSecret] });
        }
    } else if rng.to(5) == 0 {
        ops.push(Stmt::DeferElseSecret { inner: vec![Stmt::SendSecret] });
        ops.push(Stmt::TriggerFail);
    }
    Prog { ops }
}

fn constructs(p: &Prog) -> std::collections::BTreeSet<&'static str> {
    fn one(s: &Stmt, out: &mut std::collections::BTreeSet<&'static str>) {
        match s {
            Stmt::SelSecret { .. } => {
                out.insert("select");
            }
            Stmt::CtCall { .. } | Stmt::WrapMin { .. } => {
                out.insert("constant-time-call");
            }
            Stmt::RevealSafe | Stmt::RevealDirect { .. } => {
                out.insert("reveal");
            }
            Stmt::RecordStore { .. } | Stmt::FieldPublic => {
                out.insert("record-field");
            }
            Stmt::SecretArrayLoop { .. } | Stmt::LoopPublicBreak { .. } => {
                out.insert("loop");
            }
            Stmt::SecretList { .. } | Stmt::ContainerPublic { .. } | Stmt::ArrayPublic { .. } | Stmt::ListRecField { .. } => {
                out.insert("container-copy");
            }
            Stmt::OptMatch { .. } => {
                out.insert("optional-match");
            }
            Stmt::LockSecret { .. } | Stmt::LockPublic { .. } => {
                out.insert("lock");
            }
            Stmt::OutSecret { .. } | Stmt::OutPublic { .. } | Stmt::MutRecField { .. } | Stmt::CtMutPublic { .. } => {
                out.insert("out-param");
            }
            Stmt::ClosureSecret { .. } | Stmt::ClosureLeak { .. } | Stmt::StoredClosure { .. } => {
                out.insert("closure");
            }
            Stmt::EraseSecret { .. } | Stmt::FreeSelected { .. } => {
                out.insert("erase-free");
            }
            Stmt::GenericSecret { .. } | Stmt::GenericLeak { .. } => {
                out.insert("generic-call");
            }
            Stmt::AskPublic | Stmt::AskSecret { .. } => {
                out.insert("message-ask");
            }
            Stmt::SendPublic { .. } | Stmt::SendSecret | Stmt::SendRecField => {
                out.insert("message-send");
            }
            Stmt::EqBranch { a, .. } | Stmt::EqSelect { a, .. } | Stmt::EqIndex { a, .. } | Stmt::EqDiv { a, .. } => {
                match *a {
                    "sr0" => {
                        out.insert("eq-record");
                    }
                    "or0" | "os0" => {
                        out.insert("eq-optional");
                    }
                    "sw0" => {
                        out.insert("eq-nested");
                    }
                    "ra0" => {
                        out.insert("eq-array-record");
                    }
                    "uu0" => {
                        out.insert("eq-union");
                    }
                    _ => {}
                }
            }
            Stmt::ShiftSecret => {
                out.insert("shift-amount");
            }
            Stmt::MinReceiver => {
                out.insert("method-receiver");
            }
            Stmt::SameBits { .. } | Stmt::SliceSame => {
                out.insert("same-bits");
            }
            Stmt::BranchSecret | Stmt::BranchAndSecret => {
                out.insert("branch");
            }
            Stmt::MatchSecret => {
                out.insert("match");
            }
            Stmt::IndexSecret | Stmt::IndexHelper => {
                out.insert("index");
            }
            Stmt::DivSecret { .. } => {
                out.insert("division");
                out.insert("cost");
            }
            Stmt::LoopBoundSecret { .. } | Stmt::WhileSecret { .. } => {
                out.insert("loop-bound");
            }
            Stmt::LoopBreakSecret => {
                out.insert("loop-break");
            }
            Stmt::EarlyReturnSecret => {
                out.insert("early-return");
            }
            Stmt::TrySecret | Stmt::ConvertSecret => {
                out.insert("try-failure");
            }
            Stmt::AllocSecret { .. } | Stmt::AllocListSecret { .. } => {
                out.insert("alloc-size");
            }
            Stmt::DeferElseSecret { inner } | Stmt::DeferBranch { inner } => {
                out.insert("defer");
                for x in inner {
                    one(x, out);
                }
            }
            Stmt::SendCount => {
                out.insert("send-count");
            }
            Stmt::LockOrder { .. } => {
                out.insert("lock-order");
            }
            Stmt::AllocFail { .. } => {
                out.insert("alloc-size");
                out.insert("failure");
            }
            Stmt::WrittenSecret { .. } => {
                out.insert("written");
                out.insert("loop-break");
            }
            Stmt::RecursionDepth => {
                out.insert("recursion-depth");
            }
            Stmt::WaitDeadlineSecret { .. } => {
                out.insert("wait-outcome");
            }
            Stmt::EarlyHelper => {
                out.insert("early-exit-helper");
            }
            Stmt::CompoundShift => {
                out.insert("shift-amount");
            }
            Stmt::NestedElse => {
                out.insert("else-value");
            }
            Stmt::TriggerFail => {}
            Stmt::LevelMutRise { .. }
            | Stmt::LevelMinJoin { .. }
            | Stmt::LevelCompoundShift { .. }
            | Stmt::LevelMutArray { .. }
            | Stmt::LevelSelectJoin { .. }
            | Stmt::LevelListRise { .. }
            | Stmt::LevelRecordRise { .. }
            | Stmt::LevelNestedRise { .. }
            | Stmt::LevelMatchHi { .. } => {
                out.insert("level");
            }
        }
    }
    let mut out = std::collections::BTreeSet::new();
    for s in &p.ops {
        one(s, &mut out);
    }
    out
}

const CONSTRUCTS: [&str; 37] = [
    "select",
    "constant-time-call",
    "reveal",
    "record-field",
    "loop",
    "loop-bound",
    "loop-break",
    "container-copy",
    "optional-match",
    "lock",
    "out-param",
    "closure",
    "erase-free",
    "generic-call",
    "message-ask",
    "message-send",
    "eq-record",
    "eq-optional",
    "eq-nested",
    "eq-array-record",
    "eq-union",
    "same-bits",
    "branch",
    "match",
    "index",
    "division",
    "shift-amount",
    "method-receiver",
    "send-count",
    "lock-order",
    "failure",
    "written",
    "recursion-depth",
    "wait-outcome",
    "early-exit-helper",
    "else-value",
    "level",
];

// ---------------- rendering ----------------

fn ind(n: usize) -> String {
    "    ".repeat(n)
}

fn render_stmt(s: &Stmt, out: &mut Vec<String>, d: usize) {
    let p = ind(d);
    match s {
        Stmt::SelSecret { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = select(sx > sy, sx, sy);"));
        }
        Stmt::CtCall { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = ct_mix(sx, sy);"));
            out.push(format!("{p}ct_store(&mut t{id}, sy);"));
        }
        Stmt::WrapMin { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = wrap::[u64](sx);"));
            out.push(format!("{p}let u{id}: secret[u64] = t{id}.min(7);"));
        }
        Stmt::RevealSafe => {
            out.push(format!("{p}acc += judgeish(sx);"));
        }
        Stmt::RevealDirect { id } => {
            out.push(format!("{p}let b{id} = verdict.open(sx == 3) else return 0;"));
            out.push(format!("{p}if b{id} {{ acc += 1; }}"));
        }
        Stmt::RecordStore { id } => {
            out.push(format!("{p}let mut r{id} = R(s: sx, p: px);"));
            out.push(format!("{p}r{id}.s = sy;"));
            out.push(format!("{p}let t{id}: secret[u64] = r{id}.s ^ sx;"));
        }
        Stmt::SecretArrayLoop { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = 0;"));
            out.push(format!("{p}for x{id} in sa {{ t{id} ^= x{id}; }}"));
        }
        Stmt::SecretList { id, public_elem } => {
            let ty = if *public_elem { "u64" } else { "secret[u64]" };
            let v1 = if *public_elem { "3".to_string() } else { "sx".to_string() };
            out.push(format!("{p}let mut l{id}: List[{ty}] = List.create(4) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}l{id}.push({v1}) else fail Failed();"));
            if !public_elem {
                out.push(format!("{p}l{id}.push(sy) else fail Failed();"));
                out.push(format!("{p}let t{id}: secret[u64] = l{id}.items()[0];"));
            }
        }
        Stmt::OptMatch { id } => {
            out.push(format!("{p}match os0 {{"));
            out.push(format!("{}.some(v{id}) => {{ let t{id}: secret[u64] = v{id} +% sx; }}", ind(d + 1)));
            out.push(format!("{}.none => {{ }}", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Stmt::LockSecret { id } => {
            out.push(format!("{p}with g{id} = cell.lock() {{ *g{id} = sx; }}"));
            out.push(format!("{p}let mut t{id}: secret[u64] = 0;"));
            out.push(format!("{p}with h{id} = cell.lock() {{ t{id} = *h{id}; }}"));
        }
        Stmt::LockPublic { id } => {
            out.push(format!("{p}with g{id} = pcell.lock() {{ *g{id} = sx; }}"));
            out.push(format!("{p}with h{id} = pcell.lock() {{ acc += *h{id}; }}"));
        }
        Stmt::OutSecret { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = 0;"));
            out.push(format!("{p}put_out_sec(&out t{id}, sx);"));
        }
        Stmt::OutPublic { id } => {
            out.push(format!("{p}let mut y{id}: u64 = 0;"));
            out.push(format!("{p}put_out_pub(&out y{id}, sx);"));
            out.push(format!("{p}acc += y{id};"));
        }
        Stmt::MutRecField { id } => {
            out.push(format!("{p}let mut r{id} = R(s: 0, p: 0);"));
            out.push(format!("{p}setp(&mut r{id}, sx);"));
            out.push(format!("{p}acc += r{id}.p;"));
        }
        Stmt::CtMutPublic { id } => {
            out.push(format!("{p}let mut y{id}: u64 = 0;"));
            out.push(format!("{p}ct_store(&mut y{id}, sx);"));
            out.push(format!("{p}acc += y{id};"));
        }
        Stmt::StoredClosure { id } => {
            out.push(format!("{p}let h{id} = Holder(f: |v| v +% sx);"));
            out.push(format!("{p}acc += h{id}.f(1);"));
        }
        Stmt::ListRecField { id } => {
            out.push(format!("{p}let mut l{id}: List[R] = List.create(2) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}l{id}.push(sr0) else fail Failed();"));
            out.push(format!("{p}acc += l{id}.items()[0].s;"));
        }
        Stmt::SliceSame => {
            out.push(format!("{p}if sb0.same(sb1) {{ acc += 1; }}"));
        }
        Stmt::ShiftSecret => {
            out.push(format!("{p}acc += px <<% si;"));
        }
        Stmt::MinReceiver => {
            out.push(format!("{p}acc += sx.min(7);"));
        }
        Stmt::ClosureSecret { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = apply_s(|v| v ^ sx, sy);"));
        }
        Stmt::ClosureLeak { .. } => {
            out.push(format!("{p}acc += apply_inc(|v| v +% sx, 1);"));
        }
        Stmt::EraseSecret { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = sx;"));
            out.push(format!("{p}erase(&mut t{id});"));
            out.push(format!("{p}t{id} = 0;"));
        }
        Stmt::GenericSecret { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = idg(sx);"));
            out.push(format!("{p}let r{id}: R = idg(sr0);"));
        }
        Stmt::GenericLeak { .. } => {
            out.push(format!("{p}acc += idg(sx);"));
        }
        Stmt::AskPublic => {
            out.push(format!("{p}acc += ask_pub(px);"));
        }
        Stmt::AskSecret { id } => {
            out.push(format!("{p}let a{id} = ask_friend.ask(sx);"));
            out.push(format!("{p}acc += a{id}.wait(until: time.seconds(1).from_now()) else 0;"));
        }
        Stmt::SendPublic { id } => {
            out.push(format!("{p}open_line.send(px +% {id});"));
        }
        Stmt::SendSecret => {
            out.push(format!("{p}open_line.send(sx);"));
        }
        Stmt::SendRecField => {
            out.push(format!("{p}open_line.send(sr0.s);"));
        }
        Stmt::LoopPublicBreak { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = 0;"));
            out.push(format!("{p}for i{id} in 0 ..< 9 {{ if i{id} == 2 {{ break; }} t{id} ^= sx; }}"));
        }
        Stmt::EqBranch { a, b, .. } => {
            out.push(format!("{p}if {a} == {b} {{ acc += 1; }}"));
        }
        Stmt::EqSelect { a, b } => {
            out.push(format!("{p}acc += select({a} == {b}, 1, 0);"));
        }
        Stmt::EqIndex { a, b, id } => {
            out.push(format!("{p}let i{id}: usize = select({a} == {b}, 1, 0);"));
            out.push(format!("{p}acc += pa[i{id}];"));
        }
        Stmt::EqDiv { a, b, id } => {
            out.push(format!("{p}let d{id}: u64 = select({a} == {b}, 2, 9);"));
            out.push(format!("{p}acc += px / d{id};"));
        }
        Stmt::SameBits { a, b } => {
            out.push(format!("{p}if same_bits({a}, {b}) {{ acc += 1; }}"));
        }
        Stmt::BranchSecret => {
            out.push(format!("{p}if sx > sy {{ acc += 1; }}"));
        }
        Stmt::BranchAndSecret => {
            out.push(format!("{p}if (sx > sy) & (sy > 1) {{ acc += 1; }}"));
        }
        Stmt::MatchSecret => {
            out.push(format!("{p}match sx {{ 2 => {{ acc += 1; }} _ => {{ }} }}"));
        }
        Stmt::IndexSecret => {
            out.push(format!("{p}acc += pa[si];"));
        }
        Stmt::IndexHelper => {
            out.push(format!("{p}acc += idx_pub(&pa, si);"));
        }
        Stmt::DivSecret { oper } => {
            out.push(format!("{p}acc += px {oper} sx;"));
        }
        Stmt::LoopBoundSecret { id } => {
            out.push(format!("{p}for i{id} in 0 ..< si {{ acc += i{id} as u64; }}"));
        }
        Stmt::WhileSecret { id } => {
            out.push(format!("{p}let mut k{id}: secret[u64] = sx;"));
            out.push(format!("{p}while k{id} > 3 bounded 9 {{ k{id} = k{id} - 1; acc += 1; }} else {{ }}"));
        }
        Stmt::LoopBreakSecret => {
            out.push(format!("{p}for i in 0 ..< 9 {{ if sx > sy {{ break; }} acc += 1; }}"));
        }
        Stmt::EarlyReturnSecret => {
            out.push(format!("{p}if sx > sy {{ return 7; }}"));
        }
        Stmt::TrySecret => {
            out.push(format!("{p}let t: secret[u64] = fail_by(sx)?;"));
        }
        Stmt::ConvertSecret => {
            out.push(format!("{p}acc += convert::[u8](sbig)? as u64;"));
        }
        Stmt::AllocSecret { id } => {
            out.push(format!("{p}let xs{id} = memory.allocate_slice::[u8](si) else fail Failed();"));
            out.push(format!("{p}xs{id}.free();"));
        }
        Stmt::AllocListSecret { id } => {
            out.push(format!("{p}let mut l{id}: List[u64] = List.create(si) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}l{id}.push(px) else fail Failed();"));
            out.push(format!("{p}acc += l{id}.len as u64;"));
        }
        Stmt::ContainerPublic { id } => {
            out.push(format!("{p}let mut l{id}: List[u64] = List.create(2) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}l{id}.push(sx) else fail Failed();"));
            out.push(format!("{p}acc += l{id}.items()[0];"));
        }
        Stmt::FreeSelected { id } => {
            out.push(format!("{p}let mut l{id}: List[u64] = List.create(2) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}l{id}.push(select(sx > sy, 7, 0)) else fail Failed();"));
        }
        Stmt::ArrayPublic { id } => {
            out.push(format!("{p}let a{id}: [2]u64 = [sx, 1];"));
            out.push(format!("{p}acc += a{id}[0];"));
        }
        Stmt::FieldPublic => {
            out.push(format!("{p}acc += sr0.s;"));
        }
        Stmt::DeferElseSecret { inner } => {
            out.push(format!("{p}defer else {{"));
            for s in inner {
                render_stmt(s, out, d + 1);
            }
            out.push(format!("{p}}}"));
        }
        Stmt::DeferBranch { inner } => {
            out.push(format!("{p}{{"));
            out.push(format!("{}defer {{", ind(d + 1)));
            for s in inner {
                render_stmt(s, out, d + 2);
            }
            out.push(format!("{}}}", ind(d + 1)));
            out.push(format!("{}acc += px;", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Stmt::SendCount => {
            out.push(format!("{p}for i in 0 ..< si {{ open_line.send(px); }}"));
        }
        Stmt::LockOrder { id } => {
            out.push(format!("{p}if sx > sy {{ with g{id} = cell.lock() {{ *g{id} = sx; }} }} else {{ with h{id} = pcell.lock() {{ *h{id} = px; }} }}"));
        }
        Stmt::AllocFail { id } => {
            out.push(format!("{p}let mut l{id}: List[u64] = List.create(si) else return 7;"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}acc += l{id}.len as u64;"));
        }
        Stmt::WrittenSecret { id } => {
            out.push(format!("{p}let mut w{id}: [4]u64 = [0; 4];"));
            out.push(format!("{p}let mut wn{id}: u64 = 0;"));
            out.push(format!("{p}for i in 0 ..< 4 {{ if sx > 3 {{ break; }} w{id}[i] = px; wn{id} += 1; }}"));
            out.push(format!("{p}acc += wn{id};"));
        }
        Stmt::RecursionDepth => {
            out.push(format!("{p}acc += depth_pub(si);"));
        }
        Stmt::WaitDeadlineSecret { id } => {
            out.push(format!("{p}let p{id} = ask_friend.ask(px);"));
            out.push(format!("{p}acc += p{id}.wait(until: time.seconds(sx).from_now()) else 7;"));
        }
        Stmt::EarlyHelper => {
            out.push(format!("{p}acc += early_pub(sx);"));
        }
        Stmt::CompoundShift => {
            out.push(format!("{p}acc <<= si;"));
        }
        Stmt::NestedElse => {
            out.push(format!("{p}acc += (fail_by(px) else sx) +% 1;"));
        }
        Stmt::TriggerFail => {
            out.push(format!("{p}acc += fail_by(px)?;"));
        }
        Stmt::LevelMutRise { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = 0;"));
            out.push(format!("{p}let z{id}: &mut secret[u64, .hi] = &mut t{id};"));
            out.push(format!("{p}*z{id} = hx;"));
            out.push(format!("{p}letters.send(t{id});"));
        }
        Stmt::LevelMinJoin { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = sy.min(hx);"));
            out.push(format!("{p}letters.send(t{id});"));
        }
        Stmt::LevelCompoundShift { id } => {
            out.push(format!("{p}let mut t{id}: secret[u64] = 1;"));
            out.push(format!("{p}t{id} <<%= hx;"));
            out.push(format!("{p}letters.send(t{id});"));
        }
        Stmt::LevelMutArray { id } => {
            out.push(format!("{p}let mut a{id}: [4]secret[u64] = [0; 4];"));
            out.push(format!("{p}let z{id}: &mut [4]secret[u64, .hi] = &mut a{id};"));
            out.push(format!("{p}z{id}[0] = hx;"));
            out.push(format!("{p}letters.send(a{id}[0]);"));
        }
        Stmt::LevelSelectJoin { id } => {
            out.push(format!("{p}let t{id}: secret[u64] = select(sb, hx, sy);"));
            out.push(format!("{p}letters.send(t{id});"));
        }
        Stmt::LevelListRise { id } => {
            out.push(format!("{p}let mut l{id}: List[secret[u64]] = List.create(2) else fail Failed();"));
            out.push(format!("{p}defer l{id}.free();"));
            out.push(format!("{p}fillhi(&mut l{id}, hx) else fail Failed();"));
            out.push(format!("{p}letters.send(l{id}.items()[0]);"));
        }
        Stmt::LevelRecordRise { id } => {
            out.push(format!("{p}let mut g{id}: GR[secret[u64]] = GR(x: 0);"));
            out.push(format!("{p}let z{id}: &mut GR[secret[u64, .hi]] = &mut g{id};"));
            out.push(format!("{p}z{id}.x = hx;"));
            out.push(format!("{p}letters.send(g{id}.x);"));
        }
        Stmt::LevelNestedRise { id } => {
            out.push(format!("{p}let mut w{id}: W = W(r: R(s: 0, p: 0), q: 0);"));
            out.push(format!("{p}let z{id}: &mut secret[u64, .hi] = &mut w{id}.r.s;"));
            out.push(format!("{p}*z{id} = hx;"));
            out.push(format!("{p}letters.send(w{id}.r.s);"));
        }
        Stmt::LevelMatchHi { id } => {
            out.push(format!("{p}match hx {{ 2 => {{ letters.send(sx); }} _ => {{ }} }}"));
            let _ = id;
        }
    }
}

pub(crate) fn render_fn(p: &Prog, idx: usize) -> String {
    let mut out = vec![
        format!(
            "fn probe_{idx}(sx: secret[u64], sy: secret[u64], sbig: secret[u64], si: secret[usize], hx: secret[u64, .hi], ox: secret[u64, .other], sb: secret[bool], sr0: R, sr1: R, sw0: W, sw1: W, sa: [4]secret[u64], pa: [4]u64, px: u64, pi: usize, or0: optional[R], or1: optional[R], os0: optional[secret[u64]], os1: optional[secret[u64]], ra0: [2]R, ra1: [2]R, uu0: U, uu1: U, sb0: &[]secret[u8], sb1: &[]secret[u8]) -> u64 else Failed uses allocate, send open_line, send letters, ask ask_friend, lock cell, lock pcell, wait event"
        ),
        "{".into(),
        "    let mut acc: u64 = 0;".into(),
    ];
    for s in &p.ops {
        render_stmt(s, &mut out, 1);
    }
    out.push("    return acc;".into());
    out.push("}".into());
    out.push(String::new());
    out.join("\n")
}

// ---------------- checking, in batches of whole files ----------------

pub(crate) fn accepted(d: &Doc, reader: &Arc<Reader>, progs: &[Prog]) -> (Vec<bool>, Vec<Option<String>>) {
    let mut text = PREAMBLE.to_string();
    let mut ranges = vec![];
    for (i, p) in progs.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&render_fn(p, i));
        ranges.push((start, text.matches('\n').count()));
    }
    let files = vec![("flowfuzz.gab".to_string(), text)];
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if file == "flowfuzz.gab" {
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    bad[i] = true;
                    if why[i].is_none() {
                        why[i] = Some(format!("{name}:{line}: {text}"));
                    }
                }
            }
        }
    };
    for r in s.refusals() {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    let rep = bor::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    (bad.iter().map(|b| !b).collect(), why)
}

// ---------------- shrinking ----------------

fn sub_variants(ops: &[Stmt]) -> Vec<Vec<Stmt>> {
    let mut out = vec![];
    for i in 0..ops.len() {
        out.push(ops.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, s)| s.clone()).collect());
    }
    for (i, s) in ops.iter().enumerate() {
        let inner = match s {
            Stmt::DeferElseSecret { inner: x } | Stmt::DeferBranch { inner: x } => Some(x),
            _ => None,
        };
        if let Some(x) = inner {
            for v in sub_variants(x) {
                let mut ops2 = ops.to_vec();
                ops2[i] = match s {
                    Stmt::DeferElseSecret { .. } => Stmt::DeferElseSecret { inner: v },
                    _ => Stmt::DeferBranch { inner: v },
                };
                out.push(ops2);
            }
        }
    }
    out
}

fn shrink(d: &Doc, reader: &Arc<Reader>, p: &Prog) -> Prog {
    let mut cur = p.clone();
    loop {
        let cands: Vec<Prog> = sub_variants(&cur.ops)
            .into_iter()
            .map(|ops| Prog { ops })
            .filter(|c| compare(&c.ops).is_some())
            .collect();
        if cands.is_empty() {
            return cur;
        }
        let (ok, _) = accepted(d, reader, &cands);
        match ok.iter().position(|x| *x) {
            Some(i) => cur = cands[i].clone(),
            None => return cur,
        }
    }
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let progs: Vec<Prog> = (0..count)
        .map(|i| gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
        .collect();
    let diffs: Vec<Option<String>> = progs.iter().map(|p| compare(&p.ops)).collect();
    let jobs: Vec<Vec<Prog>> = progs.chunks(2000).map(|c| c.to_vec()).collect();
    let verdicts = work::each_of(8, jobs, |job| {
        let v = accepted(d, reader, &job);
        eprintln!("flow-fuzz chunk of {} done: {} accepted", job.len(), v.0.iter().filter(|x| **x).count());
        v
    });
    let (ok, why): (Vec<bool>, Vec<Option<String>>) = (
        verdicts.iter().flat_map(|v| v.0.iter().copied()).collect(),
        verdicts.into_iter().flat_map(|v| v.1).collect(),
    );
    if std::env::var("FLOWFUZZ_DEBUG").is_ok() {
        let mut hist: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for w in why.iter().flatten() {
            *hist.entry(w.split(':').next().unwrap_or(w).to_string()).or_default() += 1;
        }
        for (n, c) in &hist {
            println!("flow-fuzz refused {n}: {c}");
        }
        let mut shown = 0;
        for w in why.iter().flatten() {
            if shown < 16 {
                println!("flow-fuzz example refusal: {w}");
                shown += 1;
            }
        }
    }
    let touches: Vec<bool> = progs.iter().map(|p| touched(&p.ops)).collect();
    let accepted_n = ok.iter().filter(|x| **x).count();
    let touched_acc = ok.iter().zip(&touches).filter(|(o, t)| **o && **t).count();
    if let Ok(n) = std::env::var("FLOWFUZZ_SHOW") {
        let n: usize = n.parse().unwrap_or(0);
        for (i, w) in why.iter().enumerate().filter(|(_, w)| w.is_some()).take(n) {
            println!("--- program {i}: {}", w.as_ref().unwrap());
            print!("{}", render_fn(&progs[i], i));
        }
    }
    if let Ok(n) = std::env::var("FLOWFUZZ_SHOW_ACCEPTED") {
        let n: usize = n.parse().unwrap_or(0);
        for (i, _) in ok.iter().enumerate().filter(|(_, o)| **o).take(n) {
            println!("--- accepted program {i} (diff: {:?}, touched: {})", diffs.get(i), touches[i]);
            print!("{}", render_fn(&progs[i], i));
        }
    }
    for tag in CONSTRUCTS {
        let (tot, acc, tacc) = progs.iter().enumerate().fold((0usize, 0usize, 0usize), |(t, a, ta), (i, p)| {
            if constructs(p).contains(tag) {
                (t + 1, a + usize::from(ok[i]), ta + usize::from(ok[i] && touches[i]))
            } else {
                (t, a, ta)
            }
        });
        if tot > 0 {
            println!(
                "flow-fuzz construct {tag}: {acc}/{tot} accepted ({:.1}%), {tacc}/{acc} of those touching ({:.1}%)",
                100.0 * acc as f64 / tot as f64,
                100.0 * tacc as f64 / acc.max(1) as f64
            );
        }
    }
    let findings: Vec<usize> = (0..count).filter(|i| ok[*i] && diffs[*i].is_some()).collect();
    let mut strict: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for i in 0..count {
        if !ok[i] && diffs[i].is_none() {
            let reason = why[i].as_deref().map_or("?", |w| w.split(':').next().unwrap_or(w)).to_string();
            *strict.entry(reason).or_default() += 1;
        }
    }
    let strict_n: usize = strict.values().sum();
    let strict: Vec<String> = strict.iter().map(|(n, c)| format!("{n} {c}")).collect();
    println!(
        "flow-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), {touched_acc} of accepted touching a secret at a sink ({:.1}%), {} findings; refused though no run condemns: {} ({})",
        100.0 * accepted_n as f64 / count.max(1) as f64,
        100.0 * touched_acc as f64 / accepted_n.max(1) as f64,
        findings.len(),
        strict_n,
        strict.join(", ")
    );
    for &i in findings.iter().take(10) {
        let small = shrink(d, reader, &progs[i]);
        println!("--- finding in program {i} ({}): {}", i, diffs[i].as_ref().unwrap());
        print!("{}", render_fn(&small, i));
    }
    let fifth = accepted_n * 5 >= count;
    let matters = accepted_n == 0 || touched_acc * 5 >= accepted_n * 3;
    if !fifth {
        println!("flow-fuzz: fewer than a fifth accepted, the test says little");
    }
    if !matters {
        println!("flow-fuzz: fewer than three fifths of the accepted touch a secret at a sink");
    }
    // No program that the interpreter condemns may stand accepted; the shares are
    // reported above and fail the run when they are not met.
    findings.is_empty() && fifth && matters
}
