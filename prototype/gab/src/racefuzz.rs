//! Race fuzz: small random programs of two to four worker contexts (and, in some programs, a task, the two
//! entries of a join chain and the jobs of a `parallel.scope`) over shared places: locks of every level in
//! nested order, atomics in every order, a plain value handed over by an atomic state (`Slot` below, the
//! shape of section 11.4), a ring as its two ends (the first worker that pushes holds the Sender, the
//! first that pops the Receiver, each freed by a defer) and a fifo as a channel, an owner swapped through an atomic, per-context
//! counters, split arrays and common memory borrowed for a scope, guards kept in a record or given on,
//! `wait_while`/`wake` (a wake with nobody waiting is lost), locks in loops and `defer` that
//! releases, reader upgrades, a `lock_when` without a deadline, a seqlock-like read, fences,
//! 16-byte atomics, a context failing or stopped while it holds a guard or its per-context
//! place, interrupt entries that wait, take a sleeping lock or a per-context place, a guard
//! used after its `with` or aliased in two records. Each program is written as Gabbro text
//! for the checker (`sem`, `bor`, `rules`, `hold`, `hand`) and run in the interpreter below, which shares
//! no decision code with the checker: it explores schedules (all of them for small programs, random ones
//! for the rest) over a small memory where a relaxed load keeps the value its context last saw and plain
//! places are seen only after the release/acquire pair or lock hand-over that published them. A program
//! the checker accepts but some schedule of the interpreter condemns (two accesses to one plain place
//! without an order, a read of a value that was not there yet, a deadlock, a wait nobody ends, a use
//! after the end, a lost or doubled owner, too many steps under a spinning lock) is a finding, printed
//! shrunk.
//!
//! The interpreter has no `given`, lock-order or join rule of its own: it tracks happens-before with
//! vector clocks (lock release to acquisition, release store to the acquire that reads it, the end of a
//! context to its join) and plain views per context, and reports what those clocks leave unordered. What
//! it does not model: `lend` to a holder (no holder exists without a platform), the inside of `Fifo`
//! and of the ring's invariant (their operations are steps here), and weak compare-exchange failing
//! without a reason (a spurious failure only makes a handover not happen).
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::{bor, hand, rules, steps};
use crate::sem;
use std::collections::{BTreeSet, HashSet};
use std::sync::Arc;

pub const PREAMBLE: &str = r#"declare app: domain(memory: 1 << 20);
needs .atomic_double, .atomic_exchange;
declare crew: workers(tasks: 8);
declare peer: party;
declare ch: channel[u64] to peer;
record Sink;
implement carrier.Carrier[peer] for Sink {
    fn send(self: &Self, message: &[]u8) { }
    fn receive(self: &Self, message: &out []u8, until: deadline) -> usize else Timeout { fail Timeout(); }
}
static sink: Sink = Sink();
declare peer_link: driver[carrier.Carrier[peer]](sink);

use std.queue.Fifo;
use std.ring.Receiver, std.ring.Sender;

record CellA { v: u64; w: u64; }
record Queue { count: u64; head: u64; }
record Pic { pixels: u64; }
record Done;
record Empty;

union State { empty; full; held; }

record Slot {
    v: u64;
    state: atomic[State];
    invariant state == .full ==> given(v, state);
    invariant state == .empty ==> given_empty(v, state);
}

static slot: Slot = Slot(v: 0, state: atomic.new(.empty));
static la: locked[CellA] = locked.new(CellA(v: 0, w: 0));
static lb: locked[CellA] after la = locked.new(CellA(v: 0, w: 0));
static lc: locked[CellA] after lb = locked.new(CellA(v: 0, w: 0));
static spin1: locked[u64, .thread] after lc = locked.new(0);
static spin2: locked[u64, .thread] after spin1 = locked.new(0);
static irq1: locked[u64, .interrupt] after spin2 = locked.new(0);
static rdlock: locked[CellA, .readers] after irq1 = locked.new(CellA(v: 0, w: 0));
static outlock: locked[CellA, .outside] after rdlock = locked.new(CellA(v: 0, w: 0));
static qlock: locked[Queue] after outlock = locked.new(Queue(count: 0, head: 0));
static pc: per_context[u64] = per_context.new(0);
static tick: atomic[u32] = atomic.new(0);
static wide: atomic[[2]u64] = atomic.new([0, 0]);
static flag: atomic[u32] = atomic.new(0);
static newest: atomic[optional[own[Pic]]] = atomic.new(.none);
static fifo: Fifo[u64, 4] = Fifo.new();

record Holder { g: &mut CellA; }
record RHolder { g: &CellA; }

fn use_guard(g: &mut CellA) { g.v +%= 1; }
fn use_guard_pair(a: &mut CellA, b: &mut CellA) { a.v +%= b.v; }
fn use_guard_lock_a(g: &mut CellA) { with a = la.lock() { g.v +%= a.v; } }
fn use_guard_lock_b(g: &mut CellA) { with b = lb.lock() { g.v +%= b.v; } }

fn mk_pic(v: u64) -> own[Pic] else OutOfMemory uses allocate {
    return memory.allocate(Pic(pixels: v)) else fail OutOfMemory();
}

fn long_loop(n: u64) {
    let mut i = n;
    while i > 0 { i -= 1; }
}

type Step = fn(x: u64);

fn run_generic[F: Step](f: F, n: u64) { f(n); }

fn job_bump(p: &mut u64) on worker(count: 4) { *p +%= 1; }

fn mk_common() -> own[common[[4]u64], pages] else OutOfMemory uses allocate {
    let xs = pages.allocate_value::[[4]u64]() else fail OutOfMemory();
    return xs.into_common();
}

fn job_common(c: &own[common[[4]u64]]) on worker(count: 4) {
    let other = c.another();
    let _ = other[0];
    other.free();
}

fn jg() on worker(count: 1) { with a = la.lock() { a.v +%= 1; } }
fn jf() on worker(count: 1) { let s = jg.start() else return; s.wait(); }

fn irq_tick() on interrupt(line: .timer, priority: 1) { with i = irq1.lock() { *i +%= 1; } }

// Boundary values for the checked builds: no upper bound stated, a negative
// low bound stated, and a use behind a branch test. The harness calls them
// at the ends of the types.
fn bnd_top8(x: u8) -> u64 requires x >= 3 { if x == 255 { return 1; } return 3; }
fn bnd_neg(x: i32) -> u64 requires x >= -5 { if x < 0 { return 1; } return 3; }
fn bnd_tab(t: &[10]u32, x: u32) -> u32 { if x < 10 { return t[x]; } return x; }

"#;

/// The channel declaration block of the preamble (party, channel, and the
/// sink carrier that fills the party's role): present only where a program
/// sends on the channel, so no checked load refuses over an unused or
/// carrier-less channel.
pub const CHANNEL_BLOCK: &str = "declare peer: party;\ndeclare ch: channel[u64] to peer;\nrecord Sink;\nimplement carrier.Carrier[peer] for Sink {\n    fn send(self: &Self, message: &[]u8) { }\n    fn receive(self: &Self, message: &out []u8, until: deadline) -> usize else Timeout { fail Timeout(); }\n}\nstatic sink: Sink = Sink();\ndeclare peer_link: driver[carrier.Carrier[peer]](sink);\n";

pub fn preamble(with_channel: bool) -> String {
    if with_channel {
        PREAMBLE.to_string()
    } else {
        PREAMBLE.replace(CHANNEL_BLOCK, "")
    }
}


// ---------------- places, locks, atomics ----------------

const UNINIT: u64 = u64::MAX;
const P_LA_V: usize = 0;
const P_LB_V: usize = 2;
const P_LC_V: usize = 3;
const P_SPIN1: usize = 4;
const P_SPIN2: usize = 5;
const P_IRQ: usize = 6;
const P_RD_V: usize = 7;
const P_OUT_V: usize = 8;
const P_QCOUNT: usize = 9;
const P_SLOT: usize = 11;
const P_XS: usize = 12; // 12..16
const P_RING: usize = 16; // 16..20
const P_COMMON: usize = 20; // 20..24
const P_PC: usize = 24; // 24 + context index
const NPL: usize = 40;
const MAXC: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LockId {
    La,
    Lb,
    Lc,
    Spin1,
    Spin2,
    Irq,
    Rd,
    Out,
    QueueL,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LockKind {
    Sleeping,
    Spin,
    Readers,
    Outside,
}

impl LockId {
    fn idx(self) -> usize {
        match self {
            LockId::La => 0,
            LockId::Lb => 1,
            LockId::Lc => 2,
            LockId::Spin1 => 3,
            LockId::Spin2 => 4,
            LockId::Irq => 5,
            LockId::Rd => 6,
            LockId::Out => 7,
            LockId::QueueL => 8,
        }
    }
    fn kind(self) -> LockKind {
        match self {
            LockId::Spin1 | LockId::Spin2 | LockId::Irq => LockKind::Spin,
            LockId::Rd => LockKind::Readers,
            LockId::Out => LockKind::Outside,
            _ => LockKind::Sleeping,
        }
    }
    fn place(self) -> usize {
        match self {
            LockId::La => P_LA_V,
            LockId::Lb => P_LB_V,
            LockId::Lc => P_LC_V,
            LockId::Spin1 => P_SPIN1,
            LockId::Spin2 => P_SPIN2,
            LockId::Irq => P_IRQ,
            LockId::Rd => P_RD_V,
            LockId::Out => P_OUT_V,
            LockId::QueueL => P_QCOUNT,
        }
    }
    fn spelling(self) -> &'static str {
        match self {
            LockId::La => "la",
            LockId::Lb => "lb",
            LockId::Lc => "lc",
            LockId::Spin1 => "spin1",
            LockId::Spin2 => "spin2",
            LockId::Irq => "irq1",
            LockId::Rd => "rdlock",
            LockId::Out => "outlock",
            LockId::QueueL => "qlock",
        }
    }
    fn is_cell(self) -> bool {
        matches!(self, LockId::La | LockId::Lb | LockId::Lc | LockId::Rd | LockId::Out)
    }
}

const NLOCK: usize = 9;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum At {
    Tick,
    Flag,
    SlotState,
    RingHead,
    RingTail,
    Wide,
}

impl At {
    fn idx(self) -> usize {
        match self {
            At::Tick => 0,
            At::Flag => 1,
            At::SlotState => 2,
            At::RingHead => 3,
            At::RingTail => 4,
            At::Wide => 5,
        }
    }
    fn spelling(self) -> &'static str {
        match self {
            At::Tick => "tick",
            At::Flag => "flag",
            At::SlotState => "slot.state",
            At::RingHead => "ring.head",
            At::RingTail => "ring.tail",
            At::Wide => "wide",
        }
    }
}

const NAT: usize = 6;
const ST_EMPTY: u64 = 0;
const ST_FULL: u64 = 1;
const ST_HELD: u64 = 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Order {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    Seq,
}

impl Order {
    fn spelling(self) -> &'static str {
        match self {
            Order::Relaxed => ".relaxed",
            Order::Acquire => ".acquire",
            Order::Release => ".release",
            Order::AcqRel => ".acquire_release",
            Order::Seq => ".sequential",
        }
    }
    fn acquires(self) -> bool {
        matches!(self, Order::Acquire | Order::AcqRel | Order::Seq)
    }
    fn releases(self) -> bool {
        matches!(self, Order::Release | Order::AcqRel | Order::Seq)
    }
}

// ---------------- program shape ----------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum PutVar {
    Ok,
    Early,
    RelaxedCas,
    RelaxedStore,
    Seq,
    AcqRelCas,
    FencePut,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum GetVar {
    Ok,
    Early,
    RelaxedLoad,
    SeqLoad,
    AcquireLoad,
    FenceGet,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum ShowVar {
    Ok,
    Seq,
    Relaxed,
    Acquire,
}

impl ShowVar {
    fn order(self) -> Order {
        match self {
            ShowVar::Ok => Order::AcqRel,
            ShowVar::Seq => Order::Seq,
            ShowVar::Relaxed => Order::Relaxed,
            ShowVar::Acquire => Order::Acquire,
        }
    }
    fn tag(self) -> &'static str {
        match self {
            ShowVar::Ok => "ok",
            ShowVar::Seq => "seq",
            ShowVar::Relaxed => "relaxed",
            ShowVar::Acquire => "acquire",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pred {
    CountGt0,
    CountLt4,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ScopeMode {
    Distinct,
    Same,
    LoopSpawn,
    VarIdx,
    Common,
}

#[derive(Clone, Debug)]
enum Op {
    Lock { lock: LockId, read: bool, body: Vec<Op> },
    LockLoop { lock: LockId, iters: u32 },
    TryLock { lock: LockId },
    LockWhen { pred: Pred, body: Vec<Op> },
    GuardAdd,
    GuardRead,
    DeferInLock { inner: Vec<Op> },
    AtomicLoad { at: At, order: Order },
    AtomicStore { at: At, order: Order, val: u64 },
    AtomicRMW { at: At, kind: RmwKind, order: Order, val: u64 },
    Fence { order: Order },
    WaitWhile { at: At, val: u64 },
    Wake { at: At, count: u64 },
    Sleep,
    SlotPut { variant: PutVar, val: u64 },
    SlotGet { variant: GetVar },
    RingPush { val: u64 },
    RingPop,
    FifoPush { wait: bool, val: u64 },
    FifoPop { wait: bool },
    PcAdd,
    PcNested,
    PcWait,
    OwnerShow { variant: ShowVar, val: u64 },
    OwnerFetch { variant: ShowVar },
    OwnerReadAfterFree,
    ChanSend { val: u64 },
    SpinDirect { n: u32 },
    SpinGeneric { n: u32 },
    SpinFor { n: u32 },
    DeferTop,
    DeferElseWake,
    Fail,
    GuardRecord,
    GuardRecordReadWrite,
    GuardGiven { wrong: LockId },
    JoinFree { chain: usize },
    JoinChain { lock: LockId, chain_f: usize },
    JoinWaitBare { target: usize },
    Scope { mode: ScopeMode, jobs: Vec<usize> },
    SplitWrite,
    CommonJob,
    TaskWaitC,
    TaskStopC,
    TaskDetachC,
    RwUpgrade,
    LockWhenNoDeadline { body: Vec<Op> },
    WakeStoreBack,
    StoreWake,
    WaitReadPlain,
    SeqWrite { val: u64 },
    SeqRead { order: Order },
    WideLoad { order: Order },
    WideStore { order: Order, val: u64 },
    WideCas { order: Order },
    FailInLock { lock: LockId },
    PcFail,
    GuardAfterEnd,
    GuardAliased,
    IrqLockSleep,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum RmwKind {
    FetchAdd,
    FetchSub,
    Swap,
    Cas,
    CasWeak,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CtxKind {
    Worker,
    Task,
    JobBump,
    JobCommon,
    JoinF,
    JoinG,
    IrqCtx,
}

#[derive(Clone)]
struct Ctx {
    kind: CtxKind,
    count: u32,
    ops: Vec<Op>,
    steps: Vec<StepC>,
    task_target: Option<usize>,
}

#[derive(Clone)]
pub struct Prog {
    seed: u64,
    ctxs: Vec<Ctx>,
    has_irq: bool,
}

impl Prog {
    fn total_steps(&self) -> usize {
        self.ctxs.iter().map(|c| c.steps.len()).sum()
    }
}

// ---------------- micro-steps ----------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Cond {
    Always,
    CasOk(u8),
    TempEq(u8, u64),
    RingNotFull { t: u8, h: u8 },
    RingNotEmpty { t: u8, h: u8 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PlaceSel {
    Fixed(usize),
    RingSlot(u8),
    SplitIdx,
    PcSelf,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Src {
    Const(u64),
    TempPlus1(u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    Write,
    Read,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum StepKind {
    PlainWriteAdd { place: PlaceSel, inc: u64 },
    PlainWriteSet { place: PlaceSel, val: u64 },
    PlainRead { place: PlaceSel, expect: bool },
    LoopSteps { place: Option<usize>, n: u64 },
    LockAcquire { lock: LockId, mode: Mode },
    LockRelease { lock: LockId, mode: Mode },
    TryLock { lock: LockId, skip: usize },
    LockWhen { lock: LockId, pred: Pred, skip: usize },
    PcAcquire,
    PcRelease,
    AtomicLoad { at: At, order: Order, dest: u8 },
    AtomicStore { at: At, order: Order, src: Src },
    AtomicRMW { at: At, kind: RmwKind, order: Order, val: u64, exp: u64, tok: u8, found: u8 },
    Fence { order: Order },
    WaitWhile { at: At, val: u64 },
    Wake { at: At, count: u64 },
    Sleep { fail_to: usize },
    FifoPush { wait: bool, val: u64 },
    FifoPop { wait: bool, dest: u8 },
    ChanSend,
    OwnerMake { temp: u8 },
    OwnerSwap { order: Order, temp_in: u8, temp_out: u8, fetch_none: bool },
    OwnerFree { temp: u8 },
    OwnerRead { temp: u8 },
    CommonCreate,
    CommonAnother { temp: u8 },
    CommonRead { temp: u8, idx: u64 },
    CommonFree { temp: u8 },
    CommonFreeHost,
    SpawnMark { targets: Vec<usize>, spawn_idx: Vec<u64>, var_idx: bool },
    JoinWait { target: usize },
    ScopeWait { targets: Vec<usize> },
    TaskStop { target: usize },
    TaskDetach { target: usize },
    FailExit { to: usize },
    JumpTo { to: usize },
    EndCtx,
}

#[derive(Clone)]
struct StepC {
    k: StepKind,
    cond: Cond,
}

fn st(k: StepKind) -> StepC {
    StepC { k, cond: Cond::Always }
}

fn stc(k: StepKind, cond: Cond) -> StepC {
    StepC { k, cond }
}

// ---------------- expansion: ops to steps ----------------

struct Exp {
    defer: Vec<StepC>,
    defer_else: Vec<StepC>,
    lock_defers: Vec<Vec<StepC>>,
    guards: Vec<LockId>,
}

fn guard_place(ex: &Exp) -> usize {
    ex.guards.last().map(|l| l.place()).unwrap_or(P_LA_V)
}

fn expand_ops(ops: &[Op], out: &mut Vec<StepC>, ex: &mut Exp) {
    for op in ops {
        expand_one(op, out, ex);
    }
}

fn expand_one(op: &Op, out: &mut Vec<StepC>, ex: &mut Exp) {
    match op {
        Op::GuardAdd => {
            let p = guard_place(ex);
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(p), inc: 1 }));
        }
        Op::GuardRead => {
            let p = guard_place(ex);
            out.push(st(StepKind::PlainRead { place: PlaceSel::Fixed(p), expect: false }));
        }
        Op::DeferInLock { inner } => {
            // Runs at the end of the innermost lock body, before its release.
            let mut buf = ex.lock_defers.pop().unwrap_or_default();
            expand_ops(inner, &mut buf, ex);
            ex.lock_defers.push(buf);
        }
        Op::Lock { lock, read, body } => {
            let mode = if *read { Mode::Read } else { Mode::Write };
            out.push(st(StepKind::LockAcquire { lock: *lock, mode }));
            ex.guards.push(*lock);
            ex.lock_defers.push(vec![]);
            expand_ops(body, out, ex);
            ex.guards.pop();
            let mut defs = ex.lock_defers.pop().unwrap_or_default();
            out.append(&mut defs);
            out.push(st(StepKind::LockRelease { lock: *lock, mode }));
        }
        Op::LockLoop { lock, iters } => {
            for _ in 0..*iters {
                out.push(st(StepKind::LockAcquire { lock: *lock, mode: Mode::Write }));
                out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(lock.place()), inc: 1 }));
                out.push(st(StepKind::LockRelease { lock: *lock, mode: Mode::Write }));
            }
        }
        Op::TryLock { lock } => {
            let pos = out.len();
            out.push(st(StepKind::TryLock { lock: *lock, skip: 0 }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(lock.place()), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: *lock, mode: Mode::Write }));
            let skip = out.len() - pos - 1;
            if let StepKind::TryLock { skip: sk, .. } = &mut out[pos].k {
                *sk = skip;
            }
        }
        Op::LockWhen { pred, body } => {
            let pos = out.len();
            out.push(st(StepKind::LockWhen { lock: LockId::QueueL, pred: *pred, skip: 0 }));
            ex.guards.push(LockId::QueueL);
            ex.lock_defers.push(vec![]);
            expand_ops(body, out, ex);
            ex.guards.pop();
            let mut defs = ex.lock_defers.pop().unwrap_or_default();
            out.append(&mut defs);
            out.push(st(StepKind::LockRelease { lock: LockId::QueueL, mode: Mode::Write }));
            let skip = out.len() - pos - 1;
            if let StepKind::LockWhen { skip: sk, .. } = &mut out[pos].k {
                *sk = skip;
            }
        }
        Op::AtomicLoad { at, order } => {
            out.push(st(StepKind::AtomicLoad { at: *at, order: *order, dest: 0 }));
        }
        Op::AtomicStore { at, order, val } => {
            out.push(st(StepKind::AtomicStore { at: *at, order: *order, src: Src::Const(*val) }));
        }
        Op::AtomicRMW { at, kind, order, val } => {
            out.push(st(StepKind::AtomicRMW { at: *at, kind: *kind, order: *order, val: *val, exp: 0, tok: 0, found: 1 }));
        }
        Op::Fence { order } => out.push(st(StepKind::Fence { order: *order })),
        Op::WaitWhile { at, val } => out.push(st(StepKind::WaitWhile { at: *at, val: *val })),
        Op::Wake { at, count } => out.push(st(StepKind::Wake { at: *at, count: *count })),
        Op::Sleep => out.push(st(StepKind::Sleep { fail_to: usize::MAX })),
        Op::SlotPut { variant, val } => {
            let (cas_order, store_order) = match variant {
                PutVar::Ok | PutVar::Early => (Order::Acquire, Order::Release),
                PutVar::RelaxedCas => (Order::Relaxed, Order::Release),
                PutVar::RelaxedStore => (Order::Acquire, Order::Relaxed),
                PutVar::Seq => (Order::Seq, Order::Seq),
                PutVar::AcqRelCas => (Order::AcqRel, Order::Release),
                PutVar::FencePut => (Order::Relaxed, Order::Relaxed),
            };
            let cas = StepKind::AtomicRMW { at: At::SlotState, kind: RmwKind::CasWeak, order: cas_order, val: ST_HELD, exp: ST_EMPTY, tok: 0, found: 1 };
            let write = StepKind::PlainWriteSet { place: PlaceSel::Fixed(P_SLOT), val: *val };
            let store = StepKind::AtomicStore { at: At::SlotState, order: store_order, src: Src::Const(ST_FULL) };
            match variant {
                PutVar::Early => {
                    out.push(st(write));
                    out.push(st(cas));
                    out.push(stc(store, Cond::CasOk(0)));
                }
                PutVar::FencePut => {
                    out.push(st(cas));
                    out.push(stc(write, Cond::CasOk(0)));
                    out.push(stc(StepKind::Fence { order: Order::Release }, Cond::CasOk(0)));
                    out.push(stc(store, Cond::CasOk(0)));
                }
                _ => {
                    out.push(st(cas));
                    out.push(stc(write, Cond::CasOk(0)));
                    out.push(stc(store, Cond::CasOk(0)));
                }
            }
        }
        Op::SlotGet { variant } => {
            match variant {
                GetVar::Ok => {
                    out.push(st(StepKind::AtomicRMW { at: At::SlotState, kind: RmwKind::CasWeak, order: Order::Acquire, val: ST_HELD, exp: ST_FULL, tok: 0, found: 1 }));
                    out.push(stc(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }, Cond::CasOk(0)));
                    out.push(stc(StepKind::AtomicStore { at: At::SlotState, order: Order::Release, src: Src::Const(ST_EMPTY) }, Cond::CasOk(0)));
                }
                GetVar::Early => {
                    out.push(st(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }));
                    out.push(st(StepKind::AtomicRMW { at: At::SlotState, kind: RmwKind::CasWeak, order: Order::Acquire, val: ST_HELD, exp: ST_FULL, tok: 0, found: 1 }));
                    out.push(stc(StepKind::AtomicStore { at: At::SlotState, order: Order::Release, src: Src::Const(ST_EMPTY) }, Cond::CasOk(0)));
                }
                GetVar::RelaxedLoad => {
                    out.push(st(StepKind::AtomicLoad { at: At::SlotState, order: Order::Relaxed, dest: 0 }));
                    out.push(stc(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }, Cond::TempEq(0, ST_FULL)));
                }
                GetVar::SeqLoad => {
                    out.push(st(StepKind::AtomicLoad { at: At::SlotState, order: Order::Seq, dest: 0 }));
                    out.push(stc(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }, Cond::TempEq(0, ST_FULL)));
                }
                GetVar::AcquireLoad => {
                    out.push(st(StepKind::AtomicLoad { at: At::SlotState, order: Order::Acquire, dest: 0 }));
                    out.push(stc(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }, Cond::TempEq(0, ST_FULL)));
                }
                GetVar::FenceGet => {
                    out.push(st(StepKind::AtomicLoad { at: At::SlotState, order: Order::Relaxed, dest: 0 }));
                    out.push(stc(StepKind::Fence { order: Order::Acquire }, Cond::TempEq(0, ST_FULL)));
                    out.push(stc(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }, Cond::TempEq(0, ST_FULL)));
                }
            }
        }
        Op::RingPush { val } => {
            out.push(st(StepKind::AtomicLoad { at: At::RingTail, order: Order::Relaxed, dest: 0 }));
            out.push(st(StepKind::AtomicLoad { at: At::RingHead, order: Order::Acquire, dest: 1 }));
            out.push(stc(StepKind::PlainWriteSet { place: PlaceSel::RingSlot(0), val: *val }, Cond::RingNotFull { t: 0, h: 1 }));
            out.push(stc(StepKind::AtomicStore { at: At::RingTail, order: Order::Release, src: Src::TempPlus1(0) }, Cond::RingNotFull { t: 0, h: 1 }));
        }
        Op::RingPop => {
            out.push(st(StepKind::AtomicLoad { at: At::RingHead, order: Order::Relaxed, dest: 0 }));
            out.push(st(StepKind::AtomicLoad { at: At::RingTail, order: Order::Acquire, dest: 1 }));
            out.push(stc(StepKind::PlainRead { place: PlaceSel::RingSlot(0), expect: true }, Cond::RingNotEmpty { t: 1, h: 0 }));
            out.push(stc(StepKind::AtomicStore { at: At::RingHead, order: Order::Release, src: Src::TempPlus1(0) }, Cond::RingNotEmpty { t: 1, h: 0 }));
        }
        Op::FifoPush { wait, val } => out.push(st(StepKind::FifoPush { wait: *wait, val: *val })),
        Op::FifoPop { wait } => out.push(st(StepKind::FifoPop { wait: *wait, dest: 0 })),
        Op::PcAdd => {
            out.push(st(StepKind::PcAcquire));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::PcSelf, inc: 1 }));
            out.push(st(StepKind::PcRelease));
        }
        Op::PcNested => {
            out.push(st(StepKind::PcAcquire));
            out.push(st(StepKind::PcAcquire));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::PcSelf, inc: 1 }));
            out.push(st(StepKind::PcRelease));
            out.push(st(StepKind::PcRelease));
        }
        Op::PcWait => {
            out.push(st(StepKind::PcAcquire));
            out.push(st(StepKind::Sleep { fail_to: usize::MAX }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::PcSelf, inc: 1 }));
            out.push(st(StepKind::PcRelease));
        }
        Op::OwnerShow { variant, .. } => {
            out.push(st(StepKind::OwnerMake { temp: 0 }));
            out.push(st(StepKind::OwnerSwap { order: variant.order(), temp_in: 0, temp_out: 1, fetch_none: false }));
            out.push(st(StepKind::OwnerFree { temp: 1 }));
        }
        Op::OwnerFetch { variant } => {
            out.push(st(StepKind::OwnerSwap { order: variant.order(), temp_in: 0, temp_out: 1, fetch_none: true }));
            out.push(st(StepKind::OwnerFree { temp: 1 }));
        }
        Op::OwnerReadAfterFree => {
            out.push(st(StepKind::OwnerMake { temp: 0 }));
            out.push(st(StepKind::OwnerFree { temp: 0 }));
            out.push(st(StepKind::OwnerRead { temp: 0 }));
        }
        Op::ChanSend { .. } => out.push(st(StepKind::ChanSend)),
        Op::SpinDirect { n } | Op::SpinGeneric { n } => {
            out.push(st(StepKind::LockAcquire { lock: LockId::Spin1, mode: Mode::Write }));
            out.push(st(StepKind::LoopSteps { place: None, n: *n as u64 }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_SPIN1), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::Spin1, mode: Mode::Write }));
        }
        Op::SpinFor { n } => {
            out.push(st(StepKind::LockAcquire { lock: LockId::Spin1, mode: Mode::Write }));
            out.push(st(StepKind::LoopSteps { place: Some(P_SPIN1), n: *n as u64 }));
            out.push(st(StepKind::LockRelease { lock: LockId::Spin1, mode: Mode::Write }));
        }
        Op::DeferTop => {
            ex.defer.push(st(StepKind::AtomicRMW { at: At::Tick, kind: RmwKind::FetchAdd, order: Order::Relaxed, val: 1, exp: 0, tok: 0, found: 1 }));
        }
        Op::DeferElseWake => {
            ex.defer_else.push(st(StepKind::AtomicStore { at: At::Flag, order: Order::Release, src: Src::Const(1) }));
            ex.defer_else.push(st(StepKind::Wake { at: At::Flag, count: 1 }));
        }
        Op::Fail => out.push(st(StepKind::FailExit { to: usize::MAX })),
        Op::GuardRecord => {
            out.push(st(StepKind::LockAcquire { lock: LockId::La, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_LA_V), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::La, mode: Mode::Write }));
        }
        Op::GuardRecordReadWrite => {
            out.push(st(StepKind::LockAcquire { lock: LockId::Rd, mode: Mode::Read }));
            out.push(st(StepKind::PlainRead { place: PlaceSel::Fixed(P_RD_V), expect: false }));
            out.push(st(StepKind::LockAcquire { lock: LockId::Rd, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_RD_V), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::Rd, mode: Mode::Write }));
            out.push(st(StepKind::LockRelease { lock: LockId::Rd, mode: Mode::Read }));
        }
        Op::GuardGiven { wrong } => {
            // wrong == Lb: the guard is lb's and the helper locks la (against the order);
            // wrong == La: the guard is la's and the helper locks lb (in the order).
            let (lock, inner) = if *wrong == LockId::Lb { (LockId::Lb, LockId::La) } else { (LockId::La, LockId::Lb) };
            out.push(st(StepKind::LockAcquire { lock, mode: Mode::Write }));
            out.push(st(StepKind::LockAcquire { lock: inner, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(lock.place()), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: inner, mode: Mode::Write }));
            out.push(st(StepKind::LockRelease { lock, mode: Mode::Write }));
        }
        Op::JoinFree { chain } => {
            out.push(st(StepKind::JoinWait { target: *chain }));
        }
        Op::JoinChain { lock, chain_f, .. } => {
            out.push(st(StepKind::LockAcquire { lock: *lock, mode: Mode::Write }));
            out.push(st(StepKind::JoinWait { target: *chain_f }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(lock.place()), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: *lock, mode: Mode::Write }));
        }
        Op::JoinWaitBare { target } => out.push(st(StepKind::JoinWait { target: *target })),
        Op::Scope { mode, jobs } => {
            match mode {
                ScopeMode::Common => {
                    out.push(st(StepKind::CommonCreate));
                    out.push(st(StepKind::SpawnMark { targets: jobs.clone(), spawn_idx: vec![], var_idx: false }));
                    out.push(st(StepKind::ScopeWait { targets: jobs.clone() }));
                    out.push(st(StepKind::CommonFreeHost));
                }
                ScopeMode::VarIdx => {
                    out.push(st(StepKind::AtomicLoad { at: At::Flag, order: Order::Relaxed, dest: 0 }));
                    let idx: Vec<u64> = vec![0, 1];
                    out.push(st(StepKind::SpawnMark { targets: jobs.clone(), spawn_idx: idx, var_idx: true }));
                    out.push(st(StepKind::ScopeWait { targets: jobs.clone() }));
                }
                _ => {
                    let idx: Vec<u64> = jobs.iter().enumerate().map(|(i, _)| i as u64).collect();
                    out.push(st(StepKind::SpawnMark { targets: jobs.clone(), spawn_idx: idx, var_idx: false }));
                    out.push(st(StepKind::ScopeWait { targets: jobs.clone() }));
                }
            }
        }
        Op::SplitWrite => {
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::SplitIdx, inc: 1 }));
        }
        Op::CommonJob => {
            out.push(st(StepKind::CommonAnother { temp: 0 }));
            out.push(st(StepKind::CommonRead { temp: 0, idx: 0 }));
            out.push(st(StepKind::CommonFree { temp: 0 }));
        }
        Op::RwUpgrade => {
            out.push(st(StepKind::LockAcquire { lock: LockId::Rd, mode: Mode::Read }));
            out.push(st(StepKind::LockAcquire { lock: LockId::Rd, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_RD_V), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::Rd, mode: Mode::Write }));
            out.push(st(StepKind::LockRelease { lock: LockId::Rd, mode: Mode::Read }));
        }
        Op::LockWhenNoDeadline { body } => {
            expand_one(&Op::LockWhen { pred: Pred::CountGt0, body: body.clone() }, out, ex);
        }
        Op::WakeStoreBack => {
            out.push(st(StepKind::Wake { at: At::Flag, count: 1 }));
            out.push(st(StepKind::AtomicStore { at: At::Flag, order: Order::Release, src: Src::Const(1) }));
            out.push(st(StepKind::AtomicStore { at: At::Flag, order: Order::Release, src: Src::Const(0) }));
        }
        Op::StoreWake => {
            out.push(st(StepKind::AtomicStore { at: At::Flag, order: Order::Release, src: Src::Const(1) }));
            out.push(st(StepKind::Wake { at: At::Flag, count: 1 }));
        }
        Op::WaitReadPlain => {
            out.push(st(StepKind::WaitWhile { at: At::Flag, val: 0 }));
            out.push(st(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }));
        }
        Op::SeqWrite { val } => {
            out.push(st(StepKind::AtomicRMW { at: At::SlotState, kind: RmwKind::CasWeak, order: Order::Acquire, val: ST_HELD, exp: ST_EMPTY, tok: 0, found: 1 }));
            out.push(stc(StepKind::PlainWriteSet { place: PlaceSel::Fixed(P_SLOT), val: *val }, Cond::CasOk(0)));
            out.push(stc(StepKind::AtomicStore { at: At::SlotState, order: Order::Release, src: Src::Const(ST_FULL) }, Cond::CasOk(0)));
            out.push(st(StepKind::AtomicRMW { at: At::Flag, kind: RmwKind::FetchAdd, order: Order::Relaxed, val: 1, exp: 0, tok: 0, found: 1 }));
        }
        Op::SeqRead { order } => {
            out.push(st(StepKind::AtomicLoad { at: At::Flag, order: *order, dest: 0 }));
            out.push(st(StepKind::PlainRead { place: PlaceSel::Fixed(P_SLOT), expect: true }));
            out.push(st(StepKind::AtomicLoad { at: At::Flag, order: *order, dest: 1 }));
        }
        Op::WideLoad { order } => {
            out.push(st(StepKind::AtomicLoad { at: At::Wide, order: *order, dest: 0 }));
        }
        Op::WideStore { order, val } => {
            out.push(st(StepKind::AtomicStore { at: At::Wide, order: *order, src: Src::Const(*val) }));
        }
        Op::WideCas { order } => {
            out.push(st(StepKind::AtomicRMW { at: At::Wide, kind: RmwKind::Cas, order: *order, val: 1, exp: 0, tok: 0, found: 1 }));
        }
        Op::FailInLock { lock } => {
            out.push(st(StepKind::LockAcquire { lock: *lock, mode: Mode::Write }));
            out.push(st(StepKind::FailExit { to: usize::MAX }));
            out.push(st(StepKind::LockRelease { lock: *lock, mode: Mode::Write }));
        }
        Op::PcFail => {
            out.push(st(StepKind::PcAcquire));
            out.push(st(StepKind::FailExit { to: usize::MAX }));
            out.push(st(StepKind::PcRelease));
        }
        Op::GuardAfterEnd => {
            out.push(st(StepKind::LockAcquire { lock: LockId::Lb, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_LB_V), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::Lb, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_LB_V), inc: 1 }));
        }
        Op::GuardAliased => {
            out.push(st(StepKind::LockAcquire { lock: LockId::La, mode: Mode::Write }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_LA_V), inc: 1 }));
            out.push(st(StepKind::PlainWriteAdd { place: PlaceSel::Fixed(P_LA_V), inc: 1 }));
            out.push(st(StepKind::LockRelease { lock: LockId::La, mode: Mode::Write }));
        }
        Op::IrqLockSleep => {
            expand_one(
                &Op::Lock { lock: LockId::Irq, read: false, body: vec![Op::Sleep, Op::GuardAdd] },
                out,
                ex,
            );
        }
        Op::TaskWaitC => {
            out.push(st(StepKind::JoinWait { target: usize::MAX }));
        }
        Op::TaskStopC => {
            out.push(st(StepKind::TaskStop { target: usize::MAX }));
            out.push(st(StepKind::TaskDetach { target: usize::MAX }));
        }
        Op::TaskDetachC => out.push(st(StepKind::TaskDetach { target: usize::MAX })),
    }
}

fn finish_steps(mut main: Vec<StepC>, mut ex: Exp, task_target: Option<usize>, extra_defer_else: &[StepC]) -> Vec<StepC> {
    if let Some(t) = task_target {
        main.insert(0, st(StepKind::SpawnMark { targets: vec![t], spawn_idx: vec![], var_idx: false }));
    }
    ex.defer_else.extend(extra_defer_else.iter().cloned());
    main.push(st(StepKind::JumpTo { to: usize::MAX }));
    main.append(&mut ex.defer);
    let defer_else_start = main.len();
    main.append(&mut ex.defer_else);
    main.push(st(StepKind::EndCtx));
    let end = main.len() - 1;
    for s in &mut main {
        match &mut s.k {
            StepKind::JumpTo { to } if *to == usize::MAX => *to = end,
            StepKind::FailExit { to } if *to == usize::MAX => *to = defer_else_start,
            StepKind::Sleep { fail_to } if *fail_to == usize::MAX => *fail_to = defer_else_start,
            StepKind::JoinWait { target } if *target == usize::MAX => {
                *target = task_target.unwrap_or(usize::MAX - 1);
            }
            StepKind::TaskStop { target } | StepKind::TaskDetach { target } if *target == usize::MAX => {
                *target = task_target.unwrap_or(usize::MAX - 1);
            }
            _ => {}
        }
    }
    main
}

/// Does the body push (or pop) the ring, at any depth?
fn ring_role(ops: &[Op], push: bool) -> bool {
    ops.iter().any(|o| match o {
        Op::RingPush { .. } => push,
        Op::RingPop => !push,
        Op::Lock { body, .. } | Op::LockWhen { body, .. } => ring_role(body, push),
        Op::DeferInLock { inner } => ring_role(inner, push),
        _ => false,
    })
}

/// Ring operations that the end a context does not hold would have to stand for become
/// a plain load instead; the interpreter sees the same operations the text shows.
fn strip_ring(ops: &mut [Op], keep_push: bool, keep_pop: bool) {
    for o in ops.iter_mut() {
        match o {
            Op::RingPush { .. } if !keep_push => *o = Op::AtomicLoad { at: At::Tick, order: Order::Relaxed },
            Op::RingPop if !keep_pop => *o = Op::AtomicLoad { at: At::Tick, order: Order::Relaxed },
            Op::Lock { body, .. } | Op::LockWhen { body, .. } => strip_ring(body, keep_push, keep_pop),
            Op::DeferInLock { inner } => strip_ring(inner, keep_push, keep_pop),
            _ => {}
        }
    }
}

fn finalize(p: &mut Prog) {
    // The ring as its two ends (11.4): the first worker that pushes holds the Sender,
    // the first that pops the Receiver, and no other context touches the ring. An end
    // is a linear value one context holds, so the entry that holds it stands alone.
    let producer = p.ctxs.iter().position(|c| c.kind == CtxKind::Worker && ring_role(&c.ops, true));
    let consumer = p.ctxs.iter().position(|c| c.kind == CtxKind::Worker && ring_role(&c.ops, false));
    for (ci, c) in p.ctxs.iter_mut().enumerate() {
        strip_ring(&mut c.ops, Some(ci) == producer, Some(ci) == consumer);
        if (Some(ci) == producer || Some(ci) == consumer) && c.kind == CtxKind::Worker {
            c.count = 1;
        }
    }
    for ci in 0..p.ctxs.len() {
        let (ops, task_target) = {
            let c = &p.ctxs[ci];
            (c.ops.clone(), c.task_target)
        };
        let mut ex = Exp { defer: vec![], defer_else: vec![], lock_defers: vec![], guards: vec![] };
        let mut extra_else: Vec<StepC> = vec![];
        if let Some(t) = task_target {
            extra_else.push(st(StepKind::TaskStop { target: t }));
            extra_else.push(st(StepKind::TaskDetach { target: t }));
        }
        let mut main = vec![];
        expand_ops(&ops, &mut main, &mut ex);
        p.ctxs[ci].steps = finish_steps(main, ex, task_target, &extra_else);
    }
}

// ---------------- interpreter ----------------

#[derive(Clone)]
struct State {
    pc: Vec<usize>,
    ended: Vec<bool>,
    spawned: Vec<bool>,
    stopped: Vec<bool>,
    mem: [u64; NPL],
    view: Vec<[u64; NPL]>,
    vc: Vec<[u32; MAXC]>,
    lock_writer: [Option<usize>; NLOCK],
    lock_readers: [u8; NLOCK],
    lock_snap_vc: Vec<[u32; MAXC]>,
    lock_snap_mem: Vec<[u64; NPL]>,
    lock_snap_valid: [bool; NLOCK],
    at_global: [u64; NAT],
    at_view: Vec<[u64; NAT]>,
    at_snap_vc: Vec<[u32; MAXC]>,
    at_snap_mem: Vec<[u64; NPL]>,
    at_snap_val: [u64; NAT],
    at_snap_valid: [bool; NAT],
    last_rel_vc: [u32; MAXC],
    last_rel_mem: [u64; NPL],
    fence_snap: Vec<Option<([u32; MAXC], [u64; NPL])>>,
    wake_flag: Vec<bool>,
    fifo: Vec<u64>,
    pics: Vec<i64>, // holder: -2 freed, -1 newest, >=0 ctx*4+temp
    newest_pic: Option<usize>,
    common_ref: i64,
    pc_owner: [Option<usize>; MAXC],
    held: Vec<Vec<(usize, Mode)>>,
    tval: Vec<[u64; 4]>,
    tok: Vec<[bool; 4]>,
    tpic: Vec<[i64; 4]>,
    job_idx: [u64; MAXC],
    spin_steps: [u64; MAXC],
    wr_ctx: [i64; NPL],
    wr_vc: Vec<[u32; MAXC]>,
    rd_vc: Vec<[u32; MAXC]>, // per place: joined vc of readers (per place max), plus per ctx below
    rd_by: Vec<Vec<[u32; MAXC]>>,
    finding: Option<String>,
    steps_taken: usize,
}

impl State {
    fn new(steps_len: &[usize], kinds: &[CtxKind]) -> State {
        let n = steps_len.len();
        let mut mem = [0u64; NPL];
        mem[P_SLOT] = UNINIT;
        for i in 0..4 {
            mem[P_RING + i] = UNINIT;
        }
        let mut s = State {
            pc: vec![0; n],
            ended: vec![false; n],
            spawned: vec![true; n],
            stopped: vec![false; n],
            mem,
            view: vec![mem; n],
            vc: vec![[0; MAXC]; n],
            lock_writer: [None; NLOCK],
            lock_readers: [0; NLOCK],
            lock_snap_vc: vec![[0; MAXC]; NLOCK],
            lock_snap_mem: vec![[0u64; NPL]; NLOCK],
            lock_snap_valid: [false; NLOCK],
            at_global: [0; NAT],
            at_view: vec![[0; NAT]; n],
            at_snap_vc: vec![[0; MAXC]; NAT],
            at_snap_mem: vec![[0u64; NPL]; NAT],
            at_snap_val: [0; NAT],
            at_snap_valid: [false; NAT],
            last_rel_vc: [0; MAXC],
            last_rel_mem: mem,
            fence_snap: vec![None; n],
            wake_flag: vec![false; n],
            fifo: vec![],
            pics: vec![],
            newest_pic: None,
            common_ref: 0,
            pc_owner: [None; MAXC],
            held: vec![vec![]; n],
            tval: vec![[0; 4]; n],
            tok: vec![[false; 4]; n],
            tpic: vec![[-1; 4]; n],
            job_idx: [0; MAXC],
            spin_steps: [0; MAXC],
            wr_ctx: [-1; NPL],
            wr_vc: vec![[0; MAXC]; NPL],
            rd_vc: vec![[0; MAXC]; NPL],
            rd_by: vec![vec![[0; MAXC]; n]; NPL],
            finding: None,
            steps_taken: 0,
        };
        for (i, k) in kinds.iter().enumerate() {
            if matches!(k, CtxKind::JobBump | CtxKind::JobCommon | CtxKind::Task) {
                s.spawned[i] = false;
            }
        }
        s
    }

    fn tick(&mut self, c: usize) {
        self.vc[c][c] = self.vc[c][c].saturating_add(1);
    }

    fn join_vc(&mut self, c: usize, other: &[u32; MAXC]) {
        for i in 0..MAXC {
            self.vc[c][i] = self.vc[c][i].max(other[i]);
        }
    }

    fn hb_before(a: &[u32; MAXC], b: &[u32; MAXC]) -> bool {
        (0..MAXC).all(|i| a[i] <= b[i])
    }

    fn flag(&mut self, msg: String) {
        if self.finding.is_none() {
            self.finding = Some(msg);
        }
    }

    fn holds_spin(&self, c: usize) -> bool {
        self.held[c].iter().any(|(l, _)| {
            matches!(LockId::from_idx(*l).kind(), LockKind::Spin)
        })
    }

    fn place_write(&mut self, c: usize, p: usize, val: u64, set: bool, inc: u64) {
        self.tick(c);
        if self.holds_spin(c) {
            self.spin_steps[c] += 1;
            if self.spin_steps[c] > 100_000 {
                self.flag(format!("ctx{c}: more than 100000 steps under a spinning lock"));
            }
        }
        let w = self.wr_ctx[p];
        if w >= 0 && w as usize != c && !Self::hb_before(&self.wr_vc[p].clone(), &self.vc[c].clone()) {
            let ovc = self.wr_vc[p];
            let _ = ovc;
            self.flag(format!("ctx{c} writes place {p} without an order after ctx{w}"));
        }
        for o in 0..self.rd_by[p].len() {
            if o != c {
                let rvc = self.rd_by[p][o];
                if rvc.iter().any(|x| *x != 0) && !Self::hb_before(&rvc, &self.vc[c]) {
                    self.flag(format!("ctx{c} writes place {p} without an order after ctx{o} read it"));
                }
            }
        }
        if set {
            self.mem[p] = val;
        } else {
            self.mem[p] = self.mem[p].wrapping_add(inc);
        }
        self.view[c][p] = self.mem[p];
        self.wr_ctx[p] = c as i64;
        self.wr_vc[p] = self.vc[c];
    }

    fn place_read(&mut self, c: usize, p: usize, expect: bool) -> u64 {
        self.tick(c);
        if self.holds_spin(c) {
            self.spin_steps[c] += 1;
            if self.spin_steps[c] > 100_000 {
                self.flag(format!("ctx{c}: more than 100000 steps under a spinning lock"));
            }
        }
        let w = self.wr_ctx[p];
        if w >= 0 && w as usize != c && !Self::hb_before(&self.wr_vc[p].clone(), &self.vc[c].clone()) {
            self.flag(format!("ctx{c} reads place {p} without an order after ctx{w} wrote it"));
        }
        self.rd_by[p][c] = self.vc[c];
        for i in 0..MAXC {
            self.rd_vc[p][i] = self.rd_vc[p][i].max(self.vc[c][i]);
        }
        let v = self.view[c][p];
        if expect && v == UNINIT {
            self.flag(format!("ctx{c} reads place {p} before any value was there"));
        }
        v
    }

    fn sync_from(&mut self, c: usize, vc: &[u32; MAXC], mem: &[u64; NPL]) {
        self.join_vc(c, vc);
        self.view[c] = *mem;
    }

    fn publish_release(&mut self, c: usize, at: usize, val: u64) {
        self.at_snap_vc[at] = self.vc[c];
        self.at_snap_mem[at] = self.mem;
        self.at_snap_val[at] = val;
        self.at_snap_valid[at] = true;
        self.last_rel_vc = self.vc[c];
        self.last_rel_mem = self.mem;
    }
}

impl LockId {
    fn from_idx(i: usize) -> LockId {
        match i {
            0 => LockId::La,
            1 => LockId::Lb,
            2 => LockId::Lc,
            3 => LockId::Spin1,
            4 => LockId::Spin2,
            5 => LockId::Irq,
            6 => LockId::Rd,
            7 => LockId::Out,
            _ => LockId::QueueL,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Action {
    Step,
    Timeout,
}

fn cond_ok(s: &State, c: usize, cond: Cond) -> bool {
    match cond {
        Cond::Always => true,
        Cond::CasOk(t) => s.tok[c][t as usize],
        Cond::TempEq(t, v) => s.tval[c][t as usize] == v,
        Cond::RingNotFull { t, h } => s.tval[c][t as usize].wrapping_sub(s.tval[c][h as usize]) != 4,
        Cond::RingNotEmpty { t, h } => s.tval[c][t as usize] != s.tval[c][h as usize],
    }
}

fn can_acquire(s: &State, lock: LockId, mode: Mode) -> bool {
    let l = lock.idx();
    match mode {
        Mode::Write => s.lock_writer[l].is_none() && s.lock_readers[l] == 0,
        Mode::Read => s.lock_writer[l].is_none(),
    }
}

fn pred_true(s: &State, pred: Pred) -> bool {
    match pred {
        Pred::CountGt0 => s.mem[P_QCOUNT] > 0,
        Pred::CountLt4 => s.mem[P_QCOUNT] < 4,
    }
}

fn actions_for(s: &State, p: &Prog, c: usize) -> Vec<Action> {
    if s.ended[c] || !s.spawned[c] {
        return vec![];
    }
    let steps = &p.ctxs[c].steps;
    if s.pc[c] >= steps.len() {
        return vec![];
    }
    let step = &steps[s.pc[c]];
    if !cond_ok(s, c, step.cond) {
        return vec![Action::Step];
    }
    match &step.k {
        StepKind::LockAcquire { lock, mode } => {
            if can_acquire(s, *lock, *mode) { vec![Action::Step] } else { vec![] }
        }
        StepKind::PcAcquire => {
            if s.pc_owner[c].is_none() { vec![Action::Step] } else { vec![] }
        }
        StepKind::LockWhen { lock, pred, .. } => {
            if s.stopped[c] {
                vec![Action::Timeout]
            } else if pred_true(s, *pred) && can_acquire(s, *lock, Mode::Write) {
                vec![Action::Step]
            } else {
                vec![Action::Timeout]
            }
        }
        StepKind::WaitWhile { at, val } => {
            if s.stopped[c] {
                vec![Action::Timeout]
            } else if s.at_global[at.idx()] != *val || s.wake_flag[c] {
                vec![Action::Step, Action::Timeout]
            } else {
                vec![Action::Timeout]
            }
        }
        StepKind::FifoPush { wait, .. } => {
            if s.fifo.len() < 4 {
                vec![Action::Step]
            } else if *wait {
                vec![Action::Timeout]
            } else {
                vec![Action::Step]
            }
        }
        StepKind::FifoPop { wait, .. } => {
            if !s.fifo.is_empty() {
                vec![Action::Step]
            } else if *wait {
                vec![Action::Timeout]
            } else {
                vec![Action::Step]
            }
        }
        StepKind::JoinWait { target } => {
            if *target < s.ended.len() && s.ended[*target] { vec![Action::Step] } else { vec![] }
        }
        StepKind::ScopeWait { targets } => {
            if targets.iter().all(|t| s.ended[*t]) { vec![Action::Step] } else { vec![] }
        }
        _ => vec![Action::Step],
    }
}

fn place_of(s: &State, c: usize, sel: PlaceSel) -> usize {
    match sel {
        PlaceSel::Fixed(p) => p,
        PlaceSel::RingSlot(t) => P_RING + (s.tval[c][t as usize] % 4) as usize,
        PlaceSel::SplitIdx => P_XS + (s.job_idx[c] % 4) as usize,
        PlaceSel::PcSelf => P_PC + c,
    }
}

fn src_val(s: &State, c: usize, src: Src) -> u64 {
    match src {
        Src::Const(v) => v,
        Src::TempPlus1(t) => s.tval[c][t as usize].wrapping_add(1),
    }
}

fn acquire_lock(s: &mut State, c: usize, lock: LockId, mode: Mode) {
    s.tick(c);
    let l = lock.idx();
    match mode {
        Mode::Write => s.lock_writer[l] = Some(c),
        Mode::Read => s.lock_readers[l] += 1,
    }
    s.held[c].push((l, mode));
    if s.lock_snap_valid[l] {
        let vc = s.lock_snap_vc[l];
        let mem = s.lock_snap_mem[l];
        s.sync_from(c, &vc, &mem);
    }
}

fn release_lock(s: &mut State, c: usize, lock: LockId, mode: Mode) {
    s.tick(c);
    let l = lock.idx();
    match mode {
        Mode::Write => s.lock_writer[l] = None,
        Mode::Read => {
            if s.lock_readers[l] > 0 {
                s.lock_readers[l] -= 1;
            }
        }
    }
    s.held[c].retain(|(x, m)| !(*x == l && *m == mode));
    // A writer's release replaces the snapshot. A reader's release only joins its clock into it:
    // several readers run at once, and the last of them to leave must not erase the happens-before
    // of the others (or roll the memory view back to its own). The next writer synchronises with
    // every reader that released before its acquisition, which is exactly this join.
    if mode == Mode::Read && s.lock_snap_valid[l] {
        for i in 0..MAXC {
            s.lock_snap_vc[l][i] = s.lock_snap_vc[l][i].max(s.vc[c][i]);
            s.last_rel_vc[i] = s.last_rel_vc[i].max(s.vc[c][i]);
        }
    } else {
        s.lock_snap_vc[l] = s.vc[c];
        s.lock_snap_mem[l] = s.mem;
        s.lock_snap_valid[l] = true;
        s.last_rel_vc = s.vc[c];
        s.last_rel_mem = s.mem;
    }
}

fn atomic_sync_in(s: &mut State, c: usize, at: At) {
    let a = at.idx();
    if s.at_snap_valid[a] && s.at_snap_val[a] == s.at_global[a] {
        let vc = s.at_snap_vc[a];
        let mem = s.at_snap_mem[a];
        s.sync_from(c, &vc, &mem);
    }
}

fn exec(s: &mut State, p: &Prog, c: usize, action: Action) {
    let step = p.ctxs[c].steps[s.pc[c]].clone();
    s.steps_taken += 1;
    if !cond_ok(s, c, step.cond) {
        s.pc[c] += 1;
        return;
    }
    match (step.k, action) {
        (StepKind::PlainWriteAdd { place, inc }, _) => {
            let pl = place_of(s, c, place);
            s.place_write(c, pl, 0, false, inc);
        }
        (StepKind::PlainWriteSet { place, val }, _) => {
            let pl = place_of(s, c, place);
            s.place_write(c, pl, val, true, 0);
        }
        (StepKind::PlainRead { place, expect }, _) => {
            let pl = place_of(s, c, place);
            s.place_read(c, pl, expect);
        }
        (StepKind::LoopSteps { place, n }, _) => {
            s.tick(c);
            if s.holds_spin(c) {
                s.spin_steps[c] = s.spin_steps[c].saturating_add(n);
                if s.spin_steps[c] > 100_000 {
                    s.flag(format!("ctx{c}: more than 100000 steps under a spinning lock"));
                }
            }
            if let Some(pl) = place {
                s.place_write(c, pl, 0, false, n);
            }
        }
        (StepKind::LockAcquire { lock, mode }, _) => acquire_lock(s, c, lock, mode),
        (StepKind::LockRelease { lock, mode }, _) => release_lock(s, c, lock, mode),
        (StepKind::TryLock { lock, skip }, _) => {
            if can_acquire(s, lock, Mode::Write) {
                acquire_lock(s, c, lock, Mode::Write);
            } else {
                s.tick(c);
                s.pc[c] += skip;
            }
        }
        (StepKind::LockWhen { lock, .. }, Action::Step) => acquire_lock(s, c, lock, Mode::Write),
        (StepKind::LockWhen { skip, .. }, Action::Timeout) => {
            s.tick(c);
            s.pc[c] += skip;
        }
        (StepKind::PcAcquire, _) => {
            s.tick(c);
            s.pc_owner[c] = Some(c);
        }
        (StepKind::PcRelease, _) => {
            s.tick(c);
            s.pc_owner[c] = None;
        }
        (StepKind::AtomicLoad { at, order, dest }, _) => {
            s.tick(c);
            let a = at.idx();
            let v = if order.acquires() {
                atomic_sync_in(s, c, at);
                let g = s.at_global[a];
                s.at_view[c][a] = g;
                g
            } else {
                s.at_view[c][a]
            };
            s.tval[c][dest as usize] = v;
        }
        (StepKind::AtomicStore { at, order, src }, _) => {
            s.tick(c);
            let a = at.idx();
            let v = src_val(s, c, src);
            s.at_global[a] = v;
            s.at_view[c][a] = v;
            if order.releases() {
                s.publish_release(c, a, v);
            } else if let Some((fvc, fmem)) = s.fence_snap[c].clone() {
                s.at_snap_vc[a] = fvc;
                s.at_snap_mem[a] = fmem;
                s.at_snap_val[a] = v;
                s.at_snap_valid[a] = true;
            }
        }
        (StepKind::AtomicRMW { at, kind, order, val, exp, tok, found }, _) => {
            s.tick(c);
            let a = at.idx();
            let cur = s.at_global[a];
            if order.acquires() {
                atomic_sync_in(s, c, at);
            }
            match kind {
                RmwKind::FetchAdd | RmwKind::FetchSub => {
                    let new = if kind == RmwKind::FetchAdd { cur.wrapping_add(val) } else { cur.wrapping_sub(val) };
                    s.at_global[a] = new;
                    s.at_view[c][a] = new;
                    s.tval[c][found as usize] = cur;
                    if order.releases() {
                        s.publish_release(c, a, new);
                    }
                }
                RmwKind::Swap => {
                    s.at_global[a] = val;
                    s.at_view[c][a] = val;
                    s.tval[c][found as usize] = cur;
                    if order.releases() {
                        s.publish_release(c, a, val);
                    }
                }
                RmwKind::Cas | RmwKind::CasWeak => {
                    let ok = cur == exp;
                    s.tok[c][tok as usize] = ok;
                    s.tval[c][found as usize] = cur;
                    if ok {
                        s.at_global[a] = val;
                        s.at_view[c][a] = val;
                        if order.releases() {
                            s.publish_release(c, a, val);
                        }
                    } else if order.acquires() {
                        s.at_view[c][a] = cur;
                    }
                }
            }
        }
        (StepKind::Fence { order }, _) => {
            s.tick(c);
            if order.releases() {
                let vc = s.vc[c];
                let mem = s.mem;
                s.fence_snap[c] = Some((vc, mem));
                s.last_rel_vc = vc;
                s.last_rel_mem = mem;
            }
            if order.acquires() {
                let vc = s.last_rel_vc;
                let mem = s.last_rel_mem;
                s.sync_from(c, &vc, &mem);
            }
        }
        (StepKind::WaitWhile { .. }, Action::Step) => {
            s.tick(c);
            s.wake_flag[c] = false;
        }
        (StepKind::WaitWhile { .. }, Action::Timeout) => {
            s.tick(c);
        }
        (StepKind::Wake { at, count }, _) => {
            // A wake reaches only contexts already waiting on this atomic with this value;
            // a wake with nobody waiting is lost (the value check in `wait_while` is the
            // other way a waiter proceeds).
            s.tick(c);
            let mut room = count;
            for c2 in 0..p.ctxs.len() {
                if room == 0 {
                    break;
                }
                if s.ended[c2] || s.wake_flag[c2] || s.pc[c2] >= p.ctxs[c2].steps.len() {
                    continue;
                }
                if let StepKind::WaitWhile { at: wat, val } = &p.ctxs[c2].steps[s.pc[c2]].k {
                    if *wat == at && s.at_global[at.idx()] == *val {
                        s.wake_flag[c2] = true;
                        room -= 1;
                    }
                }
            }
        }
        (StepKind::Sleep { fail_to }, _) => {
            // A stopped task leaves by its failing way from a wait: its guards are given
            // back and its `defer else` runs, as for `fail`.
            if s.stopped[c] {
                let held = std::mem::take(&mut s.held[c]);
                for (l, mode) in held.iter().rev() {
                    let lock = LockId::from_idx(*l);
                    release_lock(s, c, lock, *mode);
                }
                if s.pc_owner[c].is_some() {
                    s.pc_owner[c] = None;
                }
                s.pc[c] = fail_to;
                s.tok[c] = [false; 4];
                return;
            }
            s.tick(c);
        }
        (StepKind::FifoPush { wait, val }, Action::Step) => {
            s.tick(c);
            if s.fifo.len() < 4 {
                s.fifo.push(val);
            } else if wait {
                // Enabled only when there is room; a timeout is the other action.
            }
        }
        (StepKind::FifoPush { .. }, Action::Timeout) => {
            s.tick(c);
        }
        (StepKind::FifoPop { dest, .. }, Action::Step) => {
            s.tick(c);
            if !s.fifo.is_empty() {
                let v = s.fifo.remove(0);
                s.tval[c][dest as usize] = v;
            }
        }
        (StepKind::FifoPop { .. }, Action::Timeout) => {
            s.tick(c);
        }
        (StepKind::ChanSend, _) => {
            s.tick(c);
        }
        (StepKind::OwnerMake { temp }, _) => {
            s.tick(c);
            let id = s.pics.len();
            s.pics.push((c * 4 + temp as usize) as i64);
            s.tpic[c][temp as usize] = id as i64;
        }
        (StepKind::OwnerSwap { temp_in, temp_out, fetch_none, .. }, _) => {
            s.tick(c);
            let in_pic: Option<usize> = if fetch_none {
                None
            } else {
                let id = s.tpic[c][temp_in as usize];
                if id < 0 || s.pics[id as usize] != (c * 4 + temp_in as usize) as i64 {
                    s.flag(format!("ctx{c}: swaps an owner it does not hold"));
                    None
                } else {
                    s.pics[id as usize] = -1;
                    s.tpic[c][temp_in as usize] = -1;
                    Some(id as usize)
                }
            };
            let old = s.newest_pic;
            s.newest_pic = in_pic;
            match old {
                Some(id) => {
                    s.pics[id] = (c * 4 + temp_out as usize) as i64;
                    s.tpic[c][temp_out as usize] = id as i64;
                }
                None => s.tpic[c][temp_out as usize] = -1,
            }
        }
        (StepKind::OwnerFree { temp }, _) => {
            s.tick(c);
            let id = s.tpic[c][temp as usize];
            if id >= 0 {
                if s.pics[id as usize] != (c * 4 + temp as usize) as i64 {
                    s.flag(format!("ctx{c}: frees an owner held elsewhere (doubled owner)"));
                } else {
                    s.pics[id as usize] = -2;
                }
                s.tpic[c][temp as usize] = -1;
            }
        }
        (StepKind::OwnerRead { temp }, _) => {
            s.tick(c);
            let id = s.tpic[c][temp as usize];
            if id < 0 || s.pics[id as usize] != (c * 4 + temp as usize) as i64 {
                s.flag(format!("ctx{c}: uses an owner after its end"));
            }
        }
        (StepKind::CommonCreate, _) => {
            s.tick(c);
            s.common_ref = 1;
        }
        (StepKind::CommonAnother { temp }, _) => {
            s.tick(c);
            s.common_ref += 1;
            s.tok[c][temp as usize] = true;
        }
        (StepKind::CommonRead { temp, idx }, _) => {
            if !s.tok[c][temp as usize] || s.common_ref <= 0 {
                s.flag(format!("ctx{c}: reads common memory after its last owner ended"));
            }
            s.place_read(c, P_COMMON + (idx % 4) as usize, false);
        }
        (StepKind::CommonFree { temp }, _) => {
            s.tick(c);
            if s.tok[c][temp as usize] {
                s.common_ref -= 1;
                s.tok[c][temp as usize] = false;
            }
        }
        (StepKind::CommonFreeHost, _) => {
            s.tick(c);
            s.common_ref -= 1;
        }
        (StepKind::SpawnMark { targets, spawn_idx, var_idx }, _) => {
            s.tick(c);
            for (i, t) in targets.iter().enumerate() {
                s.spawned[*t] = true;
                let vc = s.vc[c];
                s.join_vc(*t, &vc);
                s.view[*t] = s.mem;
                s.job_idx[*t] = if var_idx {
                    (s.tval[c][0].wrapping_add(spawn_idx.get(i).copied().unwrap_or(0))) % 4
                } else {
                    spawn_idx.get(i).copied().unwrap_or(0) % 4
                };
            }
        }
        (StepKind::JoinWait { target }, _) => {
            s.tick(c);
            if target < s.vc.len() {
                let vc = s.vc[target];
                let mem = s.mem;
                s.sync_from(c, &vc, &mem);
            }
        }
        (StepKind::ScopeWait { .. }, _) => {
            s.tick(c);
            s.view[c] = s.mem;
        }
        (StepKind::TaskStop { target }, _) => {
            s.tick(c);
            if target < s.stopped.len() {
                s.stopped[target] = true;
            }
        }
        (StepKind::TaskDetach { .. }, _) => {
            s.tick(c);
        }
        (StepKind::FailExit { to }, _) => {
            let held = std::mem::take(&mut s.held[c]);
            for (l, mode) in held.iter().rev() {
                let lock = LockId::from_idx(*l);
                release_lock(s, c, lock, *mode);
            }
            if s.pc_owner[c].is_some() {
                s.pc_owner[c] = None;
            }
            s.pc[c] = to;
            s.tok[c] = [false; 4];
            return;
        }
        (StepKind::JumpTo { to }, _) => {
            s.pc[c] = to;
            return;
        }
        (StepKind::EndCtx, _) => {
            s.ended[c] = true;
            s.pc[c] += 1;
            return;
        }
    }
    s.pc[c] += 1;
}

fn terminal_finding(s: &State, p: &Prog) -> Option<String> {
    if s.finding.is_some() {
        return s.finding.clone();
    }
    if s.ended.iter().all(|e| *e) {
        for (i, h) in s.pics.iter().enumerate() {
            if *h >= 0 {
                return Some(format!("owner {i} is lost: its context ended holding it"));
            }
        }
        return None;
    }
    for c in 0..p.ctxs.len() {
        if !s.ended[c] && !actions_for(s, p, c).is_empty() {
            return None;
        }
    }
    for c in 0..p.ctxs.len() {
        if s.ended[c] {
            continue;
        }
        if s.pc[c] >= p.ctxs[c].steps.len() {
            continue;
        }
        let step = &p.ctxs[c].steps[s.pc[c]];
        let why = match step.k {
            StepKind::LockAcquire { lock, .. } => {
                let l = lock.idx();
                match s.lock_writer[l] {
                    Some(o) => format!("ctx{c} waits for lock {} held by ctx{o}", lock.spelling()),
                    None => format!("ctx{c} waits for readers of lock {}", lock.spelling()),
                }
            }
            StepKind::PcAcquire => format!("ctx{c} waits for its per-context place held by itself"),
            StepKind::JoinWait { target } => format!("ctx{c} waits for the end of ctx{target}, which does not end"),
            StepKind::ScopeWait { .. } => format!("ctx{c} waits for its scope jobs, which do not end"),
            _ => format!("ctx{c} does not move"),
        };
        return Some(format!("deadlock: {why}"));
    }
    Some("deadlock".to_string())
}

fn state_key(s: &State) -> Vec<u64> {
    let mut k: Vec<u64> = vec![];
    k.extend(s.pc.iter().map(|x| *x as u64));
    k.extend(s.ended.iter().map(|x| u64::from(*x)));
    k.extend(s.spawned.iter().map(|x| u64::from(*x)));
    k.extend(s.stopped.iter().map(|x| u64::from(*x)));
    k.extend(s.lock_writer.iter().map(|x| x.map_or(99, |v| v as u64)));
    k.extend(s.lock_readers.iter().map(|x| *x as u64));
    k.extend(s.lock_snap_valid.iter().map(|x| u64::from(*x)));
    k.extend(s.at_global.iter().copied());
    for v in &s.at_view {
        k.extend(v.iter().copied());
    }
    k.extend(s.wake_flag.iter().map(|x| u64::from(*x)));
    k.extend(s.mem.iter().copied());
    for v in &s.view {
        k.extend(v.iter().copied());
    }
    for v in &s.vc {
        k.extend(v.iter().map(|x| *x as u64));
    }
    k.extend(s.fifo.iter().copied());
    k.push(s.fifo.len() as u64);
    k.extend(s.pics.iter().map(|x| (*x + 3) as u64));
    k.push(s.newest_pic.map_or(99, |v| v as u64));
    k.push((s.common_ref + 3) as u64);
    k.extend(s.pc_owner.iter().map(|x| x.map_or(99, |v| v as u64)));
    for v in &s.tval {
        k.extend(v.iter().copied());
    }
    for v in &s.tok {
        k.extend(v.iter().map(|x| u64::from(*x)));
    }
    for v in &s.tpic {
        k.extend(v.iter().map(|x| (*x + 3) as u64));
    }
    k.extend(s.job_idx.iter().copied());
    k.extend(s.spin_steps.iter().map(|x| (*x).min(100_001)));
    k
}

fn explore_dfs(p: &Prog) -> Option<String> {
    let kinds: Vec<CtxKind> = p.ctxs.iter().map(|c| c.kind).collect();
    let lens: Vec<usize> = p.ctxs.iter().map(|c| c.steps.len()).collect();
    let init = State::new(&lens, &kinds);
    let mut stack = vec![init];
    let mut seen: HashSet<Vec<u64>> = HashSet::new();
    let mut budget = 80_000usize;
    while let Some(s) = stack.pop() {
        if let Some(f) = terminal_finding(&s, p) {
            return Some(f);
        }
        let key = state_key(&s);
        if !seen.insert(key) {
            continue;
        }
        if budget == 0 {
            return None;
        }
        budget -= 1;
        for c in 0..p.ctxs.len() {
            for a in actions_for(&s, p, c) {
                let mut next = s.clone();
                exec(&mut next, p, c, a);
                if let Some(f) = &next.finding {
                    return Some(f.clone());
                }
                stack.push(next);
            }
        }
    }
    None
}

fn run_random(p: &Prog, rng: &mut Rng) -> Option<String> {
    let kinds: Vec<CtxKind> = p.ctxs.iter().map(|c| c.kind).collect();
    let lens: Vec<usize> = p.ctxs.iter().map(|c| c.steps.len()).collect();
    let mut s = State::new(&lens, &kinds);
    for _ in 0..4000 {
        if s.finding.is_some() {
            return s.finding.clone();
        }
        if s.ended.iter().all(|e| *e) {
            return terminal_finding(&s, p);
        }
        let mut acts: Vec<(usize, Action)> = vec![];
        for c in 0..p.ctxs.len() {
            for a in actions_for(&s, p, c) {
                acts.push((c, a));
            }
        }
        if acts.is_empty() {
            return terminal_finding(&s, p);
        }
        let (c, a) = acts[rng.to(acts.len())];
        exec(&mut s, p, c, a);
        if s.finding.is_some() {
            return s.finding.clone();
        }
    }
    None
}

fn schedules_arg() -> usize {
    std::env::var("RACEFUZZ_SCHED").ok().and_then(|v| v.parse().ok()).unwrap_or(48)
}

pub fn replay(p: &Prog) -> Vec<String> {
    let mut out = vec![];
    if p.total_steps() <= 18 {
        if let Some(f) = explore_dfs(p) {
            out.push(f);
            return out;
        }
        // Exhaustive search found nothing (or ran out of budget): still sample a few.
        let mut rng = Rng(p.seed ^ 0x5eed);
        for _ in 0..8 {
            if let Some(f) = run_random(p, &mut rng) {
                out.push(f);
                break;
            }
        }
        return out;
    }
    let mut rng = Rng(p.seed ^ 0x5eed);
    for _ in 0..schedules_arg() {
        if let Some(f) = run_random(p, &mut rng) {
            out.push(f);
            break;
        }
    }
    out
}

// ---------------- generation ----------------

fn rand_order_load(rng: &mut Rng) -> Order {
    match rng.to(10) {
        0..=4 => Order::Relaxed,
        5..=7 => Order::Acquire,
        _ => Order::Seq,
    }
}

fn rand_order_store(rng: &mut Rng) -> Order {
    match rng.to(10) {
        0..=3 => Order::Relaxed,
        4..=7 => Order::Release,
        _ => Order::Seq,
    }
}

fn rand_order_rmw(rng: &mut Rng) -> Order {
    match rng.to(10) {
        0..=3 => Order::Relaxed,
        4..=6 => Order::AcqRel,
        7..=8 => Order::Acquire,
        _ => Order::Seq,
    }
}

fn rand_lock(rng: &mut Rng) -> LockId {
    match rng.to(9) {
        0 => LockId::La,
        1 => LockId::La,
        2 => LockId::Lb,
        3 => LockId::Lb,
        4 => LockId::Lc,
        5 => LockId::Spin1,
        6 => LockId::Irq,
        7 => LockId::Rd,
        _ => LockId::Out,
    }
}

fn put_variant(rng: &mut Rng) -> PutVar {
    match rng.to(100) {
        0..=74 => PutVar::Ok,
        75..=80 => PutVar::Early,
        81..=85 => PutVar::RelaxedCas,
        86..=90 => PutVar::RelaxedStore,
        91..=93 => PutVar::Seq,
        94..=96 => PutVar::AcqRelCas,
        _ => PutVar::FencePut,
    }
}

fn get_variant(rng: &mut Rng) -> GetVar {
    match rng.to(100) {
        0..=74 => GetVar::Ok,
        75..=80 => GetVar::Early,
        81..=87 => GetVar::RelaxedLoad,
        88..=90 => GetVar::SeqLoad,
        91..=92 => GetVar::AcquireLoad,
        _ => GetVar::FenceGet,
    }
}

fn show_variant(rng: &mut Rng) -> ShowVar {
    match rng.to(100) {
        0..=74 => ShowVar::Ok,
        75..=84 => ShowVar::Seq,
        85..=92 => ShowVar::Relaxed,
        _ => ShowVar::Acquire,
    }
}

fn lock_chain_index(l: LockId) -> usize {
    match l {
        LockId::La => 0,
        LockId::Lb => 1,
        LockId::Lc => 2,
        LockId::Spin1 => 3,
        LockId::Spin2 => 4,
        LockId::Irq => 5,
        LockId::Rd => 6,
        LockId::Out => 7,
        LockId::QueueL => 8,
    }
}

fn gen_body(rng: &mut Rng, lock: LockId, read: bool, depth: usize) -> Vec<Op> {
    let n = 1 + rng.to(2);
    let mut body = vec![];
    for _ in 0..n {
        let roll = rng.to(100);
        if roll < 45 {
            // A reading guard writes nothing.
            body.push(if read { Op::GuardRead } else { Op::GuardAdd });
        } else if roll < 60 {
            body.push(Op::GuardRead);
        } else if roll < 75 {
            body.push(Op::AtomicLoad { at: At::Tick, order: rand_order_load(rng) });
        } else if roll < 85 && depth == 0 {
            // Usually a later lock in the declared order, sometimes any (against the order).
            let inner = if rng.to(100) < 85 {
                let later: Vec<LockId> = [LockId::Lb, LockId::Lc, LockId::Spin1, LockId::Spin2, LockId::Irq, LockId::Rd, LockId::Out]
                    .into_iter()
                    .filter(|l| lock_chain_index(*l) > lock_chain_index(lock))
                    .collect();
                if later.is_empty() { rand_lock(rng) } else { rng.of(&later) }
            } else {
                rand_lock(rng)
            };
            let iread = inner == LockId::Rd && rng.to(2) == 0;
            body.push(Op::Lock { lock: inner, read: iread, body: vec![if iread { Op::GuardRead } else { Op::GuardAdd }] });
        } else if roll < 92 && lock.is_cell() && !read {
            body.push(Op::DeferInLock { inner: vec![Op::GuardAdd] });
        } else if roll < 96 {
            body.push(Op::AtomicStore { at: At::Flag, order: rand_order_store(rng), val: 1 });
        } else {
            body.push(if read { Op::GuardRead } else { Op::GuardAdd });
        }
    }
    body
}

fn gen_op(rng: &mut Rng) -> Op {
    // The newer shapes, each with its good and bad variant beside it.
    if rng.to(100) < 6 {
        return match rng.to(14) {
            0 => {
                if rng.to(2) == 0 {
                    Op::RwUpgrade
                } else {
                    Op::Lock { lock: LockId::Rd, read: true, body: vec![Op::GuardRead] }
                }
            }
            1 => {
                if rng.to(2) == 0 {
                    Op::LockWhenNoDeadline { body: vec![Op::GuardAdd] }
                } else {
                    Op::LockWhen { pred: Pred::CountGt0, body: vec![Op::GuardRead, Op::GuardAdd] }
                }
            }
            2 => Op::WakeStoreBack,
            3 => Op::StoreWake,
            4 => {
                if rng.to(2) == 0 {
                    Op::WaitReadPlain
                } else {
                    Op::SlotGet { variant: GetVar::Ok }
                }
            }
            5 => Op::SeqWrite { val: 1 + rng.to(8) as u64 },
            6 => {
                if rng.to(2) == 0 {
                    Op::SeqRead { order: if rng.to(2) == 0 { Order::Relaxed } else { Order::Acquire } }
                } else {
                    Op::SeqWrite { val: 1 + rng.to(8) as u64 }
                }
            }
            7 => Op::WideLoad { order: rand_order_load(rng) },
            8 => Op::WideStore { order: rand_order_store(rng), val: 1 + rng.to(3) as u64 },
            9 => Op::WideCas { order: rand_order_rmw(rng) },
            10 => Op::FailInLock { lock: if rng.to(2) == 0 { LockId::La } else { LockId::Lb } },
            11 => Op::PcFail,
            12 => Op::GuardAfterEnd,
            _ => Op::GuardAliased,
        };
    }
    if rng.to(100) < 1 {
        return Op::IrqLockSleep;
    }
    let roll = rng.to(100);
    match roll {
        0..=17 => {
            let lock = rand_lock(rng);
            let read = lock == LockId::Rd && rng.to(2) == 0;
            let body = gen_body(rng, lock, read, 0);
            Op::Lock { lock, read, body }
        }
        18..=22 => Op::LockLoop { lock: rand_lock(rng), iters: 2 + rng.to(3) as u32 },
        23..=25 => Op::TryLock { lock: match rng.to(4) { 0 => LockId::La, 1 => LockId::Spin1, 2 => LockId::Out, _ => LockId::Lb } },
        26..=33 => {
            let at = if rng.to(2) == 0 { At::Tick } else { At::Flag };
            match rng.to(4) {
                0 => Op::AtomicLoad { at, order: rand_order_load(rng) },
                1 => Op::AtomicStore { at, order: rand_order_store(rng), val: 1 + rng.to(3) as u64 },
                2 => {
                    let kind = match rng.to(3) {
                        0 => RmwKind::FetchAdd,
                        1 => RmwKind::FetchSub,
                        _ => RmwKind::Swap,
                    };
                    Op::AtomicRMW { at, kind, order: rand_order_rmw(rng), val: 1 }
                }
                _ => {
                    let kind = if rng.to(2) == 0 { RmwKind::Cas } else { RmwKind::CasWeak };
                    Op::AtomicRMW { at, kind, order: rand_order_rmw(rng), val: 1 }
                }
            }
        }
        34..=36 => Op::WaitWhile { at: At::Tick, val: rng.to(2) as u64 },
        37..=39 => Op::Wake { at: At::Tick, count: 1 + rng.to(2) as u64 },
        40..=41 => Op::Sleep,
        42..=48 => Op::SlotPut { variant: put_variant(rng), val: 1 + rng.to(8) as u64 },
        49..=55 => Op::SlotGet { variant: get_variant(rng) },
        56..=59 => Op::RingPush { val: 1 + rng.to(8) as u64 },
        60..=63 => Op::RingPop,
        64..=66 => Op::FifoPush { wait: rng.to(2) == 0, val: 1 + rng.to(8) as u64 },
        67..=69 => Op::FifoPop { wait: rng.to(2) == 0 },
        70..=72 => Op::OwnerShow { variant: show_variant(rng), val: 1 + rng.to(8) as u64 },
        73..=74 => Op::OwnerFetch { variant: show_variant(rng) },
        75..=76 => {
            match rng.to(100) {
                0..=88 => Op::PcAdd,
                89..=94 => Op::PcNested,
                _ => Op::PcWait,
            }
        }
        77..=79 => {
            let pred = if rng.to(2) == 0 { Pred::CountGt0 } else { Pred::CountLt4 };
            let body = if pred == Pred::CountLt4 { vec![Op::GuardAdd] } else { vec![Op::GuardRead, Op::GuardAdd] };
            Op::LockWhen { pred, body }
        }
        80..=83 => {
            match rng.to(10) {
                0..=6 => Op::SpinFor { n: if rng.to(10) < 8 { 10 } else { 1000 } },
                7..=8 => Op::SpinDirect { n: if rng.to(100) < 85 { 10 } else { 1_000_000 } },
                _ => Op::SpinGeneric { n: if rng.to(100) < 85 { 10 } else { 1_000_000 } },
            }
        }
        84..=87 => {
            match rng.to(4) {
                0 => Op::GuardRecord,
                1 => Op::GuardGiven { wrong: LockId::La },
                2 => Op::GuardGiven { wrong: LockId::Lb },
                _ => Op::GuardRecordReadWrite,
            }
        }
        88..=90 => Op::DeferTop,
        91..=92 => Op::DeferElseWake,
        93..=95 => Op::ChanSend { val: 1 + rng.to(8) as u64 },
        96..=97 => Op::Fence { order: rand_order_rmw(rng) },
        _ => {
            if rng.to(100) < 25 {
                Op::OwnerReadAfterFree
            } else {
                Op::AtomicLoad { at: At::Tick, order: Order::Relaxed }
            }
        }
    }
}

pub fn gen_program(seed: u64) -> Prog {
    let mut rng = Rng(seed);
    let nw = 2 + rng.to(3); // 2..4 workers
    let mut p = Prog { seed, ctxs: vec![], has_irq: false };
    for _ in 0..nw {
        let count = if rng.to(100) < 65 { 1 } else { 2 };
        p.ctxs.push(Ctx { kind: CtxKind::Worker, count, ops: vec![], task_target: None, steps: vec![] });
    }
    let has_task = rng.to(100) < 25;
    let task_id: Option<usize> = if has_task {
        let id = p.ctxs.len();
        p.ctxs.push(Ctx { kind: CtxKind::Task, count: 0, ops: vec![], task_target: None, steps: vec![] });
        Some(id)
    } else {
        None
    };
    if rng.to(100) < 12 {
        p.has_irq = true;
        let mut irq_ops = vec![Op::Lock { lock: LockId::Irq, read: false, body: vec![Op::GuardAdd] }];
        match rng.to(10) {
            0 => irq_ops.push(Op::Sleep),
            1 => irq_ops.push(Op::PcAdd),
            2 => irq_ops.push(Op::Lock { lock: LockId::La, read: false, body: vec![Op::GuardAdd] }),
            3 => irq_ops.push(Op::Lock { lock: LockId::Spin1, read: false, body: vec![Op::GuardAdd] }),
            _ => {}
        }
        p.ctxs.push(Ctx { kind: CtxKind::IrqCtx, count: 0, ops: irq_ops, task_target: None, steps: vec![] });
    }
    let mut chain_used = false;
    let mut scope_used = false;
    for ci in 0..nw {
        let mut ops: Vec<Op> = vec![];
        let nops = 2 + rng.to(3);
        for _ in 0..nops {
            // Scope and join-chain are program-level shapes, at most once each.
            if ci == 0 && !scope_used && rng.to(100) < 10 {
                scope_used = true;
                let mut mode = match rng.to(10) {
                    0..=3 => ScopeMode::Distinct,
                    4..=5 => ScopeMode::Same,
                    6..=7 => ScopeMode::LoopSpawn,
                    8 => ScopeMode::VarIdx,
                    _ => ScopeMode::Common,
                };
                if has_task && mode == ScopeMode::Common {
                    // mk_common's else returns from the spawner, which would leak the task.
                    mode = ScopeMode::Distinct;
                }
                let njobs = match mode {
                    ScopeMode::Distinct | ScopeMode::LoopSpawn => 3,
                    ScopeMode::Same | ScopeMode::VarIdx | ScopeMode::Common => 2,
                };
                let mut jobs = vec![];
                for _ in 0..njobs {
                    let id = p.ctxs.len();
                    let kind = if mode == ScopeMode::Common { CtxKind::JobCommon } else { CtxKind::JobBump };
                    let jops = if mode == ScopeMode::Common { vec![Op::CommonJob] } else { vec![Op::SplitWrite] };
                    p.ctxs.push(Ctx { kind, count: 0, ops: jops, task_target: None, steps: vec![] });
                    jobs.push(id);
                }
                ops.push(Op::Scope { mode, jobs });
                continue;
            }
            if !chain_used && !(ci == 0 && has_task) && rng.to(100) < 3 {
                chain_used = true;
                let f = p.ctxs.len();
                let g = f + 1;
                p.ctxs.push(Ctx { kind: CtxKind::JoinF, count: 1, ops: vec![Op::JoinWaitBare { target: g }], task_target: None, steps: vec![] });
                p.ctxs.push(Ctx { kind: CtxKind::JoinG, count: 1, ops: vec![Op::Lock { lock: LockId::La, read: false, body: vec![Op::GuardAdd] }], task_target: None, steps: vec![] });
                if rng.to(2) == 0 {
                    ops.push(Op::JoinChain { lock: rand_lock(&mut rng), chain_f: f });
                } else {
                    ops.push(Op::JoinFree { chain: f });
                }
                continue;
            }
            let op = gen_op(&mut rng);
            let is_fail_next = matches!(op, Op::DeferElseWake);
            let fails_here = matches!(op, Op::FailInLock { .. } | Op::PcFail);
            ops.push(op);
            if fails_here {
                break;
            }
            if is_fail_next && rng.to(2) == 0 {
                ops.push(Op::Fail);
                break;
            }
        }
        if ci == 0 && task_id.is_some() {
            // An `else return` in the spawner would leak the started task; the defer else
            // beside the spawn covers only failing ways.
            for op in ops.iter_mut() {
                if matches!(op, Op::OwnerShow { .. } | Op::OwnerReadAfterFree) {
                    *op = Op::ChanSend { val: 1 };
                }
            }
        }
        // A task is consumed exactly once on the normal way; the defer else beside the spawn
        // (rendered, and in the exit steps) consumes it on a failing way.
        if ci == 0 {
            if let Some(t) = task_id {
                p.ctxs[ci].task_target = Some(t);
                let at = if ops.is_empty() { 0 } else { rng.to(ops.len() + 1) };
                let consume = match rng.to(3) {
                    0 => Op::TaskWaitC,
                    1 => Op::TaskStopC,
                    _ => Op::TaskDetachC,
                };
                ops.insert(at, consume);
            }
        }
        p.ctxs[ci].ops = ops;
    }
    if let Some(t) = task_id {
        let nops = 1 + rng.to(3);
        let mut tops = vec![];
        for _ in 0..nops {
            let op = gen_op(&mut rng);
            let fails_here = matches!(op, Op::FailInLock { .. } | Op::PcFail);
            tops.push(op);
            if fails_here {
                break;
            }
        }
        // A task does not spawn, scope or join the chain in these programs.
        tops.retain(|o| !matches!(o, Op::Scope { .. } | Op::JoinChain { .. } | Op::JoinFree { .. } | Op::TaskWaitC | Op::TaskStopC | Op::TaskDetachC));
        p.ctxs[t].ops = tops;
    }
    finalize(&mut p);
    p
}

// ---------------- rendering ----------------

fn ind(n: usize) -> String {
    "    ".repeat(n)
}

fn needs_until(ops: &[Op]) -> bool {
    ops.iter().any(|o| match o {
        Op::Lock { lock: LockId::Out, .. } => true,
        Op::LockLoop { lock: LockId::Out, .. } => true,
        Op::JoinChain { lock: LockId::Out, .. } => true,
        Op::LockWhen { .. } => true,
        Op::WaitWhile { .. } => true,
        Op::FifoPush { wait: true, .. } => true,
        Op::FifoPop { wait: true } => true,
        Op::Sleep | Op::PcWait | Op::WaitReadPlain | Op::IrqLockSleep => true,
        Op::Lock { body, .. } => needs_until(body),
        Op::DeferInLock { inner } => needs_until(inner),
        _ => false,
    })
}

fn guard_ref(lock: LockId, depth: usize) -> String {
    if lock.is_cell() || lock == LockId::QueueL {
        format!("g{depth}")
    } else {
        format!("*g{depth}")
    }
}

fn render_ops(ops: &[Op], out: &mut Vec<String>, d: usize, pidx: usize, guards: &[LockId], ctr: &mut u32) {
    for op in ops {
        render_op(op, out, d, pidx, guards, ctr);
        if matches!(op, Op::Fail) {
            break;
        }
    }
}

fn render_op(op: &Op, out: &mut Vec<String>, d: usize, pidx: usize, guards: &[LockId], ctr: &mut u32) {
    let p = ind(d);
    let guard = guards.last().copied().unwrap_or(LockId::La);
    // The guard of the k-th nested lock is named g{k}; rebinding g inside g is refused.
    let gdepth = guards.len().saturating_sub(1);
    let g = guard_ref(guard, gdepth);
    let self_g = format!("g{}", guards.len());
    let field = if guard == LockId::QueueL { "count" } else if guard.is_cell() { "v" } else { "" };
    let add = if field.is_empty() { format!("{g} +%= 1;") } else { format!("{g}.{field} +%= 1;") };
    let read = if field.is_empty() { format!("let _ = {g};") } else { format!("let _ = {g}.{field};") };
    match op {
        Op::Lock { lock, read: is_read, body } => {
            let call = match lock {
                LockId::Rd => {
                    if *is_read { "rdlock.read()".to_string() } else { "rdlock.write()".to_string() }
                }
                LockId::Out => "outlock.lock_until(until)".to_string(),
                l => format!("{}.lock()", l.spelling()),
            };
            out.push(format!("{p}with {self_g} = {call} {{"));
            let mut ng = guards.to_vec();
            ng.push(*lock);
            render_ops(body, out, d + 1, pidx, &ng, ctr);
            if *lock == LockId::Out {
                out.push(format!("{p}}} else {{ }}"));
            } else {
                out.push(format!("{p}}}"));
            }
        }
        Op::LockLoop { lock, iters } => {
            out.push(format!("{p}for _ in 0 ..< {iters} {{"));
            let call = if *lock == LockId::Rd { "rdlock.write()".to_string() } else if *lock == LockId::Out { "outlock.lock_until(until)".to_string() } else { format!("{}.lock()", lock.spelling()) };
            let inner_add = if lock.is_cell() || *lock == LockId::QueueL {
                format!("{self_g}.{} +%= 1;", if *lock == LockId::QueueL { "count" } else { "v" })
            } else {
                format!("*{self_g} +%= 1;")
            };
            if *lock == LockId::Out {
                out.push(format!("{}with {self_g} = {call} {{ {inner_add} }} else {{ }}", ind(d + 1)));
            } else {
                out.push(format!("{}with {self_g} = {call} {{ {inner_add} }}", ind(d + 1)));
            }
            out.push(format!("{p}}}"));
        }
        Op::TryLock { lock } => {
            let inner_add = if lock.is_cell() { format!("{self_g}.v +%= 1;") } else { format!("*{self_g} +%= 1;") };
            out.push(format!("{p}with {self_g} = {}.try_lock() {{ {inner_add} }} else {{ }}", lock.spelling()));
        }
        Op::LockWhen { pred, body } => {
            let pr = match pred {
                Pred::CountGt0 => "|q| q.count > 0",
                Pred::CountLt4 => "|q| q.count < 4",
            };
            out.push(format!("{p}with q = qlock.lock_when({pr}, until) {{"));
            let mut ng = guards.to_vec();
            ng.push(LockId::QueueL);
            // The guard of a lock_when is named q in the text.
            let saved: Vec<String> = body.iter().map(|_| String::new()).collect();
            let _ = saved;
            for b in body {
                match b {
                    Op::GuardAdd => out.push(format!("{}q.count +%= 1;", ind(d + 1))),
                    Op::GuardRead => out.push(format!("{}let _ = q.count;", ind(d + 1))),
                    other => render_op(other, out, d + 1, pidx, &ng, ctr),
                }
            }
            out.push(format!("{p}}} else {{ }}"));
        }
        Op::GuardAdd => out.push(format!("{p}{add}")),
        Op::GuardRead => out.push(format!("{p}{read}")),
        Op::DeferInLock { inner } => {
            out.push(format!("{p}defer {{"));
            render_ops(inner, out, d + 1, pidx, guards, ctr);
            out.push(format!("{p}}}"));
        }
        Op::AtomicLoad { at, order } => out.push(format!("{p}let _ = {}.load({});", at.spelling(), order.spelling())),
        Op::AtomicStore { at, order, val } => out.push(format!("{p}{}.store({val}, {});", at.spelling(), order.spelling())),
        Op::AtomicRMW { at, kind, order, val } => {
            let o = order.spelling();
            match kind {
                RmwKind::FetchAdd => out.push(format!("{p}let _ = {}.fetch_add({val}, {o});", at.spelling())),
                RmwKind::FetchSub => out.push(format!("{p}let _ = {}.fetch_sub({val}, {o});", at.spelling())),
                RmwKind::Swap => out.push(format!("{p}let _ = {}.swap({val}, {o});", at.spelling())),
                RmwKind::Cas => out.push(format!("{p}{}.compare_exchange(0, {val}, {o}) else {{ }}", at.spelling())),
                RmwKind::CasWeak => out.push(format!("{p}{}.compare_exchange_weak(0, {val}, {o}) else {{ }}", at.spelling())),
            }
        }
        Op::Fence { order } => out.push(format!("{p}atomics.fence({});", order.spelling())),
        Op::WaitWhile { at, val } => out.push(format!("{p}{}.wait_while({val}, until) else {{ }}", at.spelling())),
        Op::Wake { at, count } => out.push(format!("{p}{}.wake({count});", at.spelling())),
        Op::Sleep => out.push(format!("{p}time.sleep_until(until);")),
        Op::SlotPut { variant, val } => out.push(format!("{p}let _ = sp{pidx}_{}(&slot, {val});", put_name(*variant))),
        Op::SlotGet { variant } => {
            if matches!(variant, GetVar::RelaxedLoad | GetVar::SeqLoad | GetVar::AcquireLoad | GetVar::FenceGet) {
                out.push(format!("{p}let _ = sg{pidx}_{}(&slot);", get_name(*variant)));
            } else {
                out.push(format!("{p}let _ = sg{pidx}_{}(&slot) else 0;", get_name(*variant)));
            }
        }
        Op::RingPush { val } => out.push(format!("{p}send{pidx}.push({val}) else {{ }}")),
        Op::RingPop => out.push(format!("{p}let _ = recv{pidx}.pop() else 0;")),
        Op::FifoPush { wait, val } => {
            if *wait {
                out.push(format!("{p}fifo.wait_push({val}, until) else {{ }}"));
            } else {
                out.push(format!("{p}fifo.push({val}) else {{ }}"));
            }
        }
        Op::FifoPop { wait } => {
            if *wait {
                out.push(format!("{p}let _ = fifo.wait_pop(until) else 0;"));
            } else {
                out.push(format!("{p}let _ = fifo.pop() else 0;"));
            }
        }
        Op::PcAdd => {
            out.push(format!("{p}with m = pc.mine() {{ *m +%= 1; }}"));
        }
        Op::PcNested => {
            out.push(format!("{p}with m = pc.mine() {{"));
            out.push(format!("{}with m2 = pc.mine() {{ *m2 +%= 1; }}", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::PcWait => {
            out.push(format!("{p}with m = pc.mine() {{"));
            out.push(format!("{}time.sleep_until(until);", ind(d + 1)));
            out.push(format!("{}*m +%= 1;", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::OwnerShow { variant, val } => {
            *ctr += 1;
            let n = *ctr;
            out.push(format!("{p}let pic{n} = mk_pic({val}) else return 0;"));
            out.push(format!("{p}let old{n} = ow{pidx}_show_{}(pic{n});", variant.tag()));
            out.push(format!("{p}match old{n} {{ .some(o) => {{ o.free(); }} .none => {{ }} }}"));
        }
        Op::OwnerFetch { variant } => {
            *ctr += 1;
            let n = *ctr;
            out.push(format!("{p}let got{n} = ow{pidx}_fetch_{}();", variant.tag()));
            out.push(format!("{p}match got{n} {{ .some(o) => {{ o.free(); }} .none => {{ }} }}"));
        }
        Op::OwnerReadAfterFree => {
            *ctr += 1;
            let n = *ctr;
            out.push(format!("{p}let pic{n} = mk_pic(1) else return 0;"));
            out.push(format!("{p}pic{n}.free();"));
            out.push(format!("{p}let _ = pic{n}.pixels;"));
        }
        Op::ChanSend { val } => out.push(format!("{p}ch.send({val});")),
        Op::SpinDirect { n } => {
            out.push(format!("{p}with s = spin1.lock() {{"));
            out.push(format!("{}long_loop({n});", ind(d + 1)));
            out.push(format!("{}*s +%= 1;", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::SpinGeneric { n } => {
            out.push(format!("{p}with s = spin1.lock() {{"));
            out.push(format!("{}run_generic(long_loop, {n});", ind(d + 1)));
            out.push(format!("{}*s +%= 1;", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::SpinFor { n } => {
            out.push(format!("{p}with s = spin1.lock() {{"));
            out.push(format!("{}for _ in 0 ..< {n} {{ *s +%= 1; }}", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::DeferTop => out.push(format!("{p}defer {{ let _ = tick.fetch_add(1, .relaxed); }}")),
        Op::DeferElseWake => out.push(format!("{p}defer else {{ flag.store(1, .release); flag.wake(1); }}")),
        Op::Fail => out.push(format!("{p}fail Done();")),
        Op::GuardRecord => {
            out.push(format!("{p}with g = la.lock() {{"));
            out.push(format!("{}let h = Holder(g);", ind(d + 1)));
            out.push(format!("{}h.g.v +%= 1;", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::GuardRecordReadWrite => {
            out.push(format!("{p}with r = rdlock.read() {{"));
            out.push(format!("{}let h = RHolder(g: r);", ind(d + 1)));
            out.push(format!("{}let _ = h.g.v;", ind(d + 1)));
            out.push(format!("{}with w = rdlock.write() {{ w.v +%= 1; }}", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::GuardGiven { wrong } => {
            if *wrong == LockId::Lb {
                out.push(format!("{p}with g = lb.lock() {{ use_guard_lock_a(g); }}"));
            } else if *wrong == LockId::La {
                out.push(format!("{p}with g = la.lock() {{ use_guard_lock_b(g); }}"));
            } else {
                out.push(format!("{p}with g = la.lock() {{ use_guard(g); }}"));
            }
        }
        Op::JoinFree { .. } => {
            out.push(format!("{p}let sj = jf.start() else return 0;"));
            out.push(format!("{p}sj.wait();"));
        }
        Op::JoinChain { lock, .. } => {
            let call = match lock {
                LockId::Rd => "rdlock.write()".to_string(),
                LockId::Out => "outlock.lock_until(until)".to_string(),
                l => format!("{}.lock()", l.spelling()),
            };
            let inner_add = if lock.is_cell() { "g.v +%= 1;".to_string() } else { "*g +%= 1;".to_string() };
            out.push(format!("{p}with g = {call} {{"));
            out.push(format!("{}let sj = jf.start() else return 0;", ind(d + 1)));
            out.push(format!("{}sj.wait();", ind(d + 1)));
            out.push(format!("{}{inner_add}", ind(d + 1)));
            if *lock == LockId::Out {
                out.push(format!("{p}}} else {{ }}"));
            } else {
                out.push(format!("{p}}}"));
            }
        }
        Op::JoinWaitBare { .. } | Op::SplitWrite | Op::CommonJob => {}
        Op::Scope { mode, jobs } => {
            let _ = jobs;
            match mode {
                ScopeMode::Common => {
                    out.push(format!("{p}let c = mk_common() else return 0;"));
                    out.push(format!("{p}with jobs = parallel.scope() {{"));
                    out.push(format!("{}job_common.spawn(jobs, &c) else {{ }}", ind(d + 1)));
                    out.push(format!("{}job_common.spawn(jobs, &c) else {{ }}", ind(d + 1)));
                    out.push(format!("{p}}}"));
                    out.push(format!("{p}c.free();"));
                }
                ScopeMode::LoopSpawn => {
                    out.push(format!("{p}let mut xs: [4]u64 = [0; 4];"));
                    out.push(format!("{p}with jobs = parallel.scope() {{"));
                    out.push(format!("{}for k in 0 ..< 3 {{", ind(d + 1)));
                    out.push(format!("{}job_bump.spawn(jobs, &mut xs[k as usize]) else {{ }}", ind(d + 2)));
                    out.push(format!("{}}}", ind(d + 1)));
                    out.push(format!("{p}}}"));
                }
                ScopeMode::Same => {
                    out.push(format!("{p}let mut xs: [4]u64 = [0; 4];"));
                    out.push(format!("{p}with jobs = parallel.scope() {{"));
                    out.push(format!("{}job_bump.spawn(jobs, &mut xs[0]) else {{ }}", ind(d + 1)));
                    out.push(format!("{}job_bump.spawn(jobs, &mut xs[0]) else {{ }}", ind(d + 1)));
                    out.push(format!("{p}}}"));
                }
                ScopeMode::VarIdx => {
                    out.push(format!("{p}let mut xs: [4]u64 = [0; 4];"));
                    out.push(format!("{p}let i = flag.load(.relaxed) as usize;"));
                    out.push(format!("{p}with jobs = parallel.scope() {{"));
                    out.push(format!("{}job_bump.spawn(jobs, &mut xs[i % 4]) else {{ }}", ind(d + 1)));
                    out.push(format!("{}job_bump.spawn(jobs, &mut xs[(i + 1) % 4]) else {{ }}", ind(d + 1)));
                    out.push(format!("{p}}}"));
                }
                ScopeMode::Distinct => {
                    out.push(format!("{p}let mut xs: [4]u64 = [0; 4];"));
                    out.push(format!("{p}with jobs = parallel.scope() {{"));
                    for i in 0..3 {
                        out.push(format!("{}job_bump.spawn(jobs, &mut xs[{i}]) else {{ }}", ind(d + 1)));
                    }
                    out.push(format!("{p}}}"));
                }
            }
        }
        Op::RwUpgrade => {
            out.push(format!("{p}with r = rdlock.read() {{"));
            out.push(format!("{}with w = rdlock.write() {{ w.v +%= 1; }}", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::LockWhenNoDeadline { body } => {
            out.push(format!("{p}with q = qlock.lock_when(|q| q.count > 0) {{"));
            for b in body {
                match b {
                    Op::GuardAdd => out.push(format!("{}q.count +%= 1;", ind(d + 1))),
                    other => render_op(other, out, d + 1, pidx, guards, ctr),
                }
            }
            out.push(format!("{p}}}"));
        }
        Op::WakeStoreBack => {
            out.push(format!("{p}flag.wake(1);"));
            out.push(format!("{p}flag.store(1, .release);"));
            out.push(format!("{p}flag.store(0, .release);"));
        }
        Op::StoreWake => {
            out.push(format!("{p}flag.store(1, .release);"));
            out.push(format!("{p}flag.wake(1);"));
        }
        Op::WaitReadPlain => {
            out.push(format!("{p}flag.wait_while(0, until) else {{ }}"));
            out.push(format!("{p}let _ = slot.v;"));
        }
        Op::SeqWrite { val } => {
            out.push(format!("{p}let _ = sp{pidx}_put_ok(&slot, {val});"));
            out.push(format!("{p}flag.add(1, .relaxed);"));
        }
        Op::SeqRead { order } => {
            out.push(format!("{p}let a0 = flag.load({});", order.spelling()));
            out.push(format!("{p}let _ = slot.v;"));
            out.push(format!("{p}let _ = flag.load({});", order.spelling()));
        }
        Op::WideLoad { order } => out.push(format!("{p}let _ = wide.load({});", order.spelling())),
        Op::WideStore { order, val } => out.push(format!("{p}wide.store([{val}, 0], {});", order.spelling())),
        Op::WideCas { order } => out.push(format!("{p}wide.compare_exchange([0, 0], [1, 0], {}) else {{ }}", order.spelling())),
        Op::FailInLock { lock } => {
            out.push(format!("{p}with {self_g} = {}.lock() {{", lock.spelling()));
            out.push(format!("{}fail Done();", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::PcFail => {
            out.push(format!("{p}with m = pc.mine() {{ fail Done(); }}"));
        }
        Op::GuardAfterEnd => {
            out.push(format!("{p}let mut held: optional[Holder] = .none;"));
            out.push(format!("{p}with g = lb.lock() {{ held = .some(Holder(g)); }}"));
            out.push(format!("{p}match held {{ .some(h) => {{ h.g.v +%= 1; }} .none => {{ }} }}"));
        }
        Op::GuardAliased => {
            out.push(format!("{p}with g = la.lock() {{"));
            out.push(format!("{}let h1 = Holder(g);", ind(d + 1)));
            out.push(format!("{}let h2 = Holder(g);", ind(d + 1)));
            out.push(format!("{}use_guard_pair(h1.g, h2.g);", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Op::IrqLockSleep => {
            render_op(&Op::Lock { lock: LockId::Irq, read: false, body: vec![Op::Sleep, Op::GuardAdd] }, out, d, pidx, guards, ctr);
        }
        Op::TaskWaitC => out.push(format!("{p}let _ = task0.wait() else 0;")),
        Op::TaskStopC => {
            out.push(format!("{p}task0.stop();"));
            out.push(format!("{p}task0.detach();"));
        }
        Op::TaskDetachC => out.push(format!("{p}task0.detach();")),
    }
}

fn put_name(v: PutVar) -> &'static str {
    match v {
        PutVar::Ok => "put_ok",
        PutVar::Early => "put_early",
        PutVar::RelaxedCas => "put_relaxed_cas",
        PutVar::RelaxedStore => "put_relaxed_store",
        PutVar::Seq => "put_seq",
        PutVar::AcqRelCas => "put_acq_rel_cas",
        PutVar::FencePut => "put_fence",
    }
}

fn get_name(v: GetVar) -> &'static str {
    match v {
        GetVar::Ok => "get_ok",
        GetVar::Early => "get_early",
        GetVar::RelaxedLoad => "get_relaxed",
        GetVar::SeqLoad => "get_seq",
        GetVar::AcquireLoad => "get_acquire",
        GetVar::FenceGet => "get_fence",
    }
}

fn used_puts(p: &Prog) -> BTreeSet<PutVar> {
    fn walk(ops: &[Op], out: &mut BTreeSet<PutVar>) {
        for o in ops {
            match o {
                Op::SlotPut { variant, .. } => {
                    out.insert(*variant);
                }
                Op::SeqWrite { .. } => {
                    out.insert(PutVar::Ok);
                }
                Op::Lock { body, .. } => walk(body, out),
                Op::LockWhen { body, .. } => walk(body, out),
                Op::DeferInLock { inner } => walk(inner, out),
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for c in &p.ctxs {
        walk(&c.ops, &mut out);
    }
    out
}

fn used_gets(p: &Prog) -> BTreeSet<GetVar> {
    fn walk(ops: &[Op], out: &mut BTreeSet<GetVar>) {
        for o in ops {
            match o {
                Op::SlotGet { variant } => {
                    out.insert(*variant);
                }
                Op::Lock { body, .. } => walk(body, out),
                Op::LockWhen { body, .. } => walk(body, out),
                Op::DeferInLock { inner } => walk(inner, out),
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for c in &p.ctxs {
        walk(&c.ops, &mut out);
    }
    out
}

fn used_shows(p: &Prog) -> BTreeSet<ShowVar> {
    fn walk(ops: &[Op], out: &mut BTreeSet<ShowVar>) {
        for o in ops {
            match o {
                Op::OwnerShow { variant, .. } | Op::OwnerFetch { variant } => {
                    out.insert(*variant);
                }
                Op::Lock { body, .. } => walk(body, out),
                Op::LockWhen { body, .. } => walk(body, out),
                Op::DeferInLock { inner } => walk(inner, out),
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for c in &p.ctxs {
        walk(&c.ops, &mut out);
    }
    out
}

fn render_helpers(p: &Prog, idx: usize) -> String {
    let mut out: Vec<String> = vec![];
    for v in used_puts(p) {
        let name = put_name(v);
        let (cas, mid, store) = match v {
            PutVar::Ok => (".acquire", "s.v = x;", ".release"),
            PutVar::Early => (".acquire", "", ".release"),
            PutVar::RelaxedCas => (".relaxed", "s.v = x;", ".release"),
            PutVar::RelaxedStore => (".acquire", "s.v = x;", ".relaxed"),
            PutVar::Seq => (".sequential", "s.v = x;", ".sequential"),
            PutVar::AcqRelCas => (".acquire_release", "s.v = x;", ".release"),
            PutVar::FencePut => (".relaxed", "s.v = x;\n    atomics.fence(.release);", ".relaxed"),
        };
        out.push(format!("fn sp{idx}_{name}(s: &Slot, x: u64) -> bool {{"));
        if v == PutVar::Early {
            out.push("    s.v = x;".into());
        }
        out.push(format!("    s.state.compare_exchange_weak(.empty, .held, {cas}) else return false;"));
        if !mid.is_empty() && v != PutVar::Early {
            out.push(format!("    {mid}"));
        }
        out.push(format!("    s.state.store(.full, {store});"));
        out.push("    return true;".into());
        out.push("}".into());
        out.push(String::new());
    }
    for v in used_gets(p) {
        let name = get_name(v);
        match v {
            GetVar::Ok => {
                out.push(format!("fn sg{idx}_{name}(s: &Slot) -> u64 else Empty {{"));
                out.push("    s.state.compare_exchange_weak(.full, .held, .acquire) else fail Empty();".into());
                out.push("    let v = s.v;".into());
                out.push("    s.state.store(.empty, .release);".into());
                out.push("    return v;".into());
                out.push("}".into());
            }
            GetVar::Early => {
                out.push(format!("fn sg{idx}_{name}(s: &Slot) -> u64 else Empty {{"));
                out.push("    let v = s.v;".into());
                out.push("    s.state.compare_exchange_weak(.full, .held, .acquire) else fail Empty();".into());
                out.push("    s.state.store(.empty, .release);".into());
                out.push("    return v;".into());
                out.push("}".into());
            }
            GetVar::RelaxedLoad | GetVar::SeqLoad | GetVar::AcquireLoad => {
                let o = match v {
                    GetVar::RelaxedLoad => ".relaxed",
                    GetVar::SeqLoad => ".sequential",
                    _ => ".acquire",
                };
                out.push(format!("fn sg{idx}_{name}(s: &Slot) -> u64 {{"));
                out.push(format!("    if s.state.load({o}) != .full {{ return 0; }}"));
                out.push("    return s.v;".into());
                out.push("}".into());
            }
            GetVar::FenceGet => {
                out.push(format!("fn sg{idx}_{name}(s: &Slot) -> u64 {{"));
                out.push("    if s.state.load(.relaxed) != .full { return 0; }".into());
                out.push("    atomics.fence(.acquire);".into());
                out.push("    return s.v;".into());
                out.push("}".into());
            }
        }
        out.push(String::new());
    }
    for v in used_shows(p) {
        out.push(format!("fn ow{idx}_show_{}(pic: own[Pic]) -> optional[own[Pic]] {{ return newest.swap(.some(pic), {}); }}", v.tag(), v.order().spelling()));
        out.push(format!("fn ow{idx}_fetch_{}() -> optional[own[Pic]] {{ return newest.swap(.none, {}); }}", v.tag(), v.order().spelling()));
    }
    out.join("\n")
}

fn render_ctx(p: &Prog, ci: usize, idx: usize) -> String {
    let c = &p.ctxs[ci];
    let mut out: Vec<String> = vec![];
    let (pushes, pops) = (ring_role(&c.ops, true), ring_role(&c.ops, false));
    match c.kind {
        CtxKind::Worker => {
            let mut params: Vec<String> = vec![];
            if pushes {
                params.push(format!("mut send{idx}: Sender[u64, 4]"));
            }
            if pops {
                params.push(format!("mut recv{idx}: Receiver[u64, 4]"));
            }
            out.push(format!(
                "fn e{idx}_{ci}({}) -> u64 else Done on worker(count: {}) {{",
                params.join(", "),
                c.count
            ));
        }
        CtxKind::Task => {
            out.push(format!("fn t{idx}() -> u64 else Done on task {{"));
        }
        CtxKind::IrqCtx => {
            out.push(format!("fn irqentry{idx}() on interrupt(line: .timer, priority: 1) {{"));
        }
        _ => return String::new(),
    }
    if pushes {
        out.push(format!("    defer send{idx}.free();"));
    }
    if pops {
        out.push(format!("    defer recv{idx}.free();"));
    }
    if needs_until(&c.ops) {
        out.push("    let until = time.milliseconds(5).from_now();".into());
    }
    if c.task_target.is_some() {
        out.push(format!("    let task0 = t{idx}.spawn(crew) else return 0;"));
        out.push("    defer else { task0.stop(); task0.detach(); }".into());
    }
    let mut ctr: u32 = 0;
    render_ops(&c.ops, &mut out, 1, idx, &[], &mut ctr);
    if c.kind == CtxKind::IrqCtx {
        // irq entry returns nothing
    } else if !c.ops.iter().any(|o| matches!(o, Op::Fail | Op::FailInLock { .. } | Op::PcFail)) {
        out.push("    return 0;".into());
    }
    out.push("}".into());
    out.push(String::new());
    let _ = p;
    out.join("\n")
}

/// A `main` that starts every worker context of the program on its own
/// thread and waits for each, for the executed runs (`run-race-fuzz`):
/// the ring ends the contexts take as parameters stand here, one pair
/// for the (single) pushing and the (single) popping context, the end
/// no context takes freed here after the waits. `None` where the
/// program has an interrupt entry, which no harness can run.
pub fn uses_channel(p: &Prog) -> bool {
    p.ctxs.iter().flat_map(|c| &c.ops).any(|o| matches!(o, Op::ChanSend { .. }))
}

pub fn start_harness(p: &Prog, idx: usize) -> Option<String> {
    if p.has_irq {
        return None;
    }
    let pushes = p.ctxs.iter().any(|c| ring_role(&c.ops, true));
    let pops = p.ctxs.iter().any(|c| ring_role(&c.ops, false));
    let mut out: Vec<String> = vec![];
    if pushes || pops {
        out.push("use std.ring;".into());
    }
    out.push("fn main() -> u8 on start {".into());
    // The pair destructure names the parts as the pair declares them
    // (`sender`, `receiver`): any other names are an argument-mismatch.
    let pair_made = pushes || pops;
    if pair_made {
        out.push("    let (sender, receiver) = ring.pair::[u64, 4]() else return 1;".into());
    }
    // Which end already moved into a started worker. A start that fails
    // hands its arguments back, so on that path they are freed here, as
    // is whichever end no worker took; the checker refuses any path that
    // returns leaving one standing.
    let (mut passed_sender, mut passed_receiver) = (false, false);
    let frees = |passed_sender: bool, passed_receiver: bool| -> String {
        let mut s = String::new();
        if pair_made && !passed_sender {
            s.push_str("sender.free(); ");
        }
        if pair_made && !passed_receiver {
            s.push_str("receiver.free(); ");
        }
        s
    };
    let mut handles: Vec<String> = vec![];
    for (ci, c) in p.ctxs.iter().enumerate() {
        if c.kind != CtxKind::Worker {
            continue;
        }
        let mut args: Vec<String> = vec![];
        let takes_sender = ring_role(&c.ops, true);
        let takes_receiver = ring_role(&c.ops, false);
        if takes_sender {
            args.push("sender".into());
        }
        if takes_receiver {
            args.push("receiver".into());
        }
        let h = format!("h{ci}");
        if handles.is_empty() {
            out.push(format!("    let {h} = e{idx}_{ci}.start({}) else {{ {}return 1; }}", args.join(", "), frees(passed_sender, passed_receiver)));
        } else {
            // A start that fails still waits for the workers already
            // standing, so no started handle is left behind.
            let waits: Vec<String> = handles.iter().map(|p| format!("let _ = {p}.wait() else 0; ")).collect();
            out.push(format!("    let {h} = e{idx}_{ci}.start({}) else {{ {}{}return 1; }}", args.join(", "), waits.join(""), frees(passed_sender, passed_receiver)));
        }
        passed_sender |= takes_sender;
        passed_receiver |= takes_receiver;
        handles.push(h);
    }
    for h in &handles {
        out.push(format!("    let _ = {h}.wait() else 0;"));
    }
    let tail = frees(passed_sender, passed_receiver);
    if !tail.is_empty() {
        out.push(format!("    {}", tail.trim_end()));
    }
    // The ends of the integer types, through functions whose stated bounds
    // the checked compiler may tell LLVM: a wrong range shows here.
    out.push("    if bnd_top8(255) != 1 || bnd_top8(3) != 3 || bnd_neg(-5) != 1 || bnd_neg(3) != 3 { return 9; }".into());
    out.push("    { let bt: [10]u32 = [1; 10]; if bnd_tab(&bt, 10) != 10 || bnd_tab(&bt, 4294967295) != 4294967295 { return 9; } }".into());
    out.push("    return 0;".into());
    out.push("}".into());
    Some(out.join("\n"))
}

pub fn render_fn(p: &Prog, idx: usize) -> String {
    let mut text = render_helpers(p, idx);
    for ci in 0..p.ctxs.len() {
        text.push_str(&render_ctx(p, ci, idx));
    }
    text
}

// ---------------- checking, in batches of whole files ----------------

pub fn accepted(d: &Doc, reader: &Arc<Reader>, progs: &[&Prog]) -> (Vec<bool>, Vec<Option<String>>, bool) {
    let mut text = PREAMBLE.to_string();
    let preamble_lines = text.matches('\n').count();
    let mut ranges = vec![];
    for (i, p) in progs.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&render_fn(p, i));
        ranges.push((start, text.matches('\n').count()));
    }
    let files = vec![("racefuzz.gab".to_string(), text)];
    let s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let mut preamble_bad = false;
    let mut preamble_why: Option<String> = None;
    let mut mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if file == "racefuzz.gab" {
            if name == "syntax" {
                // A syntax error stops the checking of what follows it in the file, so
                // programs behind it would count as accepted without being checked.
                if preamble_why.is_none() {
                    preamble_why = Some(format!("{name}: line {line}: {text}"));
                }
                preamble_bad = true;
                return;
            }
            let mut hit = false;
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    hit = true;
                    bad[i] = true;
                    if why[i].is_none() {
                        why[i] = Some(format!("{name}: {}", text));
                    }
                }
            }
            if !hit && line <= preamble_lines && name != "value-unused" {
                // A preamble name unused in a small batch (a shrink) is no refusal of the batch.
                if preamble_why.is_none() {
                    preamble_why = Some(format!("{name}: line {line}: {text}"));
                }
                preamble_bad = true;
            }
        }
    };
    for r in s.refusals() {
        mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
    }
    // Each pass gets its own copy, as in check::run: a pass may change the program it sees.
    let mut own = s.clone();
    let rep = bor::run(&mut own);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
    }
    let mut own = s.clone();
    let rep = rules::run(&mut own);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
    }
    let mut own = s.clone();
    let rep = steps::hold(&mut own);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
    }
    let mut own = s.clone();
    let rep = hand::run(&mut own);
    for r in &rep.refusals {
        mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
    }
    // The vc too, as in mixfuzz: the checked builds refuse what it refuses.
    // Its refusals in the preamble lines do not condemn the batch (the
    // checked build counts those apart), only refusals inside a program do.
    let flags = crate::vc::Flags { files_only: true, threads: 2, ..Default::default() };
    for r in &crate::vc::run(&s, &flags).refusals {
        let in_prog = ranges.iter().any(|(a, b)| r.line >= *a && r.line <= *b);
        if in_prog {
            mark(r.line, &r.file, &r.name, &r.text, &mut bad, &mut why);
        }
    }
    if preamble_bad {
        eprintln!("race-fuzz: the preamble itself is refused ({}); every program counts as refused", preamble_why.as_deref().unwrap_or("?"));
        for b in bad.iter_mut() {
            *b = true;
        }
    }
    (bad.iter().map(|b| !b).collect(), why, preamble_bad)
}

// ---------------- shrinking ----------------

fn sub_variants(p: &Prog) -> Vec<Prog> {
    let mut out = vec![];
    for ci in 0..p.ctxs.len() {
        if matches!(p.ctxs[ci].kind, CtxKind::JoinF | CtxKind::JoinG | CtxKind::JobBump | CtxKind::JobCommon) {
            continue;
        }
        for oi in 0..p.ctxs[ci].ops.len() {
            if matches!(p.ctxs[ci].ops[oi], Op::TaskWaitC | Op::TaskStopC | Op::TaskDetachC) {
                continue;
            }
            let mut q = p.clone();
            q.ctxs[ci].ops.remove(oi);
            finalize(&mut q);
            out.push(q);
        }
    }
    out
}

pub fn shrink(d: &Doc, reader: &Arc<Reader>, p: &Prog) -> Prog {
    let mut cur = p.clone();
    loop {
        let cands: Vec<Prog> = sub_variants(&cur)
            .into_iter()
            .filter(|c| !replay(c).is_empty())
            .collect();
        if cands.is_empty() {
            return cur;
        }
        let refs: Vec<&Prog> = cands.iter().collect();
        let (ok, _, _) = accepted(d, reader, &refs);
        match ok.iter().position(|x| *x) {
            Some(i) => cur = cands[i].clone(),
            None => return cur,
        }
    }
}

// ---------------- constructs and sharing ----------------

const CONSTRUCTS: [&str; 46] = [
    "lock-inside",
    "lock-thread",
    "lock-interrupt",
    "lock-readers",
    "lock-outside",
    "try-lock",
    "lock-loop",
    "lock-when",
    "nested-lock",
    "guard-add",
    "atomic-load",
    "atomic-store",
    "atomic-rmw",
    "cas",
    "fence",
    "wait-while",
    "wake",
    "per-context",
    "given-put",
    "given-get",
    "ring",
    "fifo",
    "owner-swap",
    "chan-send",
    "guard-record",
    "guard-given",
    "defer",
    "defer-else-fail",
    "sleep",
    "spin-loop",
    "join-free",
    "join-chain",
    "scope",
    "task",
    "rw-upgrade",
    "lockwhen-nodeadline",
    "lost-wake",
    "wait-plain-read",
    "seqlock",
    "wide-atomic",
    "fail-in-lock",
    "guard-after-end",
    "guard-aliased",
    "irq-wait",
    "irq-lock-level",
    "irq-per-context",
];

fn constructs(p: &Prog) -> BTreeSet<&'static str> {
    fn walk(ops: &[Op], out: &mut BTreeSet<&'static str>, nested: bool) {
        for o in ops {
            match o {
                Op::Lock { lock, body, .. } => {
                    out.insert(match lock {
                        LockId::La | LockId::Lb | LockId::Lc | LockId::QueueL => "lock-inside",
                        LockId::Spin1 | LockId::Spin2 => "lock-thread",
                        LockId::Irq => "lock-interrupt",
                        LockId::Rd => "lock-readers",
                        LockId::Out => "lock-outside",
                    });
                    if nested {
                        out.insert("nested-lock");
                    }
                    walk(body, out, true);
                }
                Op::LockLoop { .. } => {
                    out.insert("lock-loop");
                }
                Op::TryLock { .. } => {
                    out.insert("try-lock");
                }
                Op::LockWhen { body, .. } => {
                    out.insert("lock-when");
                    walk(body, out, nested);
                }
                Op::GuardAdd | Op::GuardRead => {
                    out.insert("guard-add");
                }
                Op::DeferInLock { inner } => {
                    out.insert("defer");
                    walk(inner, out, nested);
                }
                Op::AtomicLoad { .. } => {
                    out.insert("atomic-load");
                }
                Op::AtomicStore { .. } => {
                    out.insert("atomic-store");
                }
                Op::AtomicRMW { kind, .. } => {
                    out.insert("atomic-rmw");
                    if matches!(kind, RmwKind::Cas | RmwKind::CasWeak) {
                        out.insert("cas");
                    }
                }
                Op::Fence { .. } => {
                    out.insert("fence");
                }
                Op::WaitWhile { .. } => {
                    out.insert("wait-while");
                }
                Op::Wake { .. } => {
                    out.insert("wake");
                }
                Op::Sleep | Op::PcWait => {
                    out.insert("sleep");
                }
                Op::SlotPut { .. } => {
                    out.insert("given-put");
                }
                Op::SlotGet { .. } => {
                    out.insert("given-get");
                }
                Op::RingPush { .. } | Op::RingPop => {
                    out.insert("ring");
                }
                Op::FifoPush { .. } | Op::FifoPop { .. } => {
                    out.insert("fifo");
                }
                Op::PcAdd | Op::PcNested => {
                    out.insert("per-context");
                }
                Op::OwnerShow { .. } | Op::OwnerFetch { .. } | Op::OwnerReadAfterFree => {
                    out.insert("owner-swap");
                }
                Op::ChanSend { .. } => {
                    out.insert("chan-send");
                }
                Op::SpinDirect { .. } | Op::SpinGeneric { .. } | Op::SpinFor { .. } => {
                    out.insert("spin-loop");
                }
                Op::DeferTop => {
                    out.insert("defer");
                }
                Op::DeferElseWake | Op::Fail => {
                    out.insert("defer-else-fail");
                }
                Op::GuardRecord | Op::GuardRecordReadWrite => {
                    out.insert("guard-record");
                }
                Op::GuardGiven { .. } => {
                    out.insert("guard-given");
                }
                Op::JoinFree { .. } => {
                    out.insert("join-free");
                }
                Op::JoinChain { .. } => {
                    out.insert("join-chain");
                }
                Op::Scope { .. } => {
                    out.insert("scope");
                }
                Op::TaskWaitC | Op::TaskStopC | Op::TaskDetachC => {
                    out.insert("task");
                }
                Op::RwUpgrade => {
                    out.insert("rw-upgrade");
                    out.insert("lock-readers");
                }
                Op::LockWhenNoDeadline { body } => {
                    out.insert("lockwhen-nodeadline");
                    walk(body, out, nested);
                }
                Op::WakeStoreBack | Op::StoreWake => {
                    out.insert("lost-wake");
                    out.insert("wake");
                }
                Op::WaitReadPlain => {
                    out.insert("wait-plain-read");
                    out.insert("wait-while");
                }
                Op::SeqWrite { .. } | Op::SeqRead { .. } => {
                    out.insert("seqlock");
                }
                Op::WideLoad { .. } | Op::WideStore { .. } | Op::WideCas { .. } => {
                    out.insert("wide-atomic");
                    out.insert("atomic-rmw");
                }
                Op::FailInLock { .. } => {
                    out.insert("fail-in-lock");
                    out.insert("defer-else-fail");
                }
                Op::PcFail => {
                    out.insert("per-context");
                }
                Op::GuardAfterEnd => {
                    out.insert("guard-after-end");
                    out.insert("guard-record");
                }
                Op::GuardAliased => {
                    out.insert("guard-aliased");
                    out.insert("guard-record");
                }
                Op::IrqLockSleep => {
                    out.insert("lock-interrupt");
                    out.insert("sleep");
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    for c in &p.ctxs {
        walk(&c.ops, &mut out, false);
    }
    if p.ctxs.iter().any(|c| c.kind == CtxKind::Task) {
        out.insert("task");
    }
    for c in &p.ctxs {
        if c.kind == CtxKind::IrqCtx {
            for o in &c.ops {
                match o {
                    Op::Sleep => {
                        out.insert("irq-wait");
                    }
                    Op::PcAdd | Op::PcFail => {
                        out.insert("irq-per-context");
                    }
                    Op::Lock { lock, .. } if *lock != LockId::Irq => {
                        out.insert("irq-lock-level");
                    }
                    _ => {}
                }
            }
        }
    }
    out
}

fn touched(p: &Prog, ci: usize) -> BTreeSet<String> {
    fn walk(ops: &[Op], out: &mut BTreeSet<String>) {
        for o in ops {
            match o {
                Op::Lock { lock, body, .. } => {
                    out.insert(format!("lock:{}", lock.spelling()));
                    out.insert(format!("place:{}", lock.place()));
                    walk(body, out);
                }
                Op::LockLoop { lock, .. } | Op::TryLock { lock } => {
                    out.insert(format!("lock:{}", lock.spelling()));
                    out.insert(format!("place:{}", lock.place()));
                }
                Op::LockWhen { body, .. } => {
                    out.insert("place:9".into());
                    walk(body, out);
                }
                Op::AtomicLoad { at, .. } | Op::AtomicStore { at, .. } | Op::AtomicRMW { at, .. } | Op::WaitWhile { at, .. } | Op::Wake { at, .. } => {
                    out.insert(format!("at:{:?}", at));
                }
                Op::SlotPut { .. } | Op::SlotGet { .. } => {
                    out.insert("at:SlotState".into());
                    out.insert("place:11".into());
                }
                Op::RingPush { .. } | Op::RingPop => {
                    out.insert("at:RingHead".into());
                    out.insert("at:RingTail".into());
                    out.insert("ring".into());
                }
                Op::FifoPush { .. } | Op::FifoPop { .. } => {
                    out.insert("fifo".into());
                }
                Op::OwnerShow { .. } | Op::OwnerFetch { .. } | Op::OwnerReadAfterFree => {
                    out.insert("at:Newest".into());
                }
                Op::Scope { jobs, .. } => {
                    out.insert("xs".into());
                    out.insert("common".into());
                    let _ = jobs;
                }
                Op::SplitWrite => {
                    out.insert("xs".into());
                }
                Op::CommonJob => {
                    out.insert("common".into());
                }
                Op::DeferInLock { inner } => walk(inner, out),
                Op::RwUpgrade => {
                    out.insert("lock:rdlock".into());
                    out.insert("place:7".into());
                }
                Op::LockWhenNoDeadline { body } => {
                    out.insert("place:9".into());
                    walk(body, out);
                }
                Op::WakeStoreBack | Op::StoreWake | Op::WaitReadPlain => {
                    out.insert("at:Flag".into());
                    out.insert("place:11".into());
                }
                Op::SeqWrite { .. } | Op::SeqRead { .. } => {
                    out.insert("at:Flag".into());
                    out.insert("at:SlotState".into());
                    out.insert("place:11".into());
                }
                Op::WideLoad { .. } | Op::WideStore { .. } | Op::WideCas { .. } => {
                    out.insert("at:Wide".into());
                }
                Op::FailInLock { lock } => {
                    out.insert(format!("lock:{}", lock.spelling()));
                    out.insert(format!("place:{}", lock.place()));
                }
                Op::GuardAfterEnd => {
                    out.insert("lock:lb".into());
                    out.insert("place:2".into());
                }
                Op::GuardAliased => {
                    out.insert("lock:la".into());
                    out.insert("place:0".into());
                }
                Op::IrqLockSleep => {
                    out.insert("lock:irq1".into());
                    out.insert("place:6".into());
                }
                _ => {}
            }
        }
    }
    let mut out = BTreeSet::new();
    walk(&p.ctxs[ci].ops, &mut out);
    out
}

fn real_sharing(p: &Prog) -> bool {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for ci in 0..p.ctxs.len() {
        for r in touched(p, ci) {
            if !seen.insert(r) {
                return true;
            }
        }
    }
    false
}


/// The seed of program `i`: the SplitMix64 finalizer of `seed` XOR `i * PHI`, so that one
/// program's stream is not another program's stream shifted by the generator's own increment
/// (with `seed + i * PHI` every program reuses the same output windows, and some shapes of
/// three consecutive draws then occur almost never in a whole run).
fn stream_seed(seed: u64, i: u64) -> u64 {
    let mut z = seed ^ i.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    // The programs are streamed a segment at a time (5000 by default, `RACEFUZZ_SEGMENT`), and the
    // checker sees each chunk of a segment by reference, never a copy of all programs. The previous
    // form kept every program, a clone of every program for the interpreter and another for the
    // checker, and built eight checker files of 1000 programs at once. Measured here, one process:
    // 2000 programs peaked at 963 MB, 10000 at 4592 MB, 20000 at 4777 MB (32 s): one 1000-program
    // file costs roughly half a gigabyte with the clones each pass gets, so the peak stood with the
    // eight files in flight plus the retained copies, and three such runs at once passed 14 GB.
    // Two bounds now hold it: at most `RACEFUZZ_THREADS` (3) checker files at once, and at most one
    // segment of programs in memory (with its interpreter verdicts, a string each where condemned).
    let env_n = |k: &str, dflt: usize| std::env::var(k).ok().and_then(|v| v.parse().ok()).unwrap_or(dflt);
    let (seg_n, chunk_n) = (env_n("RACEFUZZ_SEGMENT", 5000).max(1), env_n("RACEFUZZ_CHUNK", 1000).max(1));
    let threads = env_n("RACEFUZZ_THREADS", 3).clamp(1, 8);
    let show_per_seg = env_n("RACEFUZZ_FINDINGS", 10);
    let (mut accepted_n, mut shared_acc, mut findings_total) = (0usize, 0usize, 0usize);
    let mut per_tag: std::collections::BTreeMap<&'static str, (usize, usize)> = std::collections::BTreeMap::new();
    let mut hist: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for seg_start in (0..count).step_by(seg_n) {
        let n = seg_n.min(count - seg_start);
        let progs: Vec<Prog> = (0..n)
            .map(|i| gen_program(stream_seed(seed, (seg_start + i) as u64)))
            .collect();
        let condemned: Vec<Vec<String>> =
            work::each_of(threads, (0..n).collect::<Vec<usize>>(), |i| replay(&progs[i]));
        let chunks: Vec<Vec<usize>> = (0..n).collect::<Vec<_>>().chunks(chunk_n).map(|c| c.to_vec()).collect();
        let verdicts = work::each_of(threads, chunks, |job| {
            let refs: Vec<&Prog> = job.iter().map(|i| &progs[*i]).collect();
            let v = accepted(d, reader, &refs);
            eprintln!("race-fuzz chunk of {} done: {} accepted", job.len(), v.0.iter().filter(|x| **x).count());
            v
        });
        let (mut ok, mut why): (Vec<bool>, Vec<Option<String>>) = (vec![], vec![]);
        for v in verdicts {
            ok.extend(v.0);
            why.extend(v.1);
        }
        if std::env::var("RACEFUZZ_DEBUG").is_ok() {
            let mut refused: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
            for w in why.iter().flatten() {
                *refused.entry(w.split(':').next().unwrap_or(w).to_string()).or_default() += 1;
            }
            for (name, c) in &refused {
                println!("race-fuzz refused {name}: {c}");
            }
            for w in why.iter().flatten().take(12) {
                println!("race-fuzz example refusal: {w}");
            }
        }
        accepted_n += ok.iter().filter(|x| **x).count();
        shared_acc += progs.iter().enumerate().filter(|(i, _)| ok[*i]).filter(|(_, p)| real_sharing(p)).count();
        for (i, p) in progs.iter().enumerate() {
            for tag in constructs(p) {
                let e = per_tag.entry(tag).or_default();
                e.0 += 1;
                e.1 += usize::from(ok[i]);
            }
        }
        if let Ok(s) = std::env::var("RACEFUZZ_SHOW") {
            let m: usize = s.parse().unwrap_or(0);
            for (i, w) in why.iter().enumerate().filter(|(_, w)| w.is_some()).take(m) {
                println!("--- program {}: {}", seg_start + i, w.as_ref().unwrap());
                print!("{}", render_fn(&progs[i], seg_start + i));
            }
        }
        let mut seg_shown = 0usize;
        for i in 0..n {
            if !(ok[i] && !condemned[i].is_empty()) {
                continue;
            }
            findings_total += 1;
            let f = &condemned[i][0];
            let key = if f.contains("100000 steps") {
                "hold-too-long".to_string()
            } else if f.contains("deadlock") {
                "deadlock".to_string()
            } else if f.contains("before any value") {
                "value-not-there".to_string()
            } else if f.contains("without an order") {
                "race".to_string()
            } else if f.contains("owner") || f.contains("common") {
                "owner".to_string()
            } else {
                f.clone()
            };
            *hist.entry(key).or_default() += 1;
            if seg_shown < show_per_seg {
                seg_shown += 1;
                let small = shrink(d, reader, &progs[i]);
                println!("--- finding in program {} ({}): {}", seg_start + i, condemned[i].len(), condemned[i][0]);
                print!("{}", render_fn(&small, seg_start + i));
            }
        }
        eprintln!(
            "race-fuzz segment {}..{} done: {accepted_n} accepted so far, {findings_total} findings so far",
            seg_start,
            seg_start + n
        );
    }
    for tag in CONSTRUCTS {
        if let Some(&(tot, acc)) = per_tag.get(tag) {
            if tot > 0 {
                println!(
                    "race-fuzz construct {tag}: {acc}/{tot} accepted ({:.1}%), {acc}/{accepted_n} of accepted ({:.1}%)",
                    100.0 * acc as f64 / tot as f64,
                    100.0 * acc as f64 / accepted_n.max(1) as f64
                );
            }
        }
    }
    println!(
        "race-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), {shared_acc} with real sharing ({:.1}% of accepted), {} findings",
        100.0 * accepted_n as f64 / count.max(1) as f64,
        100.0 * shared_acc as f64 / accepted_n.max(1) as f64,
        findings_total
    );
    for (name, c) in &hist {
        println!("race-fuzz finding {name}: {c}");
    }
    let fifth = accepted_n * 5 >= count;
    let shared_ok = accepted_n == 0 || shared_acc * 2 >= accepted_n;
    if !fifth {
        println!("race-fuzz: fewer than a fifth accepted, the test says little");
    }
    if !shared_ok {
        println!("race-fuzz: fewer than half of the accepted programs share for real");
    }
    findings_total == 0 && fifth && shared_ok
}

