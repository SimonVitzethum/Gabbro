//! Borrow fuzz: small random programs over one record with an owner, an optional of references, a list of
//! references, a plain reference and nested parts. Each program is written as Gabbro text for the checker
//! (`sem` and `bor`) and run in the tiny interpreter below, which marks ended memory and writes to a place
//! while a live reference to it is read afterwards. The interpreter decides from its own cells and write
//! log; it shares no borrow logic with the checker. A program the checker accepts but the interpreter
//! condemns is a finding, printed shrunk to its smallest shape the command here still finds.
//! Statements are takes of references (by copy, by reference, by method and function results, from a
//! walk), reads, copies of a reference, stores, writes that end what references reach, calls of two or
//! three arguments in all those forms, an owned value given over in a call, `defer` and `defer else`
//! blocks whose bodies read, write and free through borrows and stored references, `return` and `break`
//! exits, loops that take all the owners of a fresh list apart, and expressions that join reads through
//! borrows with calls that change something, computed left to right. A failing `?` can stand between the arguments
//! of a call, and inside a `take_all` loop no `?` or `return` is generated, as the remaining owners
//! would leak there.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::bor;
use crate::sem;
use std::collections::HashMap;
use std::sync::Arc;

pub const PREAMBLE: &str = r#"declare app: domain(memory: 1 << 20);

use std.list.List;

pub record Part {
    pub value: u64;
}

pub record Node {
    pub value: u64;
    pub part: Part;
}

record Inner {
    pub peek: optional[&Node];
    pub deep: optional[&Node];
    pub plain: u64;
}

record Box {
    pub root: own[Node];
    pub peek: optional[&Node];
    pub direct: &Node;
    pub refs: List[&Node];
    pub inner: Inner;
}

fn fresh_node(v: u64) -> own[Node] else OutOfMemory
    uses allocate
{
    return memory.allocate(Node(value: v, part: Part(value: v))) else fail OutOfMemory();
}

fn end_root(b: &mut Box, v: u64) else OutOfMemory
    uses allocate
{
    let fresh = fresh_node(v)?;
    b.root.replace(fresh).free();
}

fn clear_peek(p: &mut optional[&Node]) {
    *p = .none;
}

fn Box.peek_copy(self: &Box) -> optional[&Node] from self.peek {
    return self.peek;
}

fn Box.get_peek(self: &Box) -> &Node from self.peek else OutOfMemory {
    match self.peek {
        .some(n) => { return n; }
        .none => { fail OutOfMemory(); }
    }
}

fn Box.root_ref(self: &Box) -> &Node from self {
    return &*self.root;
}

fn Box.each_ref(self: &Box) -> &[]&Node from self {
    return self.refs.items();
}

fn Box.root_mut(self: &mut Self) -> &mut Node from self {
    return &mut *self.root;
}

fn two_rw(read: &Node, written: &mut Node) {
    written.value = read.value;
}

fn two_rw_rev(written: &mut Node, read: &Node) {
    written.value = read.value;
}

fn three_rwr(r1: &Node, written: &mut Node, r2: &Node) {
    written.value = r1.value +% r2.value;
}

fn two_rr(a: &Node, b: &Node) -> u64 {
    return a.value +% b.value;
}

fn give(x: &Node) -> &Node from x {
    return x;
}

pub type IdN = fn(x: &Node) -> &Node from x;

fn apply[F: IdN](f: F, n: &Node) -> &Node from n {
    return f(n);
}

@ends fn take_with_written(written: &mut Node, owned: own[Node]) {
    written.value = 1;
    owned.free();
}

@ends fn take_with_read(read: &Node, owned: own[Node]) -> u64 {
    owned.free();
    return read.value;
}

fn clear_peek_v(p: &mut optional[&Node]) -> u64 {
    *p = .none;
    return 1;
}

fn end_root_v(b: &mut Box, v: u64) -> u64 else OutOfMemory
    uses allocate
{
    end_root(b, v)?;
    return 1;
}

fn clear_refs_v(refs: &mut List[&Node]) -> u64 {
    refs.clear();
    return 1;
}

fn set_plain(plain: &mut u64) -> u64 {
    *plain = 3;
    return 1;
}

fn Box.drop_peek(self: &mut Self) -> u64 {
    self.peek = .none;
    return 1;
}

record Two {
    pub a: u64;
    pub b: u64;
}

fn sum3(a: u64, b: u64, c: u64) -> u64 {
    return a +% b +% c;
}

fn read_then(read: &Node, v: u64) -> u64 {
    return read.value +% v;
}

fn then_read(v: u64, read: &Node) -> u64 {
    return read.value +% v;
}

fn write_then(written: &mut Node, v: u64) -> u64 {
    written.value = v;
    return v;
}

fn fresh_owners() -> List[own[Node]] else OutOfMemory
    uses allocate
{
    let mut xs: List[own[Node]] = List.create(2)?;
    defer else free_nodes(xs);
    for i in 0 ..< 2 {
        let node = fresh_node(i as u64)?;
        xs.push(node) else { node.free(); fail OutOfMemory(); }
    }
    return xs;
}

fn free_nodes(xs: List[own[Node]]) {
    for x in xs.take_all() { x.free(); }
}

"#;

/// A place of the record, or of a local that holds a copy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Place {
    Peek,
    InnerPeek,
    InnerDeep,
    RefsElem(usize),
    Direct,
    Held(usize),
    RefsList,
    Root,
    InnerPlain,
}

fn place_id(p: Place) -> usize {
    match p {
        Place::Peek => 0,
        Place::InnerPeek => 1,
        Place::InnerDeep => 2,
        Place::RefsElem(i) => 10 + i,
        Place::Direct => 20,
        Place::Held(s) => 30 + s,
        Place::RefsList => 40,
        Place::Root => 50,
        Place::InnerPlain => 60,
    }
}

fn place_expr(p: Place) -> String {
    match p {
        Place::Peek => "b.peek".into(),
        Place::InnerPeek => "b.inner.peek".into(),
        Place::InnerDeep => "b.inner.deep".into(),
        Place::RefsElem(i) => format!("b.refs.items()[{i}]"),
        Place::Direct => "b.direct".into(),
        Place::Held(s) => format!("held{s}"),
        Place::RefsList => "b.refs".into(),
        Place::Root => "b.root".into(),
        Place::InnerPlain => "b.inner.plain".into(),
    }
}

const OPTIONAL: [Place; 3] = [Place::Peek, Place::InnerPeek, Place::InnerDeep];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Way {
    MatchCopy,
    MatchRef,
    MatchMut,
    IfLetCopy,
    IfLetRef,
    LetElseCopy,
    LetElseRef,
    RefVarMatch,
    CopyVarMatchRef,
    DerefMatch,
    DirectCopy,
    IndexCopy,
    IndexRef,
    MethodPeekCopy,
    MethodGet,
    RootRef,
    WalkItems,
    WalkMethod,
    OwnedRef,
    /// `&b.root_ref().part`: a part of what a call gives.
    RootPart,
    /// `&mut b.root_mut().part`
    RootPartMut,
}

#[derive(Clone, Debug)]
enum WriteOp {
    ClearPeek,
    ClearPeekHelper,
    ClearInnerPeek,
    ClearInnerDeep,
    TakePeek,
    EndRootCall,
    EndRootDirect(String),
    ClearRefs,
    WritePlain,
    WriteHeld(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CallShape {
    TwoRW,
    TwoRWRev,
    ThreeRWR,
    TwoRR,
    TakeWritten,
    TakeRead,
}

#[derive(Clone, Debug)]
enum CallArg {
    ReadBind { name: String, deref: bool },
    Direct,
    RefsElem(usize),
    RootRefResult,
    GetPeekResult,
    GiveBind { name: String, deref: bool },
    ClosureBind { name: String, deref: bool },
    RootMutDeref,
    RootMutResult,
}

#[derive(Clone, Debug)]
enum OwnedArg {
    Fresh,
    Local(String),
}

#[derive(Clone, Debug)]
enum Stmt {
    Take { name: String, way: Way, place: Place, idx: usize, slot: usize, src: String, inner: Vec<Stmt> },
    Read { name: String },
    CopyBind { from: String, to: String },
    WriteBind { name: String },
    Store { name: String, deref: bool, target: Place },
    Write { op: WriteOp },
    Call { shape: CallShape, args: Vec<CallArg>, owned: Option<OwnedArg> },
    LetOwnedBlock { name: String, freed: bool, inner: Vec<Stmt> },
    Defer { inner: Vec<Stmt> },
    DeferElse { inner: Vec<Stmt> },
    Return,
    Break,
    TakeAll { name: String, list: String, inner: Vec<Stmt> },
    /// One expression whose parts are computed left to right, some of them calls that change something.
    Eval { join: Join, parts: Vec<Part> },
}

/// How an expression joins its parts.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Join {
    /// `a +% b +% c`
    Sum,
    /// `sum3(a, b, c)`
    Args,
    /// `read_then(ref, sum of the rest)`: the call reads through the reference after the rest is computed.
    RefFirst,
    /// `then_read(sum of the others, ref)`
    RefLast,
    /// `write_then(&mut root, rest)`
    WriteFirst,
    /// `Two(a: x, b: y).a`
    Literal,
    /// `[x, y][0]`
    Array,
    /// `x == 9 && y == 9`: the second part is computed only in some runs; the interpreter runs it.
    And,
    /// `name.value = rest`
    Assign(String),
    /// `b.root_mut().part.value = rest`: the place is found first.
    AssignResult,
    /// `name.value +%= rest`: what the place holds is read after the rest.
    Compound(String),
    /// `if x == y { acc += name.value; }`: a read in the block after the condition.
    Cond(String),
}

#[derive(Clone, Debug)]
enum Part {
    Value(String),
    Place(CallArg),
    Change(WriteOp),
    Ref(CallArg),
}

#[derive(Clone, Debug)]
pub struct Prog {
    ops: Vec<Stmt>,
}

// ---------------- the interpreter ----------------

#[derive(Clone)]
struct Cell {
    alive: bool,
}

#[derive(Clone)]
struct State {
    cells: Vec<Cell>,
    root: Option<usize>,
    peek: Option<usize>,
    direct: usize,
    refs: Vec<usize>,
    inner_peek: Option<usize>,
    inner_deep: Option<usize>,
    held: Vec<Option<usize>>,
}

impl State {
    fn new() -> State {
        // Reachable states only: a reference stored in the record never points at the
        // record's own owner cell (storing it there is refused where it is built),
        // so the stored references point at cells owned elsewhere (1 and 2), which
        // no operation on this record ends; cell 0 is the plain reference's cell.
        State {
            cells: vec![
                Cell { alive: true },
                Cell { alive: true },
                Cell { alive: true },
            ],
            root: Some(1),
            peek: Some(2),
            direct: 0,
            refs: vec![2],
            inner_peek: Some(2),
            inner_deep: Some(0),
            held: vec![],
        }
    }
    fn storage(&self, p: Place) -> Option<usize> {
        match p {
            Place::Peek => self.peek,
            Place::InnerPeek => self.inner_peek,
            Place::InnerDeep => self.inner_deep,
            Place::RefsElem(i) => self.refs.get(i).copied(),
            Place::Direct => Some(self.direct),
            Place::Held(s) => self.held.get(s).copied().flatten(),
            Place::Root => self.root,
            Place::RefsList | Place::InnerPlain => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Key {
    Place(usize),
    Cell(usize),
}

#[derive(Clone, Debug)]
enum BKind {
    Cell(usize),
    Place(Place),
    PlaceMut(Place),
}

#[derive(Clone)]
struct BindRec {
    kind: BKind,
    at: u64,
    keys: Vec<Key>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Exit {
    Fail,
    Return,
    Break(u64),
}

struct Exec {
    st: State,
    t: u64,
    writes: Vec<(u64, Key, Option<usize>)>,
    binds: Vec<BindRec>,
    findings: Vec<String>,
    replay: bool,
    /// A push past the list's room fails the program (`else fail`), as in the text.
    stopped: bool,
    /// Owned locals by name: the cell each one owns.
    owned: HashMap<String, usize>,
    /// `defer` and `defer else` blocks registered in the blocks now being left, each with the
    /// scopes it closes over and whether it runs on a failure alone.
    defers: Vec<(HashMap<String, usize>, HashMap<String, usize>, Vec<Stmt>, bool)>,
    /// How the walk out of the blocks met so far leaves: a failure, a `return`, or a `break`.
    exit: Option<Exit>,
    loops: Vec<u64>,
    next_loop: u64,
}

/// The binding a way of taking a reference makes, if the value it takes from is there.
fn creation_kind(st: &State, way: Way, place: Place, idx: usize, slot: usize) -> Option<BKind> {
    let cell = |p: Place| st.storage(p).map(BKind::Cell);
    match way {
        Way::MatchCopy | Way::IfLetCopy | Way::LetElseCopy | Way::DerefMatch => cell(place),
        Way::MatchRef | Way::IfLetRef | Way::LetElseRef | Way::RefVarMatch => {
            st.storage(place).map(|_| BKind::Place(place))
        }
        Way::MatchMut => st.storage(place).map(|_| BKind::PlaceMut(place)),
        Way::CopyVarMatchRef => st.storage(place).map(|_| BKind::Place(Place::Held(slot))),
        Way::DirectCopy => Some(BKind::Cell(st.direct)),
        Way::IndexCopy => st.refs.get(idx).map(|c| BKind::Cell(*c)),
        Way::IndexRef => st.refs.get(idx).map(|_| BKind::Place(Place::RefsElem(idx))),
        Way::MethodPeekCopy | Way::MethodGet => st.peek.map(BKind::Cell),
        Way::RootRef | Way::RootPart | Way::RootPartMut => st.root.map(BKind::Cell),
        Way::WalkItems | Way::WalkMethod | Way::OwnedRef => None,
    }
}

impl Exec {
    fn new(replay: bool) -> Exec {
        Exec { st: State::new(), t: 0, writes: vec![], binds: vec![], findings: vec![], replay, stopped: false, owned: HashMap::new(), defers: vec![], exit: None, loops: vec![], next_loop: 0 }
    }
    fn leave(&mut self, e: Exit) {
        if self.exit.is_none() {
            self.exit = Some(e);
            self.stopped = true;
        }
    }
    /// A failing `?` (or `else fail`): the blocks it leaves run their `defer` blocks as it goes.
    fn fail(&mut self) {
        self.leave(Exit::Fail);
    }
    fn do_return(&mut self) {
        self.leave(Exit::Return);
    }
    fn do_break(&mut self) {
        let to = self.loops.last().copied().unwrap_or(0);
        self.leave(Exit::Break(to));
    }
    /// One block: the `defer` blocks it registered run when it is left, latest first — the plain
    /// ones on every exit, the `defer else` ones only on a failure — and the exit goes on.
    fn apply_block(&mut self, ops: &[Stmt], scope: &mut HashMap<String, usize>) {
        let marker = self.defers.len();
        self.apply_ops(ops, scope);
        let kind = self.exit;
        let entries: Vec<_> = self.defers.drain(marker..).collect();
        let saved = self.owned.clone();
        for (bscope, oscope, inner, on_error) in entries.iter().rev() {
            if *on_error && kind != Some(Exit::Fail) {
                continue;
            }
            self.run_defer(bscope, oscope, inner);
        }
        self.owned = saved;
    }
    fn run_defer(&mut self, bscope: &HashMap<String, usize>, oscope: &HashMap<String, usize>, inner: &[Stmt]) {
        let saved = (self.exit, self.stopped);
        self.exit = None;
        self.stopped = false;
        let owned = std::mem::replace(&mut self.owned, oscope.clone());
        let mut scope = bscope.clone();
        self.apply_block(inner, &mut scope);
        self.owned = owned;
        (self.exit, self.stopped) = saved;
    }
    fn fresh_cell(&mut self) -> usize {
        self.st.cells.push(Cell { alive: true });
        self.st.cells.len() - 1
    }
    fn end_cell(&mut self, c: usize) {
        let t = self.tick();
        if c < self.st.cells.len() {
            self.st.cells[c].alive = false;
        }
        self.writes.push((t, Key::Cell(c), None));
    }
    fn tick(&mut self) -> u64 {
        self.t += 1;
        self.t
    }
    fn flag(&mut self, s: String) {
        if self.replay {
            self.findings.push(s);
        }
    }
    fn log_write(&mut self, key: Key, writer: Option<usize>) {
        let t = self.tick();
        self.writes.push((t, key, writer));
    }
    fn set_storage(&mut self, p: Place, v: Option<usize>) {
        self.log_write(Key::Place(place_id(p)), None);
        match p {
            Place::Peek => self.st.peek = v,
            Place::InnerPeek => self.st.inner_peek = v,
            Place::InnerDeep => self.st.inner_deep = v,
            Place::Held(s) => {
                while self.st.held.len() <= s {
                    self.st.held.push(None);
                }
                self.st.held[s] = v;
            }
            _ => {}
        }
    }
    fn end_root(&mut self) {
        let t = self.tick();
        self.st.cells.push(Cell { alive: true });
        let fresh = self.st.cells.len() - 1;
        if let Some(old) = self.st.root.take() {
            self.st.cells[old].alive = false;
        }
        self.st.root = Some(fresh);
        self.writes.push((t, Key::Place(place_id(Place::Root)), None));
    }
    fn new_bind(&mut self, kind: BKind) -> usize {
        let t = self.tick();
        let keys = match kind {
            BKind::Cell(c) => vec![Key::Cell(c)],
            BKind::Place(p) | BKind::PlaceMut(p) => {
                let mut k = vec![Key::Place(place_id(p))];
                if let Some(c) = self.st.storage(p) {
                    k.push(Key::Cell(c));
                }
                k
            }
        };
        self.binds.push(BindRec { kind, at: t, keys });
        self.binds.len() - 1
    }
    fn resolve(&self, rec: &BindRec) -> Option<usize> {
        match rec.kind {
            BKind::Cell(c) => Some(c),
            BKind::Place(p) | BKind::PlaceMut(p) => self.st.storage(p),
        }
    }
    fn written_after(&self, rec: &BindRec, id: usize, t: u64) -> Option<Key> {
        rec.keys.iter().find(|k| {
            self.writes.iter().any(|(wt, wk, wr)| wk == *k && *wt > rec.at && *wt <= t && *wr != Some(id))
        }).copied()
    }
    fn read_bind(&mut self, id: usize, what: &str) {
        let t = self.tick();
        let rec = self.binds[id].clone();
        match self.resolve(&rec) {
            None => self.flag(format!("{what}: reads through a reference whose place was emptied")),
            Some(c) => {
                if !self.st.cells[c].alive {
                    self.flag(format!("{what}: reads ended memory (cell {c})"));
                } else if let Some(k) = self.written_after(&rec, id, t) {
                    self.flag(format!("{what}: reads after a write to {k:?} while the reference lives"));
                }
            }
        }
    }
    fn write_bind(&mut self, id: usize, what: &str) {
        let t = self.tick();
        let rec = self.binds[id].clone();
        match self.resolve(&rec) {
            None => self.flag(format!("{what}: writes through a reference whose place was emptied")),
            Some(c) => {
                if !self.st.cells[c].alive {
                    self.flag(format!("{what}: writes ended memory (cell {c})"));
                }
                self.writes.push((t, Key::Cell(c), Some(id)));
            }
        }
    }
    fn resolve_arg(&self, a: &CallArg, scope: &HashMap<String, usize>) -> Option<usize> {
        let bind_cell = |name: &str| scope.get(name).and_then(|id| self.resolve(&self.binds[*id]));
        match a {
            CallArg::ReadBind { name, .. } | CallArg::GiveBind { name, .. } | CallArg::ClosureBind { name, .. } => bind_cell(name),
            CallArg::Direct => Some(self.st.direct),
            CallArg::RefsElem(i) => self.st.refs.get(*i).copied(),
            CallArg::RootRefResult | CallArg::RootMutDeref | CallArg::RootMutResult => self.st.root,
            CallArg::GetPeekResult => self.st.peek,
        }
    }
    fn arg_keys(&self, a: &CallArg, scope: &HashMap<String, usize>) -> Vec<Key> {
        match a {
            CallArg::ReadBind { name, .. } | CallArg::GiveBind { name, .. } | CallArg::ClosureBind { name, .. } => {
                scope.get(name).map(|id| self.binds[*id].keys.clone()).unwrap_or_default()
            }
            _ => self.resolve_arg(a, scope).map(|c| vec![Key::Cell(c)]).unwrap_or_default(),
        }
    }
    fn call_read(&mut self, cell: Option<usize>, what: &str) {
        match cell {
            None => {}
            Some(c) if c >= self.st.cells.len() || !self.st.cells[c].alive => {
                self.flag(format!("{what}: reads ended memory (cell {c}) in one call"))
            }
            Some(_) => {}
        }
    }
    fn call_write(&mut self, cell: Option<usize>, reads: &[Option<usize>], what: &str) {
        let Some(c) = cell else { return };
        if c >= self.st.cells.len() || !self.st.cells[c].alive {
            self.flag(format!("{what}: writes ended memory (cell {c}) in one call"));
            return;
        }
        if reads.iter().any(|r| *r == Some(c)) {
            self.flag(format!("{what}: one call reads and writes cell {c} together"));
        }
        let id = self.new_bind(BKind::Cell(c));
        self.writes.push((self.t, Key::Cell(c), Some(id)));
    }
    fn apply_call(&mut self, shape: CallShape, args: &[CallArg], owned: &Option<OwnedArg>, scope: &HashMap<String, usize>) {
        // Arguments are computed left to right; a failing `?` among them ends the program
        // before the call, and its borrows never begin.
        let mut cells: Vec<Option<usize>> = vec![];
        for a in args {
            if matches!(a, CallArg::GetPeekResult) && self.st.peek.is_none() {
                self.fail();
                return;
            }
            cells.push(self.resolve_arg(a, scope));
        }
        let owned_cell = match owned {
            Some(OwnedArg::Fresh) => Some(self.fresh_cell()),
            Some(OwnedArg::Local(n)) => self.owned.get(n).copied(),
            None => None,
        };
        match shape {
            CallShape::TwoRW | CallShape::TwoRWRev => {
                let (r, w) = if shape == CallShape::TwoRW { (cells[0], cells[1]) } else { (cells[1], cells[0]) };
                self.call_read(r, "one call");
                self.call_write(w, &[r], "one call");
                let (ra, wa) = if shape == CallShape::TwoRW { (&args[0], &args[1]) } else { (&args[1], &args[0]) };
                let rk = self.arg_keys(ra, scope);
                let wk = self.arg_keys(wa, scope);
                if wk.iter().any(|k| rk.contains(k)) && r != w {
                    self.flag("one call: two arguments reach one place, one written".into());
                }
            }
            CallShape::ThreeRWR => {
                self.call_read(cells[0], "one call");
                self.call_read(cells[2], "one call");
                self.call_write(cells[1], &[cells[0], cells[2]], "one call");
            }
            CallShape::TwoRR => {
                self.call_read(cells[0], "one call");
                self.call_read(cells[1], "one call");
            }
            CallShape::TakeWritten => {
                if owned_cell.is_some() && owned_cell == cells[0] {
                    self.flag("one call: the written argument is the owned value given over".into());
                }
                self.call_write(cells[0], &[], "one call");
            }
            CallShape::TakeRead => {
                if let Some(c) = owned_cell {
                    self.end_cell(c);
                }
                self.call_read(cells[0], "one call");
            }
        }
        if matches!(shape, CallShape::TakeWritten) {
            if let Some(c) = owned_cell {
                self.end_cell(c);
            }
        }
        if let Some(OwnedArg::Local(n)) = owned {
            self.owned.remove(n);
        }
    }
    fn apply_write(&mut self, op: &WriteOp) {
        match op {
            WriteOp::ClearPeek | WriteOp::ClearPeekHelper | WriteOp::TakePeek => {
                self.set_storage(Place::Peek, None)
            }
            WriteOp::ClearInnerPeek => self.set_storage(Place::InnerPeek, None),
            WriteOp::ClearInnerDeep => self.set_storage(Place::InnerDeep, None),
            WriteOp::EndRootCall | WriteOp::EndRootDirect(_) => self.end_root(),
            WriteOp::ClearRefs => {
                self.log_write(Key::Place(place_id(Place::RefsList)), None);
                self.st.refs.clear();
            }
            WriteOp::WritePlain => {
                self.log_write(Key::Place(place_id(Place::InnerPlain)), None);
            }
            WriteOp::WriteHeld(s) => self.set_storage(Place::Held(*s), None),
        }
    }
    /// The parts of one expression in their order; what a call is given as a reference is used when
    /// the call runs, after all its arguments are computed.
    fn apply_eval(&mut self, join: &Join, parts: &[Part], scope: &HashMap<String, usize>) {
        let mut late: Vec<(usize, bool)> = vec![];
        if *join == Join::AssignResult {
            if let Some(c) = self.st.root {
                late.push((self.new_bind(BKind::Cell(c)), true));
            }
        }
        for (i, p) in parts.iter().enumerate() {
            match p {
                Part::Value(name) => {
                    if let Some(id) = scope.get(name).copied() {
                        self.read_bind(id, &format!("read of {name} in an expression"));
                    }
                }
                Part::Place(a) => {
                    let c = self.resolve_arg(a, scope);
                    self.call_read(c, "expression");
                }
                Part::Change(op) => self.apply_write(op),
                Part::Ref(a) => {
                    if matches!(a, CallArg::GetPeekResult) && self.st.peek.is_none() {
                        self.fail();
                        return;
                    }
                    let named = match a {
                        CallArg::ReadBind { name, .. } | CallArg::GiveBind { name, .. } | CallArg::ClosureBind { name, .. } => scope.get(name).copied(),
                        _ => None,
                    };
                    let id = named.or_else(|| self.resolve_arg(a, scope).map(|c| self.new_bind(BKind::Cell(c))));
                    if let Some(id) = id {
                        late.push((id, *join == Join::WriteFirst && i == 0));
                    }
                }
            }
        }
        for (id, write) in late {
            if write {
                self.write_bind(id, "a call after its arguments");
            } else {
                self.read_bind(id, "a call after its arguments");
            }
        }
        match join {
            Join::Assign(n) => {
                if let Some(id) = scope.get(n).copied() {
                    self.write_bind(id, "assignment after its value");
                }
            }
            Join::Compound(n) => {
                if let Some(id) = scope.get(n).copied() {
                    self.read_bind(id, "compound assignment after its value");
                    self.write_bind(id, "compound assignment after its value");
                }
            }
            Join::Cond(n) => {
                if let Some(id) = scope.get(n).copied() {
                    self.read_bind(id, "a block after its condition");
                }
            }
            _ => {}
        }
    }
    fn apply_ops(&mut self, ops: &[Stmt], scope: &mut HashMap<String, usize>) {
        for s in ops {
            if self.stopped {
                return;
            }
            self.apply_stmt(s, scope);
        }
    }
    fn apply_stmt(&mut self, s: &Stmt, scope: &mut HashMap<String, usize>) {
        match s {
            Stmt::Take { name, way, place, idx, slot, src, inner } => {
                let saved = scope.clone();
                let saved_owned = self.owned.clone();
                if matches!(way, Way::WalkItems | Way::WalkMethod) {
                    let id = self.next_loop;
                    self.next_loop += 1;
                    self.loops.push(id);
                    for c in self.st.refs.clone() {
                        let bid = self.new_bind(BKind::Cell(c));
                        self.binds[bid].keys.push(Key::Place(place_id(Place::RefsList)));
                        scope.insert(name.clone(), bid);
                        self.apply_block(inner, scope);
                        match self.exit {
                            Some(Exit::Break(t)) if t == id => {
                                self.exit = None;
                                self.stopped = false;
                                break;
                            }
                            Some(_) => break,
                            None => {}
                        }
                    }
                    self.loops.pop();
                } else {
                    if *way == Way::CopyVarMatchRef {
                        let v = self.st.storage(*place);
                        while self.st.held.len() <= *slot {
                            self.st.held.push(None);
                        }
                        self.st.held[*slot] = v;
                    }
                    let kind = if *way == Way::OwnedRef {
                        self.owned.get(src).map(|c| BKind::Cell(*c))
                    } else {
                        // A `match &mut place` bind is a `&mut` to the pointee it names, captured
                        // then; writing the stored reference afterwards does not move it.
                        match creation_kind(&self.st, *way, *place, *idx, *slot) {
                            Some(BKind::PlaceMut(p)) => self.st.storage(p).map(BKind::Cell).or(Some(BKind::PlaceMut(p))),
                            k => k,
                        }
                    };
                    if let Some(kind) = kind {
                        let id = self.new_bind(kind);
                        scope.insert(name.clone(), id);
                        self.apply_block(inner, scope);
                    }
                }
                *scope = saved;
                self.owned = saved_owned;
            }
            Stmt::Read { name } => {
                if let Some(id) = scope.get(name).copied() {
                    self.read_bind(id, &format!("read of {name}"));
                }
            }
            Stmt::CopyBind { from, to } => {
                if let Some(id) = scope.get(from).copied() {
                    let kind = self.binds[id].kind.clone();
                    let nid = self.new_bind(kind);
                    scope.insert(to.clone(), nid);
                }
            }
            Stmt::WriteBind { name } => {
                if let Some(id) = scope.get(name).copied() {
                    self.write_bind(id, &format!("write through {name}"));
                }
            }
            Stmt::Store { name, target, .. } => {
                if let Some(id) = scope.get(name).copied() {
                    let rec = self.binds[id].clone();
                    let cell = self.resolve(&rec);
                    match target {
                        Place::RefsList => {
                            if let Some(c) = cell {
                                if self.st.refs.len() >= 8 {
                                    self.fail();
                                } else {
                                    self.log_write(Key::Place(place_id(Place::RefsList)), None);
                                    self.st.refs.push(c);
                                }
                            }
                        }
                        p => {
                            if let Some(c) = cell {
                                self.set_storage(*p, Some(c));
                            }
                        }
                    }
                }
            }
            Stmt::Write { op } => self.apply_write(op),
            Stmt::Eval { join, parts } => {
                let scope = scope.clone();
                self.apply_eval(join, parts, &scope);
            }
            Stmt::Call { shape, args, owned } => {
                let scope = scope.clone();
                self.apply_call(*shape, args, owned, &scope);
            }
            Stmt::LetOwnedBlock { name, freed, inner } => {
                let saved_owned = self.owned.clone();
                let c = self.fresh_cell();
                self.owned.insert(name.clone(), c);
                self.apply_block(inner, scope);
                if *freed && self.exit.is_none() {
                    self.end_cell(c);
                }
                self.owned = saved_owned;
            }
            Stmt::Defer { inner } => {
                let entry = (scope.clone(), self.owned.clone(), inner.clone(), false);
                self.defers.push(entry);
            }
            Stmt::DeferElse { inner } => {
                let entry = (scope.clone(), self.owned.clone(), inner.clone(), true);
                self.defers.push(entry);
            }
            Stmt::Return => self.do_return(),
            Stmt::Break => self.do_break(),
            Stmt::TakeAll { name, inner, .. } => {
                let saved = scope.clone();
                let saved_owned = self.owned.clone();
                let id = self.next_loop;
                self.next_loop += 1;
                self.loops.push(id);
                for _ in 0..2 {
                    let c = self.fresh_cell();
                    let idb = self.new_bind(BKind::Cell(c));
                    scope.insert(name.clone(), idb);
                    self.apply_block(inner, scope);
                    self.end_cell(c);
                    if self.stopped {
                        break;
                    }
                }
                self.loops.pop();
                *scope = saved;
                self.owned = saved_owned;
            }
        }
    }
}

pub fn replay(p: &Prog) -> Vec<String> {
    let mut e = Exec::new(true);
    let mut scope = HashMap::new();
    e.apply_block(&p.ops, &mut scope);
    e.findings
}

// ---------------- generation ----------------

#[derive(Clone)]
struct BSim {
    name: String,
    kind: BKind,
    /// The binding is a reference to a reference (`&&Node`, a walk or `&elem`),
    /// so a store of it stands written `*name`; the others are `&Node` themselves.
    refref: bool,
    /// Passed to a call as `&Node` it stands written `*name` (a reference to a reference).
    deref: bool,
    /// The binding is an owner from a `take_all` loop, not a reference.
    owned: bool,
    /// How the binding was taken; copies keep it.
    src: Way,
}

struct Gen {
    rng: Rng,
    exec: Exec,
    uid: usize,
    held: usize,
    /// Inside a `take_all` loop: no `?` or `return` may leave it (the remaining owners would leak).
    no_exit: usize,
    /// Inside a `defer` body: only reads, writes and frees through what is already in scope stand there.
    in_defer: usize,
    /// Inside a loop body a `break` may end the block.
    in_loop: usize,
    /// Owned locals given over in a call so far, in generation order.
    moved_owned: Vec<String>,
}

const WAY_OPTIONAL: [Way; 12] = [
    Way::MatchCopy,
    Way::MatchRef,
    Way::MatchMut,
    Way::IfLetCopy,
    Way::IfLetRef,
    Way::LetElseCopy,
    Way::LetElseRef,
    Way::RefVarMatch,
    Way::CopyVarMatchRef,
    Way::DerefMatch,
    Way::MethodPeekCopy,
    Way::MethodGet,
];

impl Gen {
    fn dummy_kind(way: Way, place: Place, idx: usize, slot: usize) -> BKind {
        match way {
            Way::MatchRef | Way::IfLetRef | Way::LetElseRef | Way::RefVarMatch => BKind::Place(place),
            Way::MatchMut => BKind::PlaceMut(place),
            Way::CopyVarMatchRef => BKind::Place(Place::Held(slot)),
            Way::IndexRef => BKind::Place(Place::RefsElem(idx)),
            _ => BKind::Cell(0),
        }
    }
    fn gen_block(&mut self, scope: &mut Vec<BSim>, owned: &mut Vec<String>, depth: usize, count: usize, apply: bool) -> Vec<Stmt> {
        let base = scope.len();
        let base_owned = owned.len();
        let mut out = vec![];
        for _ in 0..count {
            let s = self.gen_one(scope, owned, depth, apply);
            if apply {
                let mut smap: HashMap<String, usize> = scope.iter().map(|b| {
                    let id = self.exec.new_bind(b.kind.clone());
                    (b.name.clone(), id)
                }).collect();
                self.exec.apply_ops(std::slice::from_ref(&s), &mut smap);
            }
            out.push(s);
        }
        scope.truncate(base);
        owned.truncate(base_owned);
        out
    }
    fn gen_read_arg(&mut self, scope: &[BSim]) -> CallArg {
        let binds: Vec<&BSim> = scope.iter().filter(|b| !b.owned).collect();
        match self.rng.to(10) {
            0 | 1 | 2 if !binds.is_empty() => {
                let b = self.rng.of(&binds);
                CallArg::ReadBind { name: b.name.clone(), deref: b.deref }
            }
            3 if !binds.is_empty() => {
                let b = self.rng.of(&binds);
                CallArg::GiveBind { name: b.name.clone(), deref: b.deref }
            }
            4 if !binds.is_empty() => {
                let b = self.rng.of(&binds);
                CallArg::ClosureBind { name: b.name.clone(), deref: b.deref }
            }
            5 => CallArg::Direct,
            6 if !self.exec.st.refs.is_empty() => CallArg::RefsElem(self.rng.to(self.exec.st.refs.len())),
            7 => CallArg::RootRefResult,
            8 if self.no_exit == 0 => CallArg::GetPeekResult,
            8 => CallArg::Direct,
            _ if !binds.is_empty() => {
                let b = self.rng.of(&binds);
                CallArg::ReadBind { name: b.name.clone(), deref: b.deref }
            }
            _ => CallArg::Direct,
        }
    }
    fn gen_write_arg(&mut self, _scope: &[BSim]) -> CallArg {
        if self.rng.to(2) == 0 {
            CallArg::RootMutDeref
        } else {
            CallArg::RootMutResult
        }
    }
    /// A reading argument from a source outside the record's stored references, where one is in scope.
    fn gen_read_arg_safe(&mut self, scope: &[BSim]) -> CallArg {
        let safe: Vec<&BSim> = scope.iter().filter(|b| !b.owned && matches!(b.src, Way::OwnedRef | Way::IndexCopy | Way::WalkItems | Way::WalkMethod)).collect();
        if safe.is_empty() {
            if self.rng.to(2) == 0 {
                let idx = if self.exec.st.refs.is_empty() { 0 } else { self.rng.to(self.exec.st.refs.len()) };
                return CallArg::RefsElem(idx);
            }
            return self.gen_read_arg(scope);
        }
        let b = self.rng.of(&safe);
        CallArg::ReadBind { name: b.name.clone(), deref: b.deref }
    }
    fn gen_write_arg_safe(&mut self, _scope: &[BSim]) -> CallArg {
        CallArg::RootMutDeref
    }
    fn gen_call(&mut self, scope: &[BSim], owned: &mut Vec<String>, depth: usize) -> Stmt {
        let shape = if depth >= 1 {
            match self.rng.to(10) {
                0..=4 => CallShape::TwoRR,
                5..=7 => CallShape::TakeRead,
                8 => CallShape::TwoRW,
                _ => CallShape::TakeWritten,
            }
        } else {
            match self.rng.to(12) {
                0 | 1 => CallShape::TwoRW,
                2 => CallShape::TwoRWRev,
                3 => CallShape::ThreeRWR,
                4 | 5 | 6 => CallShape::TwoRR,
                7 | 8 | 9 => CallShape::TakeWritten,
                _ => CallShape::TakeRead,
            }
        };
        let shape = if self.no_exit > 0 && matches!(shape, CallShape::TakeWritten | CallShape::TakeRead) && owned.is_empty() {
            if shape == CallShape::TakeWritten { CallShape::TwoRW } else { CallShape::TwoRR }
        } else {
            shape
        };
        let safe = self.rng.to(3) > 0;
        let rd = |g: &mut Self| if safe { g.gen_read_arg_safe(scope) } else { g.gen_read_arg(scope) };
        let wr = |g: &mut Self| if safe && matches!(shape, CallShape::TwoRW | CallShape::TwoRWRev | CallShape::ThreeRWR) { g.gen_write_arg_safe(scope) } else { g.gen_write_arg(scope) };
        let args = match shape {
            CallShape::TwoRW => vec![rd(self), wr(self)],
            CallShape::TwoRWRev => vec![wr(self), rd(self)],
            CallShape::ThreeRWR => vec![rd(self), wr(self), rd(self)],
            CallShape::TwoRR => vec![rd(self), rd(self)],
            CallShape::TakeWritten => vec![wr(self)],
            CallShape::TakeRead => vec![rd(self)],
        };
        let owned_arg = if matches!(shape, CallShape::TakeWritten | CallShape::TakeRead) {
            if !owned.is_empty() && (self.no_exit > 0 || self.rng.to(3) > 0) {
                let i = self.rng.to(owned.len());
                let name = owned.remove(i);
                self.moved_owned.push(name.clone());
                Some(OwnedArg::Local(name))
            } else {
                Some(OwnedArg::Fresh)
            }
        } else {
            None
        };
        Stmt::Call { shape, args, owned: owned_arg }
    }
    fn gen_change(&mut self) -> WriteOp {
        match self.rng.to(if self.no_exit > 0 { 6 } else { 9 }) {
            0 => WriteOp::ClearPeek,
            1 => WriteOp::ClearPeekHelper,
            2 => WriteOp::ClearInnerPeek,
            3 => WriteOp::ClearInnerDeep,
            4 => WriteOp::ClearRefs,
            5 => WriteOp::WritePlain,
            _ => WriteOp::EndRootCall,
        }
    }
    /// An expression with a changing call among its parts, beside what is borrowed.
    fn gen_eval(&mut self, scope: &[BSim]) -> Stmt {
        let binds: Vec<BSim> = scope.iter().filter(|b| !b.owned).cloned().collect();
        let written = binds.iter().find(|b| matches!(b.kind, BKind::PlaceMut(_))).cloned();
        let join = match self.rng.to(15) {
            14 => Join::AssignResult,
            0 | 1 => Join::Sum,
            2 | 3 => Join::Args,
            4 | 5 => Join::RefFirst,
            6 => Join::RefLast,
            7 => Join::WriteFirst,
            8 => Join::Literal,
            9 => Join::Array,
            10 => Join::And,
            11 if !binds.is_empty() => Join::Cond(self.rng.of(&binds).name.clone()),
            12 | 13 => match written {
                Some(b) if self.rng.to(2) == 0 => Join::Assign(b.name),
                Some(b) => Join::Compound(b.name),
                None => Join::Args,
            },
            _ => Join::Sum,
        };
        let value = |g: &mut Self| {
            if !binds.is_empty() && g.rng.to(4) > 0 {
                Part::Value(g.rng.of(&binds).name.clone())
            } else {
                Part::Place(if g.rng.to(2) == 0 { CallArg::Direct } else { CallArg::RootRefResult })
            }
        };
        let change = Part::Change(self.gen_change());
        let parts = match &join {
            Join::RefFirst => {
                let r = Part::Ref(if self.rng.to(4) == 0 { CallArg::RootMutDeref } else { self.gen_read_arg(scope) });
                let r = if matches!(r, Part::Ref(CallArg::RootMutDeref)) { Part::Ref(CallArg::RootRefResult) } else { r };
                if self.rng.to(2) == 0 { vec![r, change, value(self)] } else { vec![r, value(self), change] }
            }
            Join::RefLast => {
                let r = Part::Ref(self.gen_read_arg(scope));
                vec![value(self), change, r]
            }
            Join::WriteFirst => vec![Part::Ref(self.gen_write_arg(scope)), value(self), change],
            Join::Assign(_) | Join::AssignResult | Join::Compound(_) | Join::Cond(_) | Join::Literal | Join::Array | Join::And => {
                if self.rng.to(3) == 0 { vec![change, value(self)] } else { vec![value(self), change] }
            }
            Join::Sum | Join::Args => {
                let (a, b) = (value(self), value(self));
                match self.rng.to(3) {
                    0 => vec![change, a, b],
                    1 => vec![a, change, b],
                    _ => vec![a, b, change],
                }
            }
        };
        Stmt::Eval { join, parts }
    }
    /// A `defer` body: it reads, writes and frees through the borrows and stored references in
    /// scope, and holds no `?`, `return` or `break` out of itself.
    fn gen_defer(&mut self, scope: &mut Vec<BSim>, owned: &mut Vec<String>, depth: usize, on_error: bool) -> Stmt {
        let n = 1 + self.rng.to(3);
        self.in_defer += 1;
        self.no_exit += 1;
        let inner = self.gen_block(scope, owned, depth + 1, n, false);
        self.no_exit -= 1;
        self.in_defer -= 1;
        if on_error { Stmt::DeferElse { inner } } else { Stmt::Defer { inner } }
    }
    fn gen_defer_op(&mut self, scope: &mut Vec<BSim>, owned: &mut Vec<String>, depth: usize) -> Stmt {
        if self.rng.to(8) == 0 {
            return self.gen_eval(scope);
        }
        let roll = self.rng.to(100);
        if roll < 32 && !scope.is_empty() {
            let b = self.rng.of(scope);
            return Stmt::Read { name: b.name.clone() };
        }
        if roll < 42 {
            if let Some(b) = scope.iter().find(|b| matches!(b.kind, BKind::PlaceMut(_))).cloned() {
                return Stmt::WriteBind { name: b.name };
            }
        }
        if roll < 62 {
            let ops: [WriteOp; 7] = [
                WriteOp::ClearPeek,
                WriteOp::ClearPeekHelper,
                WriteOp::ClearInnerPeek,
                WriteOp::ClearInnerDeep,
                WriteOp::TakePeek,
                WriteOp::ClearRefs,
                WriteOp::WritePlain,
            ];
            let op = ops[self.rng.to(ops.len())].clone();
            return Stmt::Write { op };
        }
        if roll < 76 {
            let a = self.gen_read_arg_safe(scope);
            let b = self.gen_read_arg_safe(scope);
            return Stmt::Call { shape: CallShape::TwoRR, args: vec![a, b], owned: None };
        }
        if roll < 84 && !scope.is_empty() {
            let storeable: Vec<&BSim> = scope.iter().filter(|b| !matches!(b.kind, BKind::PlaceMut(_)) && !b.owned).collect();
            if !storeable.is_empty() {
                let b = self.rng.of(&storeable);
                let target = self.rng.of(&[Place::Peek, Place::InnerPeek, Place::InnerDeep]);
                return Stmt::Store { name: b.name.clone(), deref: b.refref, target };
            }
        }
        if roll < 92 && !scope.is_empty() {
            let srcs: Vec<BSim> = scope.iter().filter(|b| !b.owned).cloned().collect();
            if !srcs.is_empty() {
                let b = self.rng.of(&srcs).clone();
                self.uid += 1;
                let to = format!("keep{}", self.uid);
                scope.push(BSim { name: to.clone(), kind: b.kind.clone(), refref: b.refref, deref: b.deref, owned: false, src: b.src });
                return Stmt::CopyBind { from: b.name, to };
            }
        }
        if self.in_defer < 2 {
            let on_error = self.rng.to(2) == 0;
            return self.gen_defer(scope, owned, depth + 1, on_error);
        }
        if !scope.is_empty() {
            let b = self.rng.of(scope);
            return Stmt::Read { name: b.name.clone() };
        }
        Stmt::Write { op: WriteOp::WritePlain }
    }
    fn gen_one(&mut self, scope: &mut Vec<BSim>, owned: &mut Vec<String>, depth: usize, apply: bool) -> Stmt {
        if self.in_defer > 0 {
            return self.gen_defer_op(scope, owned, depth);
        }
        if self.rng.to(7) == 0 {
            return self.gen_eval(scope);
        }
        let roll = self.rng.to(100);
        if depth < 3 && roll < 36 {
            return self.gen_take(scope, owned, depth);
        }
        if roll < 46 && !scope.is_empty() {
            let b = self.rng.of(scope);
            return Stmt::Read { name: b.name };
        }
        if roll < 54 && !scope.is_empty() {
            let srcs: Vec<BSim> = scope.iter().filter(|b| !b.owned).cloned().collect();
            if !srcs.is_empty() {
                let b = self.rng.of(&srcs).clone();
                self.uid += 1;
                let to = format!("keep{}", self.uid);
                scope.push(BSim { name: to.clone(), kind: b.kind.clone(), refref: b.refref, deref: b.deref, owned: false, src: b.src });
                return Stmt::CopyBind { from: b.name, to };
            }
        }
        if roll < 70 {
            return self.gen_call(scope, owned, depth);
        }
        if roll < 75 && depth == 0 {
            self.uid += 1;
            let name = format!("owned{}", self.uid);
            owned.push(name.clone());
            let n = 1 + self.rng.to(2);
            let moved_before = self.moved_owned.len();
            self.no_exit += 1;
            let inner = self.gen_block(scope, owned, depth + 1, n, false);
            self.no_exit -= 1;
            let freed = owned.contains(&name) && !self.moved_owned[moved_before..].contains(&name);
            owned.retain(|x| x != &name);
            return Stmt::LetOwnedBlock { name, freed, inner };
        }
        if roll < 86 && depth < 2 && !scope.is_empty() {
            let on_error = self.rng.to(2) == 0;
            return self.gen_defer(scope, owned, depth, on_error);
        }
        if roll < 89 && depth < 3 && self.no_exit == 0 {
            self.uid += 1;
            let (name, list) = (format!("node{}", self.uid), format!("owners{}", self.uid));
            scope.push(BSim { name: name.clone(), kind: BKind::Cell(0), refref: false, deref: false, owned: true, src: Way::WalkItems });
            let n = 1 + self.rng.to(2);
            self.no_exit += 1;
            let inner = self.gen_block(scope, owned, depth + 1, n, false);
            self.no_exit -= 1;
            scope.pop();
            return Stmt::TakeAll { name, list, inner };
        }
        if roll < 92 {
            if let Some(b) = scope.iter().find(|b| matches!(b.kind, BKind::PlaceMut(_))).cloned() {
                let _ = apply;
                return Stmt::WriteBind { name: b.name };
            }
        }
        if !scope.is_empty() {
            let storeable: Vec<&BSim> = scope.iter().filter(|b| !matches!(b.kind, BKind::PlaceMut(_)) && !b.owned).collect();
            if !storeable.is_empty() && self.rng.to(2) == 0 {
                let b = self.rng.of(&storeable);
                let targets: &[Place] = if self.no_exit > 0 {
                    &[Place::Peek, Place::InnerPeek, Place::InnerDeep]
                } else {
                    &[Place::Peek, Place::InnerPeek, Place::InnerDeep, Place::RefsList]
                };
                let target = self.rng.of(targets);
                return Stmt::Store { name: b.name.clone(), deref: b.refref, target };
            }
        }
        let op = match self.rng.to(12) {
            0 => WriteOp::ClearPeek,
            1 => WriteOp::ClearPeekHelper,
            2 => WriteOp::ClearInnerPeek,
            3 => WriteOp::ClearInnerDeep,
            4 => WriteOp::ClearPeek,
            5 => WriteOp::ClearInnerPeek,
            6 => WriteOp::TakePeek,
            7 => WriteOp::EndRootCall,
            8 => {
                self.uid += 1;
                WriteOp::EndRootDirect(format!("fresh{}", self.uid))
            }
            9 => WriteOp::ClearRefs,
            10 => WriteOp::WritePlain,
            _ => match scope.iter().find_map(|b| match b.kind {
                BKind::Place(Place::Held(s)) => Some(s),
                _ => None,
            }) {
                Some(s) => WriteOp::WriteHeld(s),
                None => WriteOp::WritePlain,
            },
        };
        let op = if self.no_exit > 0 && matches!(op, WriteOp::EndRootCall | WriteOp::EndRootDirect(_)) {
            WriteOp::WritePlain
        } else {
            op
        };
        Stmt::Write { op }
    }
    fn gen_take(&mut self, scope: &mut Vec<BSim>, owned: &mut Vec<String>, depth: usize) -> Stmt {
        let (way, place, idx) = match self.rng.to(16) {
            14 => (Way::RootPart, Place::Root, 0),
            15 => (Way::RootPartMut, Place::Root, 0),
            0 => (Way::DirectCopy, Place::Direct, 0),
            1 => (Way::RootRef, Place::Root, 0),
            2 => (Way::WalkItems, Place::RefsList, 0),
            3 => (Way::WalkMethod, Place::RefsList, 0),
            4 => (Way::IndexCopy, Place::RefsElem(0), self.rng.to(self.exec.st.refs.len().max(1))),
            5 => (Way::IndexRef, Place::RefsElem(0), self.rng.to(self.exec.st.refs.len().max(1))),
            _ => {
                let p = self.rng.of(&OPTIONAL);
                let mut w = self.rng.of(&WAY_OPTIONAL);
                if p != Place::Peek && matches!(w, Way::MethodPeekCopy | Way::MethodGet) {
                    w = Way::MatchCopy;
                }
                (w, p, 0)
            }
        };
        let (way, place, idx, src) = if self.rng.to(9) == 0 && !owned.is_empty() {
            let s = self.rng.of(owned).clone();
            (Way::OwnedRef, Place::Direct, 0, s)
        } else {
            (way, place, idx, String::new())
        };
        let way = if self.no_exit > 0 && matches!(way, Way::LetElseCopy | Way::LetElseRef | Way::MethodGet) {
            Way::MatchCopy
        } else {
            way
        };
        let slot = if way == Way::CopyVarMatchRef {
            self.held += 1;
            self.held - 1
        } else {
            0
        };
        let kind = creation_kind(&self.exec.st, way, place, idx, slot)
            .unwrap_or_else(|| Self::dummy_kind(way, place, idx, slot));
        let kind = if matches!(way, Way::WalkItems | Way::WalkMethod) {
            BKind::Cell(self.exec.st.refs.first().copied().unwrap_or(0))
        } else if way == Way::OwnedRef {
            self.exec.owned.get(&src).map(|c| BKind::Cell(*c)).unwrap_or(BKind::Cell(0))
        } else {
            kind
        };
        self.uid += 1;
        let tname = format!("node{}", self.uid);
        let refref = matches!(way, Way::WalkItems | Way::WalkMethod | Way::IndexRef);
        let deref = refref;
        // A part is no whole node: it is read, and given to nothing.
        let part = matches!(way, Way::RootPart | Way::RootPartMut);
        scope.push(BSim { name: tname.clone(), kind, refref, deref, owned: part, src: way });
        let n_inner = 1 + self.rng.to(4);
        let walk = matches!(way, Way::WalkItems | Way::WalkMethod);
        if walk {
            self.in_loop += 1;
        }
        let mut inner = self.gen_block(scope, owned, depth + 1, n_inner, false);
        if walk {
            self.in_loop -= 1;
        }
        // The shape the borrow rules must refuse: a `defer` reads this block's borrow at the
        // block's end, after what follows it here writes the place the borrow reaches.
        if self.no_exit == 0 && self.in_defer == 0 && self.rng.to(3) == 0 {
            let write = match (way, place) {
                (_, Place::Peek) if matches!(way, Way::MatchRef | Way::IfLetRef | Way::LetElseRef | Way::RefVarMatch | Way::MatchMut) => Some(WriteOp::ClearPeek),
                (_, Place::InnerPeek) if matches!(way, Way::MatchRef | Way::IfLetRef | Way::LetElseRef | Way::RefVarMatch | Way::MatchMut) => Some(WriteOp::ClearInnerPeek),
                (_, Place::InnerDeep) if matches!(way, Way::MatchRef | Way::IfLetRef | Way::LetElseRef | Way::RefVarMatch | Way::MatchMut) => Some(WriteOp::ClearInnerDeep),
                (Way::CopyVarMatchRef, _) => Some(WriteOp::WriteHeld(slot)),
                (Way::RootRef | Way::RootPart | Way::RootPartMut, _) => Some(WriteOp::EndRootCall),
                _ => None,
            };
            if let Some(w) = write {
                let body = vec![Stmt::Read { name: tname.clone() }];
                let mut pat = if place == Place::Peek && self.rng.to(4) == 0 {
                    vec![Stmt::DeferElse { inner: body }, Stmt::Write { op: w }, Stmt::Call { shape: CallShape::TakeRead, args: vec![CallArg::GetPeekResult], owned: Some(OwnedArg::Fresh) }]
                } else {
                    vec![Stmt::Defer { inner: body }, Stmt::Write { op: w }]
                };
                inner.retain(|s| !names_in(s, &tname));
                pat.extend(inner);
                inner = pat;
            }
        }
        // An exit at the end of the block, where the block's own `defer` blocks run. Only a
        // block that another way passes by may end in one, or what follows it never runs.
        let conditional = matches!(way, Way::MatchCopy | Way::MatchRef | Way::MatchMut | Way::MethodPeekCopy | Way::IfLetCopy | Way::IfLetRef);
        if self.no_exit == 0 && self.in_defer == 0 && self.rng.to(4) == 0 {
            if walk || conditional && self.in_loop > 0 {
                inner.push(if self.rng.to(2) == 0 { Stmt::Break } else { Stmt::Return });
            } else if conditional {
                inner.push(Stmt::Return);
            }
        }
        scope.pop();
        Stmt::Take { name: tname, way, place, idx, slot, src, inner }
    }
}

/// Does the statement name this binding anywhere below it?
fn names_in(s: &Stmt, name: &str) -> bool {
    match s {
        Stmt::Read { name: n } | Stmt::WriteBind { name: n } => n == name,
        Stmt::CopyBind { from, .. } => from == name,
        Stmt::Store { name: n, .. } => n == name,
        Stmt::Eval { join, parts } => {
            matches!(join, Join::Assign(n) | Join::Compound(n) | Join::Cond(n) if n == name)
                || parts.iter().any(|p| match p {
                    Part::Value(n) => n == name,
                    Part::Ref(CallArg::ReadBind { name: n, .. } | CallArg::GiveBind { name: n, .. } | CallArg::ClosureBind { name: n, .. }) => n == name,
                    _ => false,
                })
        }
        Stmt::Call { args, .. } => args.iter().any(|a| matches!(a, CallArg::ReadBind { name: n, .. } | CallArg::GiveBind { name: n, .. } | CallArg::ClosureBind { name: n, .. } if n == name)),
        Stmt::Take { inner, .. } | Stmt::Defer { inner } | Stmt::DeferElse { inner } | Stmt::LetOwnedBlock { inner, .. } | Stmt::TakeAll { inner, .. } => inner.iter().any(|x| names_in(x, name)),
        _ => false,
    }
}

pub fn gen_program(seed: u64) -> Prog {
    let mut g = Gen { rng: Rng(seed), exec: Exec::new(false), uid: 0, held: 0, no_exit: 0, in_defer: 0, in_loop: 0, moved_owned: vec![] };
    let count = 2 + g.rng.to(4);
    let ops = g.gen_block(&mut vec![], &mut vec![], 0, count, true);
    Prog { ops }
}

// ---------------- rendering ----------------

fn ind(n: usize) -> String {
    "    ".repeat(n)
}

fn render_write(op: &WriteOp, out: &mut Vec<String>, d: usize) {
    let p = ind(d);
    match op {
        WriteOp::ClearPeek => out.push(format!("{p}b.peek = .none;")),
        WriteOp::ClearPeekHelper => out.push(format!("{p}clear_peek(&mut b.peek);")),
        WriteOp::ClearInnerPeek => out.push(format!("{p}b.inner.peek = .none;")),
        WriteOp::ClearInnerDeep => out.push(format!("{p}b.inner.deep = .none;")),
        WriteOp::TakePeek => out.push(format!("{p}b.peek.take();")),
        WriteOp::EndRootCall => out.push(format!("{p}end_root(b, 9)?;")),
        WriteOp::EndRootDirect(f) => {
            out.push(format!("{p}let {f} = fresh_node(9)?;"));
            out.push(format!("{p}b.root.replace({f}).free();"));
        }
        WriteOp::ClearRefs => out.push(format!("{p}b.refs.clear();")),
        WriteOp::WritePlain => out.push(format!("{p}b.inner.plain = 3;")),
        WriteOp::WriteHeld(s) => out.push(format!("{p}held{s} = .none;")),
    }
}

fn render_ops(ops: &[Stmt], out: &mut Vec<String>, d: usize) {
    for s in ops {
        render_stmt(s, out, d);
    }
}

fn render_match(way: Way, head: String, name: &str, inner: &[Stmt], out: &mut Vec<String>, d: usize) {
    let p = ind(d);
    let bind = if way == Way::MatchMut { format!("mut {name}") } else { name.to_string() };
    out.push(format!("{p}{head} {{"));
    out.push(format!("{}.some({bind}) => {{", ind(d + 1)));
    render_ops(inner, out, d + 2);
    out.push(format!("{}}}", ind(d + 1)));
    out.push(format!("{}.none => {{ }}", ind(d + 1)));
    out.push(format!("{p}}}"));
}

fn render_arg(a: &CallArg) -> String {
    let bind = |name: &str, deref: bool| if deref { format!("*{name}") } else { name.to_string() };
    match a {
        CallArg::ReadBind { name, deref } => bind(name, *deref),
        CallArg::Direct => "b.direct".into(),
        CallArg::RefsElem(i) => format!("b.refs.items()[{i}]"),
        CallArg::RootRefResult => "b.root_ref()".into(),
        CallArg::GetPeekResult => "b.get_peek()?".into(),
        CallArg::GiveBind { name, deref } => format!("give({})", bind(name, *deref)),
        CallArg::ClosureBind { name, deref } => format!("apply(|n| n, {})", bind(name, *deref)),
        CallArg::RootMutDeref => "&mut *b.root".into(),
        CallArg::RootMutResult => "b.root_mut()".into(),
    }
}

fn render_part(p: &Part) -> String {
    match p {
        Part::Value(n) => format!("{n}.value"),
        Part::Place(a) => format!("{}.value", render_arg(a)),
        Part::Ref(a) => render_arg(a),
        Part::Change(op) => match op {
            WriteOp::ClearPeek => "clear_peek_v(&mut b.peek)".into(),
            WriteOp::ClearPeekHelper => "b.drop_peek()".into(),
            WriteOp::ClearInnerPeek => "clear_peek_v(&mut b.inner.peek)".into(),
            WriteOp::ClearInnerDeep => "clear_peek_v(&mut b.inner.deep)".into(),
            WriteOp::ClearRefs => "clear_refs_v(&mut b.refs)".into(),
            WriteOp::EndRootCall => "end_root_v(b, 9)?".into(),
            _ => "set_plain(&mut b.inner.plain)".into(),
        },
    }
}

fn render_eval(join: &Join, parts: &[Part]) -> String {
    let xs: Vec<String> = parts.iter().map(render_part).collect();
    match join {
        Join::Sum => format!("acc = {};", xs.join(" +% ")),
        Join::Args => format!("acc = sum3({});", xs.join(", ")),
        Join::RefFirst => format!("acc = read_then({}, {});", xs[0], xs[1..].join(" +% ")),
        Join::RefLast => format!("acc = then_read({}, {});", xs[..xs.len() - 1].join(" +% "), xs[xs.len() - 1]),
        Join::WriteFirst => format!("acc = write_then({}, {});", xs[0], xs[1..].join(" +% ")),
        Join::Literal => format!("acc = Two(a: {}, b: {}).a;", xs[0], xs[1]),
        Join::Array => format!("acc = [{}, {}][0];", xs[0], xs[1]),
        Join::And => format!("if {} != 9 && {} != 9 {{ acc = 1; }}", xs[0], xs[1]),
        Join::AssignResult => format!("b.root_mut().part.value = {};", xs.join(" +% ")),
        Join::Assign(n) => format!("{n}.value = {};", xs.join(" +% ")),
        Join::Compound(n) => format!("{n}.value +%= {};", xs.join(" +% ")),
        Join::Cond(n) => format!("if {} == {} {{ acc = {n}.value; }}", xs[0], xs[1]),
    }
}

fn render_stmt(s: &Stmt, out: &mut Vec<String>, d: usize) {
    let p = ind(d);
    match s {
        Stmt::Eval { join, parts } => out.push(format!("{p}{}", render_eval(join, parts))),
        Stmt::Read { name } => out.push(format!("{p}acc += {name}.value;")),
        Stmt::CopyBind { from, to } => out.push(format!("{p}let {to} = {from};")),
        Stmt::WriteBind { name } => out.push(format!("{p}{name}.value = 3;")),
        Stmt::Store { name, deref, target } => {
            let e = if *deref { format!("*{name}") } else { name.clone() };
            if *target == Place::RefsList {
                out.push(format!("{p}b.refs.push({e}) else fail OutOfMemory();"));
            } else {
                out.push(format!("{p}{} = .some({e});", place_expr(*target)));
            }
        }
        Stmt::Write { op } => render_write(op, out, d),
        Stmt::Call { shape, args, owned } => {
            let xs: Vec<String> = args.iter().map(render_arg).collect();
            let ow = |o: &OwnedArg| match o {
                OwnedArg::Fresh => "fresh_node(1)?".to_string(),
                OwnedArg::Local(n) => n.clone(),
            };
            match shape {
                CallShape::TwoRW => out.push(format!("{p}two_rw({}, {});", xs[0], xs[1])),
                CallShape::TwoRWRev => out.push(format!("{p}two_rw_rev({}, {});", xs[0], xs[1])),
                CallShape::ThreeRWR => out.push(format!("{p}three_rwr({}, {}, {});", xs[0], xs[1], xs[2])),
                CallShape::TwoRR => out.push(format!("{p}acc += two_rr({}, {});", xs[0], xs[1])),
                CallShape::TakeWritten => out.push(format!("{p}take_with_written({}, {});", xs[0], ow(owned.as_ref().unwrap()))),
                CallShape::TakeRead => out.push(format!("{p}acc += take_with_read({}, {});", xs[0], ow(owned.as_ref().unwrap()))),
            }
        }
        Stmt::LetOwnedBlock { name, freed, inner } => {
            out.push(format!("{p}{{"));
            out.push(format!("{}let {name} = fresh_node(1)?;", ind(d + 1)));
            render_ops(inner, out, d + 1);
            if *freed {
                out.push(format!("{}{name}.free();", ind(d + 1)));
            }
            out.push(format!("{p}}}"));
        }
        Stmt::Defer { inner } => {
            out.push(format!("{p}defer {{"));
            render_ops(inner, out, d + 1);
            out.push(format!("{p}}}"));
        }
        Stmt::DeferElse { inner } => {
            out.push(format!("{p}defer else {{"));
            render_ops(inner, out, d + 1);
            out.push(format!("{p}}}"));
        }
        Stmt::Return => out.push(format!("{p}return acc;")),
        Stmt::Break => out.push(format!("{p}break;")),
        Stmt::TakeAll { name, list, inner } => {
            out.push(format!("{p}let mut {list} = fresh_owners()?;"));
            out.push(format!("{p}for {name} in {list}.take_all() {{"));
            render_ops(inner, out, d + 1);
            out.push(format!("{}{name}.free();", ind(d + 1)));
            out.push(format!("{p}}}"));
        }
        Stmt::Take { name, way, place, idx, slot, src, inner } => {
            let pe = place_expr(*place);
            match way {
                Way::MatchCopy => render_match(*way, format!("match {pe}"), name, inner, out, d),
                Way::MatchRef => render_match(*way, format!("match &{pe}"), name, inner, out, d),
                Way::MatchMut => render_match(*way, format!("match &mut {pe}"), name, inner, out, d),
                Way::MethodPeekCopy => render_match(*way, "match b.peek_copy()".into(), name, inner, out, d),
                Way::IfLetCopy | Way::IfLetRef => {
                    let a = if *way == Way::IfLetRef { "&" } else { "" };
                    out.push(format!("{p}if let .some({name}) = {a}{pe} {{"));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::LetElseCopy | Way::LetElseRef => {
                    let a = if *way == Way::LetElseRef { "&" } else { "" };
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let .some({name}) = {a}{pe} else return 0;", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::RefVarMatch => {
                    out.push(format!("{p}{{"));
                    let rn = name.replacen("node", "r", 1);
                    out.push(format!("{}let {rn} = &{pe};", ind(d + 1)));
                    render_match(*way, format!("match {rn}"), name, inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::DerefMatch => {
                    out.push(format!("{p}{{"));
                    let rn = name.replacen("node", "r", 1);
                    out.push(format!("{}let {rn} = &{pe};", ind(d + 1)));
                    render_match(*way, format!("match *{rn}"), name, inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::CopyVarMatchRef => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let mut held{} = {pe};", ind(d + 1), slot));
                    render_match(*way, format!("match &held{slot}"), name, inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::DirectCopy => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = b.direct;", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::IndexCopy => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = b.refs.items()[{idx}];", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::IndexRef => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = &b.refs.items()[{idx}];", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::MethodGet => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = b.get_peek()?;", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::RootRef => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = b.root_ref();", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::RootPart | Way::RootPartMut => {
                    let of = if *way == Way::RootPart { "&b.root_ref()" } else { "&mut b.root_mut()" };
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = {of}.part;", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::WalkItems => {
                    out.push(format!("{p}for {name} in b.refs.items() {{"));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::WalkMethod => {
                    out.push(format!("{p}for {name} in b.each_ref() {{"));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
                Way::OwnedRef => {
                    out.push(format!("{p}{{"));
                    out.push(format!("{}let {name} = &*{src};", ind(d + 1)));
                    render_ops(inner, out, d + 1);
                    out.push(format!("{p}}}"));
                }
            }
        }
    }
}

pub fn render_fn(p: &Prog, idx: usize) -> String {
    let mut out = vec![
        format!("fn probe_{idx}(b: &mut Box) -> u64 else OutOfMemory"),
        "    uses allocate".into(),
        "{".into(),
        "    let mut acc: u64 = 0;".into(),
    ];
    render_ops(&p.ops, &mut out, 1);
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
    let files = vec![("borfuzz.gab".to_string(), text)];
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let first = ranges.first().map_or(0, |r| r.0);
    let mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if file == "borfuzz.gab" {
            assert!(line >= first, "the preamble is refused in line {line}: {name}: {text}");
            for (i, (a, b)) in ranges.iter().enumerate() {
                if line >= *a && line <= *b {
                    bad[i] = true;
                    if why[i].is_none() {
                        why[i] = Some(format!("{name}: {}", text));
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
            Stmt::Take { inner: x, .. } | Stmt::Defer { inner: x } | Stmt::DeferElse { inner: x } | Stmt::TakeAll { inner: x, .. } | Stmt::LetOwnedBlock { inner: x, .. } => Some(x),
            _ => None,
        };
        if let Some(x) = inner {
            for v in sub_variants(x) {
                let mut ops2 = ops.to_vec();
                ops2[i] = match s {
                    Stmt::Take { name, way, place, idx, slot, src, .. } => {
                        Stmt::Take { name: name.clone(), way: *way, place: *place, idx: *idx, slot: *slot, src: src.clone(), inner: v }
                    }
                    Stmt::Defer { .. } => Stmt::Defer { inner: v },
                    Stmt::DeferElse { .. } => Stmt::DeferElse { inner: v },
                    Stmt::LetOwnedBlock { name, freed, .. } => Stmt::LetOwnedBlock { name: name.clone(), freed: *freed, inner: v },
                    Stmt::TakeAll { name, list, .. } => Stmt::TakeAll { name: name.clone(), list: list.clone(), inner: v },
                    _ => unreachable!(),
                };
                out.push(ops2);
            }
        }
    }
    out
}

pub fn shrink(d: &Doc, reader: &Arc<Reader>, p: &Prog) -> Prog {
    let mut cur = p.clone();
    loop {
        let cands: Vec<Prog> = sub_variants(&cur.ops).into_iter()
            .map(|ops| Prog { ops })
            .filter(|c| !replay(c).is_empty())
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

const CONSTRUCTS: [&str; 27] = [
    "eval-assign-result",
    "eval-sum",
    "eval-args",
    "eval-ref-first",
    "eval-ref-last",
    "eval-write-first",
    "eval-literal",
    "eval-array",
    "eval-and",
    "eval-assign",
    "eval-compound",
    "eval-cond",
    "eval-of-borrow",
    "call-2args",
    "call-3args",
    "copy-arg",
    "stored-arg",
    "result-arg",
    "owned-arg",
    "owned-local",
    "defer",
    "defer-else",
    "return-exit",
    "break-exit",
    "take-all",
    "fail-arg",
    "copy-bind",
];

fn constructs(p: &Prog) -> std::collections::BTreeSet<&'static str> {
    fn walk(ops: &[Stmt], keeps: &std::collections::BTreeSet<String>, out: &mut std::collections::BTreeSet<&'static str>) {
        for s in ops {
            match s {
                Stmt::Eval { join, parts } => {
                    out.insert(match join {
                        Join::Sum => "eval-sum",
                        Join::Args => "eval-args",
                        Join::RefFirst => "eval-ref-first",
                        Join::RefLast => "eval-ref-last",
                        Join::WriteFirst => "eval-write-first",
                        Join::Literal => "eval-literal",
                        Join::Array => "eval-array",
                        Join::And => "eval-and",
                        Join::Assign(_) => "eval-assign",
                        Join::AssignResult => "eval-assign-result",
                        Join::Compound(_) => "eval-compound",
                        Join::Cond(_) => "eval-cond",
                    });
                    if parts.iter().any(|p| matches!(p, Part::Value(_) | Part::Ref(CallArg::ReadBind { .. }))) {
                        out.insert("eval-of-borrow");
                    }
                }
                Stmt::CopyBind { to, .. } => {
                    out.insert("copy-bind");
                    let _ = to;
                }
                Stmt::Call { args, owned, .. } => {
                    let n = args.len() + usize::from(owned.is_some());
                    out.insert(if n >= 3 { "call-3args" } else { "call-2args" });
                    if owned.is_some() {
                        out.insert("owned-arg");
                        if matches!(owned, Some(OwnedArg::Fresh)) {
                            out.insert("fail-arg");
                        }
                    }
                    for a in args {
                        match a {
                            CallArg::Direct | CallArg::RefsElem(_) | CallArg::RootMutDeref => {
                                out.insert("stored-arg");
                            }
                            CallArg::RootRefResult | CallArg::GetPeekResult | CallArg::GiveBind { .. } | CallArg::ClosureBind { .. } | CallArg::RootMutResult => {
                                out.insert("result-arg");
                            }
                            CallArg::ReadBind { name, .. } if keeps.contains(name) => {
                                out.insert("copy-arg");
                            }
                            _ => {}
                        }
                        if matches!(a, CallArg::GetPeekResult) {
                            out.insert("fail-arg");
                        }
                    }
                }
                Stmt::LetOwnedBlock { inner, .. } => {
                    out.insert("owned-local");
                    walk(inner, keeps, out);
                }
                Stmt::Defer { inner } => {
                    out.insert("defer");
                    walk(inner, keeps, out);
                }
                Stmt::DeferElse { inner } => {
                    out.insert("defer-else");
                    walk(inner, keeps, out);
                }
                Stmt::Return => {
                    out.insert("return-exit");
                }
                Stmt::Break => {
                    out.insert("break-exit");
                }
                Stmt::TakeAll { inner, .. } => {
                    out.insert("take-all");
                    walk(inner, keeps, out);
                }
                Stmt::Take { inner, .. } => walk(inner, keeps, out),
                _ => {}
            }
        }
    }
    let mut keeps = std::collections::BTreeSet::new();
    fn collect(ops: &[Stmt], keeps: &mut std::collections::BTreeSet<String>) {
        for s in ops {
            match s {
                Stmt::CopyBind { to, .. } => {
                    keeps.insert(to.clone());
                }
                Stmt::Take { inner, .. } | Stmt::Defer { inner } | Stmt::DeferElse { inner } | Stmt::TakeAll { inner, .. } | Stmt::LetOwnedBlock { inner, .. } => collect(inner, keeps),
                _ => {}
            }
        }
    }
    collect(&p.ops, &mut keeps);
    let mut out = std::collections::BTreeSet::new();
    walk(&p.ops, &keeps, &mut out);
    out
}

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let progs: Vec<Prog> = (0..count)
        .map(|i| {
            let p = gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)));
            p
        })
        .collect();
    let condemned: Vec<Vec<String>> = progs.iter().map(|p| {
        let v = replay(p);
        v
    }).collect();
    let jobs: Vec<Vec<Prog>> = progs.chunks(2000).map(|c| c.to_vec()).collect();
    let verdicts = work::each_of(8, jobs, |job| {
        let v = accepted(d, reader, &job);
        eprintln!("borrow-fuzz chunk of {} done: {} accepted", job.len(), v.0.iter().filter(|x| **x).count());
        v
    });
    let (ok, why): (Vec<bool>, Vec<Option<String>>) = (
        verdicts.iter().flat_map(|v| v.0.iter().copied()).collect(),
        verdicts.into_iter().flat_map(|v| v.1).collect(),
    );
    if std::env::var("BORFUZZ_DEBUG").is_ok() {
        let mut hist: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for w in why.iter().flatten() {
            *hist.entry(w.split(':').next().unwrap_or(w).to_string()).or_default() += 1;
        }
        for (n, c) in &hist {
            println!("borrow-fuzz refused {n}: {c}");
        }
        let mut shown = 0;
        for w in why.iter().flatten() {
            if shown < 12 {
                println!("borrow-fuzz example refusal: {w}");
                shown += 1;
            }
        }
    }
    let accepted_n = ok.iter().filter(|x| **x).count();
    if let Ok(n) = std::env::var("BORFUZZ_SHOW") {
        let n: usize = n.parse().unwrap_or(0);
        for (i, w) in why.iter().enumerate().filter(|(_, w)| w.is_some()).take(n) {
            println!("--- program {i}: {}", w.as_ref().unwrap());
            print!("{}", render_fn(&progs[i], i));
        }
    }
    for tag in CONSTRUCTS {
        let (tot, acc) = progs.iter().enumerate().fold((0usize, 0usize), |(t, a), (i, p)| {
            if constructs(p).contains(tag) {
                (t + 1, a + usize::from(ok[i]))
            } else {
                (t, a)
            }
        });
        if tot > 0 {
            println!(
                "borrow-fuzz construct {tag}: {acc}/{tot} accepted ({:.1}%), {acc}/{accepted_n} of accepted ({:.1}%)",
                100.0 * acc as f64 / tot as f64,
                100.0 * acc as f64 / accepted_n.max(1) as f64
            );
        }
    }
    let findings: Vec<usize> = (0..count).filter(|i| ok[*i] && !condemned[*i].is_empty()).collect();
    println!(
        "borrow-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), {} findings",
        100.0 * accepted_n as f64 / count.max(1) as f64,
        findings.len()
    );
    let condemned_n = condemned.iter().filter(|c| !c.is_empty()).count();
    let mut strict: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for i in 0..count {
        if !ok[i] && condemned[i].is_empty() {
            let reason = why[i].as_deref().map_or("?", |w| w.split(':').next().unwrap_or(w)).to_string();
            *strict.entry(reason).or_default() += 1;
        }
    }
    let strict_n: usize = strict.values().sum();
    let strict: Vec<String> = strict.iter().map(|(n, c)| format!("{n} {c}")).collect();
    println!(
        "borrow-fuzz: the interpreter condemns {condemned_n} programs, {} of them accepted; refused though no run condemns: {} ({})",
        findings.len(),
        strict_n,
        strict.join(", ")
    );
    for &i in findings.iter().take(10) {
        let small = shrink(d, reader, &progs[i]);
        println!("--- finding in program {i} ({}): {}", condemned[i].len(), condemned[i][0]);
        print!("{}", render_fn(&small, i));
    }
    let fifth = accepted_n * 5 >= count;
    if !fifth {
        println!("borrow-fuzz: fewer than a fifth accepted, the test says little");
    }
    findings.is_empty() && fifth
}
