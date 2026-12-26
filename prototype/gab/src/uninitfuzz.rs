//! Memory-without-contents fuzz: small random programs over a scalar, a record, an array and an
//! optional, with branches, loops over literal ranges, `&out` calls that may fail and defers.
//! Each program is written as Gabbro text for the checker (`sem`, `rules`, which carries the
//! written-parts rule, and `vc`, which reads what `written(x) == n` promises) and run in the
//! tiny interpreter below, which marks each part written or
//! not and condemns a read of a part that is not. The interpreter decides from its own flags;
//! it shares no logic with the checker. A program the checker accepts but the interpreter
//! condemns is a finding, printed shrunk to its smallest shape the command here still finds.
use crate::base::doc::Doc;
use crate::base::rng::Rng;
use crate::base::tree::Reader;
use crate::base::work;
use crate::pass::rules;
use crate::sem;
use std::sync::Arc;

pub const PREAMBLE: &str = r#"pub record P {
    pub a: u32;
    pub b: u32;
}
pub record Failed {
    pub code: u32;
}
pub fn show(x: u32) -> u32 { return x; }
pub fn all(xs: &[]u8) -> usize { return xs.len; }
pub fn see(p: &P) -> u32 { return p.a; }
pub fn mutshow(x: &mut u32) -> u32 { return *x; }
pub type Cap = fn(v: u32) -> u32;
fn apply[F: Cap](f: F, v: u32) -> u32 { return f(v); }
fn fill_whole(x: &out [4]u8) { x[0] = 1; x[1] = 2; x[2] = 3; x[3] = 4; }
fn fill_part(x: &out []u8) ensures written(x) == 2 { x[0] = 1; x[1] = 2; }
fn mayfail(x: &out [4]u8) else Failed {
    x[0] = 9;
    fail Failed(code: 1);
}
fn fill_dyn(x: &out []u8, n: usize) -> usize requires n <= x.len ensures result <= x.len && written(x) == result {
    for i in 0 ..< n { x[i] = 1; }
    return n;
}

"#;

#[derive(Clone, Copy, PartialEq)]
enum SInit {
    Uninit,
    NoValue,
    Lit,
}

#[derive(Clone, Copy, PartialEq)]
enum RInit {
    Uninit,
    NoValue,
    Partial,
    Full,
}

#[derive(Clone, Copy, PartialEq)]
enum AInit {
    Uninit,
    NoValue,
    Full,
    Partial,
}

#[derive(Clone, Debug)]
enum Stmt {
    WriteS,
    WriteField(bool),
    WriteIndex(usize),
    WriteRecord,
    WriteArray,
    ReadS,
    ReadField(bool),
    ReadIndex(usize),
    ReadSlice(usize, usize),
    ReadWholeRecord,
    ReadWholeArray,
    ReadMutS,
    CopyRead(usize),
    StoreRead(usize),
    Compare,
    MatchRead,
    Capture,
    Branch { then: Vec<Stmt>, els: Vec<Stmt> },
    LoopRangeWrite(usize, usize),
    LoopRangeReadAfter(usize, usize, usize),
    LoopRangeSliceAfter(usize, usize),
    LoopDynRead(usize),
    WhileWrite(usize),
    OutWhole,
    OutPart,
    OutFail(usize),
    OutFailQ,
    OutDynWhole(usize),
    OutDynGuarded(usize),
    DeferReadS,
    DeferWriteSRead,
    DeferElseReadS,
    TakeMatch(usize),
    MatchOpt,
    Return,
}

#[derive(Clone)]
pub struct Prog {
    s: SInit,
    r: RInit,
    a: AInit,
    ops: Vec<Stmt>,
}

// ---------------- generation ----------------

struct Gen {
    rng: Rng,
    uid: usize,
}

fn simple_op(g: &mut Gen) -> Stmt {
    match g.rng.to(8) {
        0 => Stmt::WriteS,
        1 => Stmt::WriteField(g.rng.to(2) == 0),
        2 => Stmt::WriteIndex(g.rng.to(4)),
        3 => Stmt::ReadS,
        4 => Stmt::ReadField(g.rng.to(2) == 0),
        5 => Stmt::ReadIndex(g.rng.to(4)),
        6 => Stmt::WriteRecord,
        _ => Stmt::WriteArray,
    }
}

impl Gen {
    fn op(&mut self) -> Stmt {
        match g_roll(self) {
            0..=4 => Stmt::WriteS,
            5..=8 => Stmt::WriteField(self.rng.to(2) == 0),
            9..=13 => Stmt::WriteIndex(self.rng.to(4)),
            14 => Stmt::WriteRecord,
            15 => Stmt::WriteArray,
            16..=19 => Stmt::ReadS,
            20..=22 => Stmt::ReadField(self.rng.to(2) == 0),
            23..=26 => Stmt::ReadIndex(self.rng.to(4)),
            27 => Stmt::ReadSlice(0, 1 + self.rng.to(4)),
            28 => Stmt::ReadWholeRecord,
            29 => Stmt::ReadWholeArray,
            30 => Stmt::ReadMutS,
            31 => {
                self.uid += 1;
                Stmt::CopyRead(self.uid)
            }
            32 => {
                self.uid += 1;
                Stmt::StoreRead(self.uid)
            }
            33 => Stmt::Compare,
            34 => Stmt::MatchRead,
            35 => Stmt::Capture,
            36..=43 => {
                let n1 = 1 + self.rng.to(2);
                let n2 = 1 + self.rng.to(2);
                Stmt::Branch {
                    then: (0..n1).map(|_| simple_op(self)).collect(),
                    els: (0..n2).map(|_| simple_op(self)).collect(),
                }
            }
            44..=46 => {
                self.uid += 1;
                Stmt::LoopRangeWrite(1 + self.rng.to(4), self.uid)
            }
            47..=48 => {
                self.uid += 1;
                let hi = 1 + self.rng.to(4);
                Stmt::LoopRangeReadAfter(hi, self.rng.to(hi), self.uid)
            }
            49 => {
                self.uid += 1;
                Stmt::LoopRangeSliceAfter(1 + self.rng.to(4), self.uid)
            }
            50 => {
                self.uid += 1;
                Stmt::LoopDynRead(self.uid)
            }
            51..=52 => {
                self.uid += 1;
                Stmt::WhileWrite(self.uid)
            }
            53..=54 => Stmt::OutWhole,
            55..=56 => Stmt::OutPart,
            57..=58 => Stmt::OutFail(self.rng.to(4)),
            59 => Stmt::OutFailQ,
            60 => {
                self.uid += 1;
                Stmt::OutDynWhole(self.uid)
            }
            61 => {
                self.uid += 1;
                Stmt::OutDynGuarded(self.uid)
            }
            62..=63 => Stmt::DeferReadS,
            64..=65 => Stmt::DeferWriteSRead,
            66 => Stmt::DeferElseReadS,
            67 => {
                self.uid += 1;
                Stmt::TakeMatch(self.uid)
            }
            68 => Stmt::MatchOpt,
            _ => Stmt::ReadS,
        }
    }
}

fn g_roll(g: &mut Gen) -> usize {
    g.rng.to(100)
}

pub fn gen_program(seed: u64) -> Prog {
    let mut g = Gen { rng: Rng(seed), uid: 0 };
    let s = match g.rng.to(100) {
        0..=54 => SInit::Lit,
        55..=79 => SInit::Uninit,
        _ => SInit::NoValue,
    };
    let r = match g.rng.to(100) {
        0..=49 => RInit::Full,
        50..=69 => RInit::Partial,
        70..=84 => RInit::Uninit,
        _ => RInit::NoValue,
    };
    let a = match g.rng.to(100) {
        0..=49 => AInit::Full,
        50..=64 => AInit::Partial,
        65..=84 => AInit::Uninit,
        _ => AInit::NoValue,
    };
    let n = 3 + g.rng.to(7);
    let ops: Vec<Stmt> = (0..n).map(|_| g.op()).collect();
    Prog { s, r, a, ops }
}

// ---------------- rendering ----------------

fn render_stmt(s: &Stmt, out: &mut Vec<String>, ind: usize) {
    let p = "    ".repeat(ind);
    match s {
        Stmt::WriteS => out.push(format!("{p}s = 1;")),
        Stmt::WriteField(true) => out.push(format!("{p}r.a = 1;")),
        Stmt::WriteField(false) => out.push(format!("{p}r.b = 2;")),
        Stmt::WriteIndex(i) => out.push(format!("{p}a[{i}] = 1;")),
        Stmt::WriteRecord => out.push(format!("{p}r = P(a: 1, b: 2);")),
        Stmt::WriteArray => out.push(format!("{p}a = [1, 2, 3, 4];")),
        Stmt::ReadS => out.push(format!("{p}*acc +%= show(s);")),
        Stmt::ReadField(true) => out.push(format!("{p}*acc +%= show(r.a);")),
        Stmt::ReadField(false) => out.push(format!("{p}*acc +%= show(r.b);")),
        Stmt::ReadIndex(i) => out.push(format!("{p}*acc +%= show(a[{i}] as u32);")),
        Stmt::ReadSlice(lo, hi) => out.push(format!("{p}*acc +%= all(&a[{lo} ..< {hi}]) as u32;")),
        Stmt::ReadWholeRecord => out.push(format!("{p}*acc +%= see(&r);")),
        Stmt::ReadWholeArray => out.push(format!("{p}*acc +%= all(&a) as u32;")),
        Stmt::ReadMutS => out.push(format!("{p}*acc +%= mutshow(&mut s);")),
        Stmt::CopyRead(u) => {
            out.push(format!("{p}let t{u}: u32 = r.b;"));
            out.push(format!("{p}*acc +%= show(t{u});"));
        }
        Stmt::StoreRead(u) => {
            out.push(format!("{p}let q{u}: P = P(a: r.b, b: 2);"));
            out.push(format!("{p}*acc +%= show(q{u}.a);"));
        }
        Stmt::Compare => out.push(format!("{p}if s == 1 {{ *acc +%= 1; }}")),
        Stmt::MatchRead => {
            out.push(format!("{p}match s {{"));
            out.push(format!("{p}    0 => {{ *acc +%= 1; }}"));
            out.push(format!("{p}    _ => {{ *acc +%= 2; }}"));
            out.push(format!("{p}}}"));
        }
        Stmt::Capture => out.push(format!("{p}*acc +%= apply(|v| v + s, 0);")),
        Stmt::Branch { then, els } => {
            out.push(format!("{p}if cond {{"));
            for x in then {
                render_stmt(x, out, ind + 1);
            }
            out.push(format!("{p}}} else {{"));
            for x in els {
                render_stmt(x, out, ind + 1);
            }
            out.push(format!("{p}}}"));
        }
        Stmt::LoopRangeWrite(hi, u) => {
            out.push(format!("{p}for lk{u} in 0 ..< {hi} {{ a[lk{u}] = 1; }}"));
        }
        Stmt::LoopRangeReadAfter(hi, i, u) => {
            out.push(format!("{p}for lk{u} in 0 ..< {hi} {{ a[lk{u}] = 1; }}"));
            out.push(format!("{p}*acc +%= show(a[{i}] as u32);"));
        }
        Stmt::LoopRangeSliceAfter(hi, u) => {
            out.push(format!("{p}for lk{u} in 0 ..< {hi} {{ a[lk{u}] = 1; }}"));
            out.push(format!("{p}*acc +%= all(&a[0 ..< {hi}]) as u32;"));
        }
        Stmt::LoopDynRead(u) => {
            out.push(format!("{p}for lk{u} in 0 ..< 4 {{ *acc +%= show(a[lk{u}] as u32); }}"));
        }
        Stmt::WhileWrite(u) => {
            out.push(format!("{p}let mut w{u}: u32 = 0;"));
            out.push(format!("{p}while w{u} < 3 {{ s = 7; w{u} += 1; }}"));
        }
        Stmt::OutWhole => out.push(format!("{p}fill_whole(&out a);")),
        Stmt::OutPart => out.push(format!("{p}fill_part(&out a);")),
        Stmt::OutFail(i) => out.push(format!("{p}mayfail(&out a) else {{ *acc +%= show(a[{i}] as u32); }}")),
        Stmt::OutFailQ => out.push(format!("{p}mayfail(&out a)?;")),
        Stmt::OutDynWhole(u) => {
            out.push(format!("{p}let dn{u} = fill_dyn(&out a, 2);"));
            out.push(format!("{p}*acc +%= all(&a) as u32;"));
        }
        Stmt::OutDynGuarded(u) => {
            out.push(format!("{p}let dn{u} = fill_dyn(&out a, 2);"));
            out.push(format!("{p}if dn{u} == 0 {{ }} else {{ *acc +%= show(a[0] as u32); }}"));
        }
        Stmt::DeferReadS => out.push(format!("{p}defer {{ *acc = s; }}")),
        Stmt::DeferWriteSRead => {
            out.push(format!("{p}defer {{ s = 1; }}"));
            out.push(format!("{p}*acc +%= show(s);"));
        }
        Stmt::DeferElseReadS => out.push(format!("{p}defer else {{ *acc = s; }}")),
        Stmt::TakeMatch(u) => {
            out.push(format!("{p}let tk{u} = o.take();"));
            out.push(format!("{p}match tk{u} {{"));
            out.push(format!("{p}    .some(v) => {{ *acc +%= show(v); }}"));
            out.push(format!("{p}    .none => {{ }}"));
            out.push(format!("{p}}}"));
        }
        Stmt::MatchOpt => {
            out.push(format!("{p}match o {{"));
            out.push(format!("{p}    .some(v) => {{ *acc +%= show(v); }}"));
            out.push(format!("{p}    .none => {{ }}"));
            out.push(format!("{p}}}"));
        }
        Stmt::Return => out.push(format!("{p}return;")),
    }
}

pub fn render_fn(p: &Prog, idx: usize) -> String {
    let mut out = vec![
        format!("fn probe_{idx}(acc: &mut u32, cond: bool) else Failed"),
        "{".into(),
    ];
    out.push(match p.s {
        SInit::Uninit => "    let mut s: u32 = uninit;".into(),
        SInit::NoValue => "    let mut s: u32;".into(),
        SInit::Lit => "    let mut s: u32 = 1;".into(),
    });
    out.push(match p.r {
        RInit::Uninit => "    let mut r: P = uninit;".into(),
        RInit::NoValue => "    let mut r: P;".into(),
        RInit::Partial => "    let mut r: P = P(a: 1, b: uninit);".into(),
        RInit::Full => "    let mut r: P = P(a: 1, b: 2);".into(),
    });
    out.push(match p.a {
        AInit::Uninit => "    let mut a: [4]u8 = uninit;".into(),
        AInit::NoValue => "    let mut a: [4]u8;".into(),
        AInit::Full => "    let mut a: [4]u8 = [1, 2, 3, 4];".into(),
        AInit::Partial => "    let mut a: [4]u8 = [1, uninit, 3, 4];".into(),
    });
    out.push("    let mut o: optional[u32] = .some(3);".into());
    let mut body = vec![];
    for s in &p.ops {
        render_stmt(s, &mut body, 1);
    }
    out.extend(body);
    out.push("}".into());
    out.push(String::new());
    out.join("\n")
}

// ---------------- the interpreter ----------------

#[derive(Clone, Copy, PartialEq)]
enum DeferKind {
    ReadS,
    WriteS,
    ElseReadS,
}

#[derive(Clone)]
struct IS {
    /// The value every generated branch tests: the parameter `cond`, never written.
    cond: Option<bool>,
    s: bool,
    ra: bool,
    rb: bool,
    a: [bool; 4],
    opt_some: bool,
    opt_payload: bool,
    defers: Vec<DeferKind>,
    exited: bool,
    failed: bool,
}

struct Exec {
    findings: Vec<String>,
}

impl Exec {
    fn read(&mut self, written: bool, what: &str) {
        if !written {
            self.findings.push(what.into());
        }
    }
    fn run_defer(&mut self, st: &IS, d: DeferKind) {
        match d {
            DeferKind::ReadS | DeferKind::ElseReadS => self.read(st.s, "defer read of scalar"),
            DeferKind::WriteS => {}
        }
    }
    fn ops(&mut self, ops: &[Stmt], states: &mut Vec<IS>) {
        for op in ops {
            let mut next: Vec<IS> = vec![];
            for mut st in states.drain(..) {
                self.op(op, &mut st, &mut next);
            }
            *states = next;
            if states.len() > 256 {
                states.truncate(256);
            }
            if states.is_empty() {
                return;
            }
        }
    }
    fn each(&mut self, ops: &[Stmt], st: IS, out: &mut Vec<IS>) {
        let mut v = vec![st];
        self.ops(ops, &mut v);
        out.extend(v);
    }
    fn op(&mut self, op: &Stmt, st: &mut IS, out: &mut Vec<IS>) {
        if st.exited {
            out.push(st.clone());
            return;
        }
        match op {
            Stmt::WriteS => st.s = true,
            Stmt::WriteField(true) => st.ra = true,
            Stmt::WriteField(false) => st.rb = true,
            Stmt::WriteIndex(i) => st.a[*i] = true,
            Stmt::WriteRecord => {
                st.ra = true;
                st.rb = true;
            }
            Stmt::WriteArray => st.a = [true; 4],
            Stmt::ReadS | Stmt::ReadMutS | Stmt::Compare | Stmt::MatchRead | Stmt::Capture => self.read(st.s, "scalar"),
            Stmt::ReadField(true) => self.read(st.ra, "record a"),
            Stmt::ReadField(false) => self.read(st.rb, "record b"),
            Stmt::ReadIndex(i) => self.read(st.a[*i], "array element"),
            Stmt::ReadSlice(lo, hi) => {
                for i in *lo..*hi {
                    self.read(st.a[i], "array slice");
                }
            }
            Stmt::ReadWholeRecord => {
                self.read(st.ra, "record a");
                self.read(st.rb, "record b");
            }
            Stmt::ReadWholeArray => {
                for i in 0..4 {
                    self.read(st.a[i], "array element");
                }
            }
            Stmt::CopyRead(_) | Stmt::StoreRead(_) => self.read(st.rb, "record b copied"),
            Stmt::Branch { then, els } => {
                // Every branch tests the same parameter, which nothing writes:
                // a state that took one way takes that way at every branch.
                if st.cond != Some(false) {
                    let mut t = st.clone();
                    t.cond = Some(true);
                    let mut v1 = vec![];
                    self.each(then, t, &mut v1);
                    out.extend(v1);
                }
                if st.cond != Some(true) {
                    let mut t = st.clone();
                    t.cond = Some(false);
                    let mut v2 = vec![];
                    self.each(els, t, &mut v2);
                    out.extend(v2);
                }
                return;
            }
            Stmt::LoopRangeWrite(hi, _) => {
                for i in 0..*hi {
                    st.a[i] = true;
                }
            }
            Stmt::LoopRangeReadAfter(hi, i, _) => {
                for j in 0..*hi {
                    st.a[j] = true;
                }
                self.read(st.a[*i], "array element after loop");
            }
            Stmt::LoopRangeSliceAfter(hi, _) => {
                for j in 0..*hi {
                    st.a[j] = true;
                }
                for j in 0..*hi {
                    self.read(st.a[j], "array slice after loop");
                }
            }
            Stmt::LoopDynRead(_) => {
                for i in 0..4 {
                    self.read(st.a[i], "array element in loop");
                }
            }
            Stmt::WhileWrite(_) => st.s = true,
            Stmt::OutWhole => st.a = [true; 4],
            Stmt::OutPart => {
                // `&out` hands over memory that holds no value yet (7.3); the callee
                // states a written prefix of 2, and that promise replaces the front.
                st.a = [true, true, false, false];
            }
            Stmt::OutFail(i) => {
                let mut ok = st.clone();
                ok.a = [true; 4];
                out.push(ok);
                let mut fail = st.clone();
                fail.a = [false; 4];
                self.read(fail.a[*i], "array element on failing way");
                out.push(fail);
                return;
            }
            Stmt::OutFailQ => {
                let mut ok = st.clone();
                ok.a = [true; 4];
                out.push(ok);
                let mut fail = st.clone();
                fail.a = [false; 4];
                fail.exited = true;
                fail.failed = true;
                out.push(fail);
                return;
            }
            Stmt::OutDynWhole(_) => {
                st.a = [true, true, false, false];
                for i in 0..4 {
                    self.read(st.a[i], "whole array behind a written prefix");
                }
            }
            Stmt::OutDynGuarded(_) => {
                st.a = [true, true, false, false];
                self.read(st.a[0], "array element behind a written prefix");
            }
            Stmt::DeferReadS => st.defers.push(DeferKind::ReadS),
            Stmt::DeferWriteSRead => {
                st.defers.push(DeferKind::WriteS);
                self.read(st.s, "scalar before its defer writes it");
            }
            Stmt::DeferElseReadS => st.defers.push(DeferKind::ElseReadS),
            Stmt::TakeMatch(_) => {
                if st.opt_some {
                    self.read(st.opt_payload, "taken optional");
                }
                st.opt_some = false;
                st.opt_payload = false;
            }
            Stmt::MatchOpt => {
                if st.opt_some {
                    self.read(st.opt_payload, "optional payload");
                }
            }
            Stmt::Return => st.exited = true,
        }
        out.push(st.clone());
    }
}

pub fn replay(p: &Prog) -> Vec<String> {
    let init = IS {
        cond: None,
        s: matches!(p.s, SInit::Lit),
        ra: matches!(p.r, RInit::Full | RInit::Partial),
        rb: matches!(p.r, RInit::Full),
        a: match p.a {
            AInit::Full => [true; 4],
            AInit::Partial => [true, false, true, true],
            _ => [false; 4],
        },
        opt_some: true,
        opt_payload: true,
        defers: vec![],
        exited: false,
        failed: false,
    };
    let mut x = Exec { findings: vec![] };
    let mut states = vec![init];
    x.ops(&p.ops, &mut states);
    for st in &states {
        for d in st.defers.iter().rev() {
            if *d == DeferKind::ElseReadS && !st.failed {
                continue;
            }
            x.run_defer(st, *d);
        }
    }
    x.findings
}

// ---------------- checking, in batches of whole files ----------------

fn accepted(d: &Doc, reader: &Arc<Reader>, progs: &[Prog]) -> (Vec<bool>, Vec<Option<String>>) {
    let mut text = PREAMBLE.to_string();
    let mut ranges = vec![];
    for (i, p) in progs.iter().enumerate() {
        let start = text.matches('\n').count() + 1;
        text.push_str(&render_fn(p, i));
        ranges.push((start, text.matches('\n').count()));
    }
    let files = vec![("uninitfuzz.gab".to_string(), text)];
    let mut s = sem::top::check(sem::source::sources(d, &files), reader);
    let mut bad = vec![false; progs.len()];
    let mut why: Vec<Option<String>> = vec![None; progs.len()];
    let mark = |line: usize, file: &str, name: &str, text: &str, bad: &mut Vec<bool>, why: &mut Vec<Option<String>>| {
        if file == "uninitfuzz.gab" {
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
    // what a callee's `ensures written(x) == n` promises is read through vc
    let vc_flags = crate::vc::Flags { files_only: true, threads: 1, ..crate::vc::Flags::default() };
    let vrep = crate::vc::run(&s, &vc_flags);
    for r in &vrep.refusals {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    let rep = rules::run(&mut s);
    for r in &rep.refusals {
        mark(r.line, r.file, r.name, &r.text, &mut bad, &mut why);
    }
    (bad.iter().map(|b| !b).collect(), why)
}

fn sub_variants(ops: &[Stmt]) -> Vec<Vec<Stmt>> {
    let mut out = vec![];
    for i in 0..ops.len() {
        out.push(ops.iter().enumerate().filter(|(j, _)| *j != i).map(|(_, s)| s.clone()).collect());
    }
    for (i, s) in ops.iter().enumerate() {
        if let Stmt::Branch { then, els } = s {
            for v in sub_variants(then) {
                let mut ops2 = ops.to_vec();
                ops2[i] = Stmt::Branch { then: v, els: els.clone() };
                out.push(ops2);
            }
            for v in sub_variants(els) {
                let mut ops2 = ops.to_vec();
                ops2[i] = Stmt::Branch { then: then.clone(), els: v };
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
            .map(|ops| Prog { ops, ..cur.clone() })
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

pub fn run(d: &Doc, reader: &Arc<Reader>, seed: u64, count: usize) -> bool {
    let progs: Vec<Prog> = (0..count)
        .map(|i| gen_program(seed.wrapping_add((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15))))
        .collect();
    if let Ok(i) = std::env::var("UNINIT_DUMP") {
        let i: usize = i.parse().unwrap_or(0);
        print!("{}", render_fn(&progs[i], i));
        println!("condemned: {:?}", replay(&progs[i]));
        return false;
    }
    let condemned: Vec<Vec<String>> = progs.iter().map(replay).collect();
    let chunk = std::env::var("UNINIT_CHUNK").ok().and_then(|v| v.parse().ok()).unwrap_or(400usize.max(1));
    let jobs: Vec<Vec<Prog>> = progs.chunks(chunk).map(|c| c.to_vec()).collect();
    let verdicts = work::each_of(8, jobs, |job| {
        let v = accepted(d, reader, &job);
        eprintln!("uninit-fuzz chunk of {} done: {} accepted (first seed index via order)", job.len(), v.0.iter().filter(|x| **x).count());
        v
    });
    let (ok, why): (Vec<bool>, Vec<Option<String>>) = (
        verdicts.iter().flat_map(|v| v.0.iter().copied()).collect(),
        verdicts.into_iter().flat_map(|v| v.1).collect(),
    );
    let accepted_n = ok.iter().filter(|x| **x).count();
    let findings: Vec<usize> = (0..count).filter(|i| ok[*i] && !condemned[*i].is_empty()).collect();
    println!(
        "uninit-fuzz SEED {seed} N {count}: {accepted_n} accepted ({:.1}%), {} findings",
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
        "uninit-fuzz: the interpreter condemns {condemned_n} programs, {} of them accepted; refused though no run condemns: {} ({})",
        findings.len(),
        strict_n,
        strict.join(", ")
    );
    if let Ok(n) = std::env::var("UNINIT_STRICT_SHOW") {
        let n: usize = n.parse().unwrap_or(0);
        let mut shown = 0usize;
        for i in 0..count {
            if shown < n && !ok[i] && condemned[i].is_empty() {
                shown += 1;
                println!("--- strict program {i}: {}", why[i].as_deref().unwrap_or("?"));
                print!("{}", render_fn(&progs[i], i));
            }
        }
    }
    if std::env::var("UNINITFUZZ_DEBUG").is_ok() {
        let mut hist: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for w in why.iter().flatten() {
            *hist.entry(w.split(':').next().unwrap_or(w).to_string()).or_default() += 1;
        }
        for (n, c) in &hist {
            println!("uninit-fuzz refused {n}: {c}");
        }
    }
    for &i in findings.iter().take(5) {
        let small = shrink(d, reader, &progs[i]);
        println!("--- finding in program {i}: {}", condemned[i][0]);
        print!("{}", render_fn(&small, i));
    }
    let fifth = accepted_n * 5 >= count;
    if !fifth {
        println!("uninit-fuzz: fewer than a fifth accepted, the test says little");
    }
    findings.is_empty() && fifth
}
