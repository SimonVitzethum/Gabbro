//! A checker over emitted PTX text, for the two faults that made group memory fail on a
//! card (CUDA error 700, "Graphics SM Warp Exception: Out Of Range Address"):
//!
//! 1. No `.shared` access whose address comes from the local depot (`__local_depotN`,
//!    llc's `%SP`/`%SPL` stack). Group memory must be a module-level `.shared` global;
//!    converting a depot address with `cvta.shared` is out of range at run time.
//! 2. Every `bar.sync` must stand where control flow is uniform: the block holding it
//!    post-dominates every branch on a lane number that can reach it. A barrier only
//!    lane zero reaches (the clearing branch of the old group memory) is never waited
//!    on by the others. The one allowed exception is the entry guard for lanes past
//!    the end of the grid: a branch on the lane index whose one arm goes straight to
//!    `ret` — those lanes have exited and take no part in anything behind the guard.
//!
//! The analysis is deliberately plain text: registers are tracked as tainted by the
//! depot or by lane specials (`%tid.*` and friends) through defining instructions,
//! blocks and successors are read off labels and branches, and post-dominance is
//! tested by asking whether the exit is still reachable without the barrier block.
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
struct Instr {
    text: String,
    opcode: String,
    pred: Option<String>,
    dest: Option<String>,
    regs: Vec<String>,
    addr_regs: Vec<String>,
    line: usize,
}

#[derive(Clone, Debug)]
struct Block {
    label: String,
    instrs: Vec<Instr>,
}

fn regs_of(text: &str) -> Vec<String> {
    let mut out = vec![];
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b'.') {
                j += 1;
            }
            if j > start {
                out.push(text[i..j].to_string());
            }
            i = j.max(i + 1);
        } else {
            i += 1;
        }
    }
    out
}

fn parse_instr(text: &str, line: usize) -> Instr {
    let t = text.trim();
    let (pred, rest) = if let Some(r) = t.strip_prefix('@') {
        let r = r.trim_start_matches('!');
        match r.find(|c: char| c.is_whitespace()) {
            Some(k) => (Some(format!("%{}", r[..k].trim_start_matches('%'))), t[k + 1..].trim_start().to_string()),
            None => (None, t.to_string()),
        }
    } else {
        (None, t.to_string())
    };
    let opcode = rest.split_whitespace().next().unwrap_or("").trim_end_matches(';').to_string();
    let after = rest[opcode.len()..].trim_start();
    // The destination is the first operand register, except for stores, branches and calls.
    let dest = if opcode.starts_with("st.") || opcode.starts_with("red.") || opcode == "bra" || opcode == "bra.uni" || opcode.starts_with("call") || opcode == "ret" || opcode == "exit" {
        None
    } else {
        let first = after.split(',').next().unwrap_or("").trim();
        let tok = first.split_whitespace().next().unwrap_or("");
        let tok = tok.trim_end_matches(';');
        if tok.starts_with('%') && !tok.starts_with("%tid") && !tok.starts_with("%ctaid") && !tok.starts_with("%ntid") && !tok.starts_with("%nctaid") {
            Some(tok.to_string())
        } else {
            None
        }
    };
    let mut addr_regs = vec![];
    if let Some(open) = text.find('[') {
        if let Some(close) = text[open..].find(']') {
            addr_regs = regs_of(&text[open..=open + close]);
        }
    }
    Instr { text: t.to_string(), opcode, pred, dest, regs: regs_of(t), addr_regs, line }
}

/// Split PTX text into functions of blocks of instructions (joined over line breaks).
fn functions(text: &str) -> Vec<(String, Vec<Block>)> {
    let mut out: Vec<(String, Vec<Block>)> = vec![];
    let mut cur: Option<(String, Vec<Block>)> = None;
    let mut buf = String::new();
    let mut buf_line = 0usize;
    let mut split_next = false;
    let mut anon = 0usize;
    for (ln, raw) in text.lines().enumerate() {
        let line = raw.split("//").next().unwrap_or("");
        let trimmed = line.trim();
        if cur.is_none() {
            if trimmed.starts_with(".visible .func")
                || trimmed.starts_with(".visible .entry")
                || trimmed.starts_with(".func")
                || trimmed.starts_with(".entry")
            {
                let name = trimmed
                    .split_whitespace()
                    .find(|w| !w.starts_with('.'))
                    .unwrap_or("?")
                    .trim_end_matches('(')
                    .to_string();
                let mut blocks = vec![Block { label: "$entry".to_string(), instrs: vec![] }];
                cur = Some((name, std::mem::take(&mut blocks)));
            }
            continue;
        }
        if trimmed == "}" {
            if !buf.is_empty() {
                let ins = parse_instr(&buf, buf_line);
                if let Some((_, blocks)) = cur.as_mut() {
                    blocks.last_mut().unwrap().instrs.push(ins);
                }
                buf.clear();
            }
            let (name, blocks) = cur.take().unwrap();
            out.push((name, blocks));
            continue;
        }
        if trimmed.ends_with(':') && !trimmed.contains(';') && !buf.is_empty() || (trimmed.ends_with(':') && !trimmed.contains(';') && trimmed.starts_with('$')) {
            if !buf.is_empty() {
                let ins = parse_instr(&buf, buf_line);
                if let Some((_, blocks)) = cur.as_mut() {
                    blocks.last_mut().unwrap().instrs.push(ins);
                }
                buf.clear();
            }
            let label = trimmed.trim_end_matches(':').to_string();
            split_next = false;
            if let Some((_, blocks)) = cur.as_mut() {
                blocks.push(Block { label, instrs: vec![] });
            }
            continue;
        }
        if trimmed.is_empty() {
            continue;
        }
        if split_next && buf.is_empty() {
            anon += 1;
            if let Some((_, blocks)) = cur.as_mut() {
                blocks.push(Block { label: format!("$fall{anon}"), instrs: vec![] });
            }
            split_next = false;
        }
        // Declarations inside a function header or body carry no registers of interest,
        // but instructions can span lines (calls), so join until the semicolon.
        if buf.is_empty() {
            buf_line = ln + 1;
        }
        if !buf.is_empty() {
            buf.push(' ');
        }
        buf.push_str(trimmed);
        if trimmed.ends_with(';') {
            let ins = parse_instr(&buf, buf_line);
            let interesting = !ins.opcode.starts_with('.') && !ins.opcode.is_empty();
            if interesting {
                let term = ins.opcode == "bra" || ins.opcode == "bra.uni" || ins.opcode == "ret" || ins.opcode == "exit";
                if let Some((_, blocks)) = cur.as_mut() {
                    blocks.last_mut().unwrap().instrs.push(ins);
                }
                if term {
                    split_next = true;
                }
            }
            buf.clear();
        }
    }
    out
}

fn branch_target(instr: &Instr) -> Option<String> {
    if instr.opcode == "bra" || instr.opcode == "bra.uni" {
        instr
            .text
            .split_whitespace()
            .last()
            .map(|s| s.trim_end_matches(';').to_string())
    } else {
        None
    }
}

fn is_lane_special(reg: &str) -> bool {
    reg.starts_with("%tid") || reg.starts_with("%ctaid") || reg.starts_with("%ntid") || reg.starts_with("%nctaid") || reg.starts_with("%laneid") || reg.starts_with("%warpid") || reg.starts_with("%size.")
}

fn check_function(name: &str, blocks: &[Block]) -> Vec<String> {
    let mut bad: Vec<String> = vec![];
    // Taint: depot-derived and lane-derived registers, propagated to a fixpoint.
    let mut depot: HashSet<String> = ["%SP".to_string(), "%SPL".to_string()].into_iter().collect();
    let mut lane: HashSet<String> = HashSet::new();
    let all: Vec<&Instr> = blocks.iter().flat_map(|b| b.instrs.iter()).collect();
    loop {
        let mut changed = false;
        for ins in &all {
            let Some(dest) = &ins.dest else { continue };
            let from_depot_symbol = ins.text.contains("__local_depot");
            let from_lane_special = ins.regs.iter().any(|r| is_lane_special(r));
            // A load's destination is the loaded value, not the address it came through:
            // indices held in locals must not taint a shared address they are added to.
            let from_depot = from_depot_symbol
                || (!ins.opcode.starts_with("ld.") && ins.regs.iter().any(|r| depot.contains(r)));
            let from_lane = from_lane_special || ins.regs.iter().any(|r| lane.contains(r));
            if from_depot && depot.insert(dest.clone()) {
                changed = true;
            }
            if from_lane && lane.insert(dest.clone()) {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // 1. Shared accesses through depot addresses, and cvta.shared of them.
    for ins in &all {
        if ins.opcode.contains(".shared") && ins.addr_regs.iter().any(|r| depot.contains(r)) {
            bad.push(format!("{name}:{}: shared access through a depot address: {}", ins.line, ins.text));
        }
        if ins.opcode.starts_with("cvta.shared") && ins.regs.iter().any(|r| depot.contains(r)) {
            bad.push(format!("{name}:{}: cvta.shared of a depot address: {}", ins.line, ins.text));
        }
        if ins.opcode.contains("bar.sync") {
            if let Some(p) = &ins.pred {
                if lane.contains(p) {
                    bad.push(format!("{name}:{}: bar.sync under a lane predicate: {}", ins.line, ins.text));
                }
            }
        }
    }
    // 2. Barrier uniformity over the block graph.
    let index: HashMap<String, usize> = blocks.iter().enumerate().map(|(i, b)| (b.label.clone(), i)).collect();
    let succs: Vec<Vec<usize>> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| {
            let mut out: Vec<usize> = vec![];
            let mut terminated = false;
            for ins in &b.instrs {
                if ins.opcode == "ret" || ins.opcode == "exit" {
                    terminated = true;
                    break;
                }
                if let Some(t) = branch_target(ins) {
                    if let Some(&j) = index.get(&t) {
                        out.push(j);
                    }
                    if ins.pred.is_none() {
                        terminated = true;
                        break;
                    }
                }
            }
            if !terminated && i + 1 < blocks.len() && !out.contains(&(i + 1)) {
                // A conditional branch falls through; a block without a terminator does too.
                let has_cond = b.instrs.iter().any(|x| branch_target(x).is_some() && x.pred.is_some());
                let has_uncond = b.instrs.iter().any(|x| branch_target(x).is_some() && x.pred.is_none());
                if has_cond && !has_uncond {
                    out.push(i + 1);
                } else if !has_cond && !has_uncond {
                    // No branch at all: fall through (unless the block already pointed on).
                    if out.is_empty() {
                        out.push(i + 1);
                    }
                }
            }
            out
        })
        .collect();
    // A named barrier with register operands (`bar.sync %r, %r`) synchronizes
    // one subgroup, whose arrival together the language checker already
    // decides (`together(.subgroup)`); the whole-CTA post-dominance rule
    // below is for the plain `bar.sync 0` form.
    let whole_bar = |x: &Instr| x.opcode.contains("bar.sync") && !x.text.contains('%');
    let has_bar: Vec<bool> = blocks.iter().map(|b| b.instrs.iter().any(|x| whole_bar(x))).collect();
    let has_ret: Vec<bool> = blocks.iter().map(|b| b.instrs.iter().any(|x| x.opcode == "ret" || x.opcode == "exit")).collect();
    // An exit arm is a block that does nothing but return (the grid-end guard).
    let is_exit_arm = |j: usize| blocks[j].instrs.len() == 1 && blocks[j].instrs[0].opcode == "ret";
    // Lane branches: conditional branches on a lane-tainted predicate.
    let mut lane_branches: Vec<usize> = vec![];
    for (i, b) in blocks.iter().enumerate() {
        for ins in &b.instrs {
            if branch_target(ins).is_some() {
                if let Some(p) = &ins.pred {
                    if lane.contains(p) {
                        lane_branches.push(i);
                        break;
                    }
                }
            }
        }
    }
    let reachable = |from: usize, avoid: Option<usize>| -> HashSet<usize> {
        let mut seen: HashSet<usize> = HashSet::new();
        let mut stack = vec![from];
        while let Some(x) = stack.pop() {
            if Some(x) == avoid || !seen.insert(x) {
                continue;
            }
            for &s in &succs[x] {
                stack.push(s);
            }
        }
        seen
    };
    for (bi, b) in blocks.iter().enumerate() {
        if !has_bar[bi] {
            continue;
        }
        for &li in &lane_branches {
            if li == bi {
                continue;
            }
            // Guard exception: one arm exits at once, the other continues.
            let arms: Vec<usize> = succs[li].clone();
            if arms.len() >= 2 && arms[..2].iter().any(|&j| is_exit_arm(j)) {
                continue;
            }
            if !reachable(li, None).contains(&bi) {
                continue;
            }
            // Post-dominance: is the exit reachable from the branch without the barrier block?
            let without = reachable(li, Some(bi));
            if without.iter().any(|&j| has_ret[j]) {
                bad.push(format!(
                    "{name}: bar.sync in {} does not post-dominate the lane branch in {}",
                    b.label, blocks[li].label
                ));
            }
        }
    }
    bad
}

/// Every violation of the two rules in `text`, one string each; empty means the PTX is clean.
pub fn check_ptx(text: &str) -> Vec<String> {
    let mut bad = vec![];
    for (name, blocks) in functions(text) {
        bad.extend(check_function(&name, &blocks));
    }
    bad
}

#[cfg(test)]
mod tests {
    use super::check_ptx;

    const OLD: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.local .align 8 .b8 __local_depot7[296];
.reg .b64 %SP;
.reg .b64 %SPL;
.reg .pred %p<5>;
.reg .b64 %rd<42>;
mov.u64 %SPL, __local_depot7;
cvta.local.u64 %SP, %SPL;
mov.u32 %r1, %tid.x;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra $L__BB7_4;
$L__BB7_2:
add.u64 %rd15, %SP, 0;
st.shared.u8 [%rd15], %r1;
bar.sync 0;
bra.uni $L__BB7_4;
$L__BB7_4:
cvta.shared.u64 %rd6, %rd15;
ld.shared.f32 %f1, [%rd6];
ret;
}
"#;

    const NEW: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.shared .align 4 .b8 gab_shared_x[264];
.reg .b64 %rd<9>;
.reg .pred %p<3>;
mov.u32 %r1, %tid.x;
setp.ne.s32 %p1, %r1, 0;
mov.u64 %rd1, gab_shared_x;
@%p1 bra $L__BB1_2;
$L__BB1_1:
st.shared.u8 [%rd1], %r1;
bra.uni $L__BB1_2;
$L__BB1_2:
bar.sync 0;
ld.shared.f32 %f1, [%rd1];
ret;
}
"#;

    const GUARD: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.reg .b64 %rd<9>;
.reg .pred %p<3>;
mov.u32 %r1, %tid.x;
setp.ge.s32 %p1, %r1, 65;
@%p1 bra $L__OUT;
bar.sync 0;
ret;
$L__OUT:
ret;
}
"#;

    const NAMED: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.reg .b64 %rd<9>;
.reg .pred %p<3>;
.reg .u32 %r<9>;
mov.u32 %r1, %tid.x;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra $L__BB1_2;
$L__BB1_1:
bar.sync %r1, %r2;
bra $L__BB1_3;
$L__BB1_2:
bra $L__BB1_3;
$L__BB1_3:
ret;
}
"#;

    #[test]
    fn named_subgroup_barrier_passes() {
        let bad = check_ptx(NAMED);
        assert!(bad.is_empty(), "{bad:?}");
    }

    #[test]
    fn depot_and_divergent_barrier_are_caught() {
        let bad = check_ptx(OLD);
        assert!(bad.iter().any(|b| b.contains("depot")), "{bad:?}");
        assert!(bad.iter().any(|b| b.contains("post-dominate")), "{bad:?}");
    }

    #[test]
    fn shared_global_with_join_barrier_passes() {
        let bad = check_ptx(NEW);
        assert!(bad.is_empty(), "{bad:?}");
    }

    #[test]
    fn entry_guard_passes() {
        let bad = check_ptx(GUARD);
        assert!(bad.is_empty(), "{bad:?}");
    }
}
