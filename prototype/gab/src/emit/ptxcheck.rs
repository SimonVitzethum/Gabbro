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
//! 3. Every register named must be declared (`.reg`) in its function or be a known
//!    PTX special register (`%tid.x`, `%laneid`, ...). An invented name such as
//!    `%activemask` is refused: the card's PTX assembler knows no such register.
//! 4. Every opcode must be a known PTX opcode with its operand count in range
//!    (the `match.sync.aligned` that no card accepts is refused here, before any
//!    card is involved; `match.any.sync` with three operands is the known form).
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
            Some(k) => (Some(format!("%{}", r[..k].trim_start_matches('%'))), r[k..].trim_start().to_string()),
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

/// Split PTX text into functions of blocks of instructions (joined over line breaks),
/// each with the `.reg` declaration lines that stand in it.
fn functions(text: &str) -> Vec<(String, Vec<Block>, Vec<String>)> {
    let mut out: Vec<(String, Vec<Block>, Vec<String>)> = vec![];
    let mut cur: Option<(String, Vec<Block>, Vec<String>)> = None;
    let mut buf = String::new();
    let mut buf_line = 0usize;
    let mut split_next = false;
    let mut anon = 0usize;
    // Inside a function header (the `.param` lines up to the opening brace):
    // those lines are declarations, not instructions, and must not merge
    // into the first instruction block.
    let mut in_header = false;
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
                cur = Some((name, std::mem::take(&mut blocks), vec![]));
                in_header = !trimmed.contains('{');
            }
            continue;
        }
        if in_header {
            if trimmed == "{" {
                in_header = false;
                buf.clear();
            }
            continue;
        }
        if trimmed == "}" {
            if !buf.is_empty() {
                let ins = parse_instr(&buf, buf_line);
                if let Some((_, blocks, _)) = cur.as_mut() {
                    blocks.last_mut().unwrap().instrs.push(ins);
                }
                buf.clear();
            }
            let (name, blocks, decls) = cur.take().unwrap();
            out.push((name, blocks, decls));
            continue;
        }
        if trimmed.ends_with(':') && !trimmed.contains(';') && !buf.is_empty() || (trimmed.ends_with(':') && !trimmed.contains(';') && trimmed.starts_with('$')) {
            if !buf.is_empty() {
                let ins = parse_instr(&buf, buf_line);
                if let Some((_, blocks, _)) = cur.as_mut() {
                    blocks.last_mut().unwrap().instrs.push(ins);
                }
                buf.clear();
            }
            let label = trimmed.trim_end_matches(':').to_string();
            split_next = false;
            if let Some((_, blocks, _)) = cur.as_mut() {
                blocks.push(Block { label, instrs: vec![] });
            }
            continue;
        }
        if trimmed.starts_with(".reg") && trimmed.ends_with(';') {
            if let Some((_, _, decls)) = cur.as_mut() {
                decls.push(trimmed.to_string());
            }
            // A declaration line also ends any accumulated function header.
            buf.clear();
            continue;
        }
        if trimmed.is_empty() {
            continue;
        }
        if split_next && buf.is_empty() {
            anon += 1;
            if let Some((_, blocks, _)) = cur.as_mut() {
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
                if let Some((_, blocks, _)) = cur.as_mut() {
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

/// The special registers the PTX ISA defines (read-only; `%tid.x` and friends,
/// `%laneid`, the clock and cluster counters). Anything else shaped like a
/// special register but absent here -- `%activemask` was the one -- is refused.
const SPECIAL_REGS: &[&str] = &[
    "%tid.x", "%tid.y", "%tid.z", "%ntid.x", "%ntid.y", "%ntid.z", "%ctaid.x", "%ctaid.y", "%ctaid.z",
    "%nctaid.x", "%nctaid.y", "%nctaid.z", "%laneid", "%warpid", "%smid", "%nsmid", "%clock", "%clock64",
    "%globaltimer", "%clusterid.x", "%clusterid.y", "%clusterid.z", "%cluster_ctaid.x", "%cluster_ctaid.y",
    "%cluster_ctaid.z", "%cluster_nctaid.x", "%cluster_nctaid.y", "%cluster_nctaid.z", "%is_explicit_cluster",
    "%target",
];

/// Declared registers of one function: exact names (`%SP`) and ranged bases
/// (`%rd<94>` declares `%rd94` and below; numbering base does not matter here).
fn declared_regs(decls: &[String]) -> (HashSet<String>, HashMap<String, u64>) {
    let mut exact: HashSet<String> = HashSet::new();
    let mut ranged: HashMap<String, u64> = HashMap::new();
    for d in decls {
        for tok in d.split(|c: char| c.is_whitespace() || c == ';') {
            let Some(rest) = tok.strip_prefix('%') else { continue };
            if let Some(lt) = rest.find('<') {
                let n: u64 = rest[lt + 1..].trim_end_matches('>').parse().unwrap_or(0);
                ranged.insert(rest[..lt].to_string(), n);
            } else if !rest.is_empty() {
                exact.insert(format!("%{rest}"));
            }
        }
    }
    (exact, ranged)
}

fn reg_known(reg: &str, exact: &HashSet<String>, ranged: &HashMap<String, u64>) -> bool {
    if SPECIAL_REGS.contains(&reg) || reg.starts_with("%size.") || exact.contains(reg) {
        return true;
    }
    let body = reg.trim_start_matches('%');
    let digits = body.trim_end_matches(|c: char| c.is_ascii_digit());
    if digits.len() < body.len() {
        if let Ok(n) = body[digits.len()..].parse::<u64>() {
            if let Some(&max) = ranged.get(digits) {
                return n <= max;
            }
        }
    }
    false
}

/// Top-level operand count of an instruction: commas outside `[]`/`()` and
/// strings, after the opcode. `call` is exempt (its operand list is a
/// signature, not a count).
fn operand_count(ins: &Instr) -> usize {
    let t = ins.text.trim_end_matches(';').trim_end();
    let after = match t.find(&ins.opcode) {
        Some(k) => t[k + ins.opcode.len()..].trim(),
        None => "",
    };
    // Two short instructions can share a line (`trap; exit;`); the count
    // ends at the first semicolon.
    let after = after.split(';').next().unwrap_or("").trim();
    if after.is_empty() {
        return 0;
    }
    let (mut depth_b, mut depth_p, mut depth_c, mut in_str, mut count) = (0i32, 0i32, 0i32, false, 1usize);
    let mut prev = '\0';
    for c in after.chars() {
        if in_str {
            if c == '"' && prev != '\\' {
                in_str = false;
            }
        } else {
            match c {
                '"' => in_str = true,
                '[' => depth_b += 1,
                ']' => depth_b -= 1,
                '(' => depth_p += 1,
                ')' => depth_p -= 1,
                '{' => depth_c += 1,
                '}' => depth_c -= 1,
                ',' if depth_b == 0 && depth_p == 0 && depth_c == 0 => count += 1,
                _ => {}
            }
        }
        prev = c;
    }
    count
}

/// Allowed operand counts per opcode base. An opcode absent here (or a family
/// variant absent from the family check) is refused: llc's output is the
/// corpus this table is measured against.
fn opcode_operands(opcode: &str) -> Option<(usize, usize)> {
    let base = opcode.split('.').next().unwrap_or(opcode);
    let r = match base {
        "mov" | "cvt" | "cvta" | "neg" | "abs" | "sqrt" | "rcp" | "rsq" | "lg2" | "ex2" | "sin" | "cos" | "tanh"
        | "frnd" | "popc" | "clz" | "brev" | "nanosleep" | "isspacep" | "elect" | "not" => (2, 2),
        "add" | "sub" | "addc" | "subc" | "mul" | "div" | "rem" | "and" | "or" | "xor" | "shl" | "shr" | "min"
        | "max" | "setp" | "copysign" => (3, 3),
        "fma" | "selp" | "mad" | "bfe" | "shf" => (4, 4),
        "ld" | "st" => (2, 3),
        "atom" => (2, 3),
        "red" => (2, 2),
        "bra" => (1, 1),
        "ret" | "exit" | "trap" | "brkpt" | "membar" | "fence" => (0, 0),
        "bar" => {
            if opcode.starts_with("bar.warp") {
                (1, 1)
            } else if opcode.starts_with("bar.arrive") {
                (1, 2)
            } else {
                (0, 2)
            }
        }
        "shfl" => (4, 4),
        "vote" => (3, 3),
        "match" => (3, 3),
        "redux" => (3, 3),
        "prefetch" | "discard" => (1, 2),
        // Variable-shape families (tensor/matrix shapes, call signatures):
        // the opcode must still be a known one, the count is not checked.
        "call" | "ldmatrix" | "stmatrix" | "mma" | "wmma" | "movmatrix" | "createpolicy" | "mapa" => {
            return Some((0, usize::MAX))
        }
        _ => return None,
    };
    Some(r)
}

fn check_registers_and_opcodes(name: &str, blocks: &[Block], decls: &[String]) -> Vec<String> {
    let mut bad = vec![];
    let (exact, ranged) = declared_regs(decls);
    for ins in blocks.iter().flat_map(|b| b.instrs.iter()) {
        // Register names, outside string literals.
        let mut clean = String::with_capacity(ins.text.len());
        let mut in_str = false;
        for c in ins.text.chars() {
            if c == '"' {
                in_str = !in_str;
            }
            if !in_str {
                clean.push(c);
            }
        }
        for reg in regs_of(&clean) {
            if !reg_known(&reg, &exact, &ranged) {
                bad.push(format!("{name}:{}: unknown register {reg}: {}", ins.line, ins.text));
            }
        }
        // Opcodes and their operand counts. The call-sequence braces llc
        // puts around outgoing `.param` stores are not instructions.
        if ins.opcode.is_empty() || ins.opcode.starts_with('.') || ins.opcode == "{" || ins.opcode == "}" {
            continue;
        }
        let mut segs = ins.opcode.split('.');
        let base = segs.next().unwrap_or("");
        let second = segs.next().unwrap_or("");
        let family_ok = match base {
            "bar" => matches!(second, "sync" | "arrive" | "warp" | "red" | "cluster"),
            "match" => matches!(second, "any" | "all"),
            "shfl" => second == "sync",
            "vote" => second == "sync",
            _ => true,
        };
        match opcode_operands(&ins.opcode) {
            None => bad.push(format!("{name}:{}: unknown opcode {}: {}", ins.line, ins.opcode, ins.text)),
            Some((lo, hi)) => {
                if !family_ok {
                    bad.push(format!("{name}:{}: unknown opcode {}: {}", ins.line, ins.opcode, ins.text));
                } else {
                    let n = operand_count(ins);
                    if n < lo || n > hi {
                        bad.push(format!(
                            "{name}:{}: opcode {} takes {}..={} operands, has {n}: {}",
                            ins.line, ins.opcode, lo, hi, ins.text
                        ));
                    }
                }
            }
        }
    }
    bad
}

fn check_function(name: &str, blocks: &[Block], decls: &[String]) -> Vec<String> {
    let mut bad: Vec<String> = vec![];
    bad.extend(check_registers_and_opcodes(name, blocks, decls));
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
    for (name, blocks, decls) in functions(text) {
        bad.extend(check_function(&name, &blocks, &decls));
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
.reg .u32 %r<9>;
.reg .f32 %f<9>;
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
.reg .u32 %r<9>;
.reg .f32 %f<9>;
mov.u32 %r1, %tid.x;
setp.ne.s32 %p1, %r1, 0;
mov.u64 %rd1, gab_shared_x;
bfe.u64 %rd2, %rd1, 1, 2;
@%p1 bra $L__BB1_2;
@!%p2 bra $L__BB1_2;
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
.reg .u32 %r<9>;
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

    const INVENTED: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.reg .b64 %rd<9>;
.reg .u32 %r<9>;
mov.u32 %r1, %activemask;
mov.u32 %r2, %r1, %r1;
match.sync.aligned.b32 %r2, %r1, %r1;
ret;
}
"#;

    const MATCH_ANY: &str = r#"
.visible .entry kern(
.param .u64 p0
)
{
.reg .u32 %r<9>;
match.any.sync.b32 %r2, %r1, %r1;
ret;
}
"#;

    #[test]
    fn invented_register_opcode_and_operand_count_are_caught() {
        let bad = check_ptx(INVENTED);
        assert!(bad.iter().any(|b| b.contains("%activemask")), "{bad:?}");
        assert!(bad.iter().any(|b| b.contains("match.sync.aligned")), "{bad:?}");
        assert!(bad.iter().any(|b| b.contains("operands")), "{bad:?}");
    }

    #[test]
    fn match_any_sync_passes() {
        let bad = check_ptx(MATCH_ANY);
        assert!(bad.is_empty(), "{bad:?}");
    }
}
