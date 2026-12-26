//! A deterministic generator of large layered programs for measuring how the checker scales.
//! `gab big-gen SEED LINES DIR [--faults N]` writes `DIR/bg<layer>x<index>.gab` files whose total is LINES lines:
//! modules of about 300 to 800 lines in 8 to 12 layers, each module using 2 to 6 modules of lower layers.
//! Every generated program is accepted by every pass, except for the planted faults when `--faults N` is given:
//! N further functions, each with exactly one refusal, annotated with its name at the end of its line so the
//! checker itself counts them as announced. The summary printed at the end lists each fault as `file:line name`.
use crate::base::rng::Rng;
use std::collections::BTreeSet;

const VERBS: [&str; 20] = [
    "mix", "blend", "combine", "fold", "gather", "score", "count", "clamp", "scale", "scan", "tally", "weigh", "lift",
    "split", "join", "trim", "pack", "turn", "raise", "lower",
];
const NOUNS: [&str; 20] = [
    "value", "total", "count", "score", "weight", "index", "part", "block", "group", "point", "pair", "slice", "total2",
    "level", "span", "row", "field", "word", "digit", "band",
];
const NOTES: [&str; 8] = [
    "Combines the parts in order and keeps the running value inside its kind.",
    "Reads the fields it is given and gives one value back.",
    "Walks the input once and folds what it finds.",
    "A small helper used by the callers in this module.",
    "The wrapping steps keep every intermediate in its type.",
    "Counts or adds whatever the caller passes in.",
    "Shapes the result from the arguments alone.",
    "Used by the higher layers through the public name.",
];

#[derive(Clone)]
struct Ctx {
    deps: Vec<String>,
    used: BTreeSet<String>,
    counter: usize,
    clause_fns: usize,
    all_fns: usize,
    k1: u32,
    k2: u32,
}

struct Made {
    text: String,
    clause: bool,
}

fn pick<'a>(r: &mut Rng, v: &[&'a str]) -> &'a str {
    v[r.to(v.len())]
}

fn num(r: &mut Rng, lo: u32, hi: u32) -> u32 {
    lo + (r.next() % (hi - lo + 1) as u64) as u32
}

impl Ctx {
    fn fresh(&mut self, r: &mut Rng) -> String {
        for _ in 0..64 {
            let n = format!("{}_{}", pick(r, &VERBS), pick(r, &NOUNS));
            if self.used.insert(n.clone()) {
                return n;
            }
        }
        self.counter += 1;
        let n = format!("{}_{}{}", pick(r, &VERBS), pick(r, &NOUNS), self.counter);
        self.used.insert(n.clone());
        n
    }
    fn fresh_method(&mut self, r: &mut Rng, owner: &str) -> String {
        for _ in 0..64 {
            let n = format!("{}_{}", pick(r, &VERBS), pick(r, &NOUNS));
            let key = format!("{owner}.{n}");
            if self.used.insert(key) {
                return n;
            }
        }
        self.counter += 1;
        let n = format!("{}_{}{}", pick(r, &VERBS), pick(r, &NOUNS), self.counter);
        self.used.insert(format!("{owner}.{n}"));
        n
    }
    fn dep(&self, r: &mut Rng) -> Option<String> {
        if self.deps.is_empty() {
            None
        } else {
            Some(self.deps[r.to(self.deps.len())].clone())
        }
    }
}

fn lines_of(s: &str) -> usize {
    s.lines().count()
}

fn join(v: &[String]) -> String {
    v.join("\n")
}

fn doc(r: &mut Rng, c: &Ctx) -> Vec<String> {
    if r.x(0.65) {
        let _ = c;
        vec![format!("/// {}", pick(r, &NOTES))]
    } else {
        vec![]
    }
}

fn with_doc(r: &mut Rng, c: &Ctx, body: Vec<String>, clause: bool) -> Made {
    let mut v = doc(r, c);
    v.extend(body);
    Made { text: join(&v), clause }
}

// ---- templates ----

fn t_wrap_mix(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let (k1, sh) = (num(r, 3, 97), 1 + r.to(9));
    let reps = 5 + r.to(6);
    let mut b = vec![
        format!("pub fn {name}(a: u32, b: u32, c: u32) -> u32 {{"),
        format!("    let mut acc: u32 = a *% {k1} +% b;"),
    ];
    for _ in 0..reps {
        let k = num(r, 3, 251);
        b.push(format!("    acc ^= acc >> {};", 1 + r.to(sh)));
        b.push(format!("    acc = acc *% {k} +% c *% {};", num(r, 2, 41)));
        if r.x(0.45) {
            b.push(format!("    if acc > {} {{ acc +%= {}; }}", num(r, 1000, 99999), num(r, 1, 97)));
        }
    }
    b.push("    return acc;".into());
    b.push("}".into());
    with_doc(r, c, b, false)
}

fn t_bounded_add(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let bound = num(r, 100, 9000);
    let b = vec![
        format!("pub fn {name}(a: u32, b: u32) -> u32 requires a <= {bound} && b <= {bound} {{"),
        "    let mut s: u32 = a;".into(),
        "    let part = b;".into(),
        "    s += part;".into(),
        "    let combined = s;".into(),
        "    let probe = combined +% 0;".into(),
        "    if probe != combined { return a; }".into(),
        "    if combined < a { return a; }".into(),
        "    return combined;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, true)
}

fn t_bounded_mul(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let (ba, bb) = (num(r, 10, 900), num(r, 10, 9000));
    let b = vec![
        format!("pub fn {name}(a: u32, b: u32) -> u32 requires a <= {ba} && b <= {bb} {{"),
        "    let p = a * b;".into(),
        "    let q = p;".into(),
        "    let probe = q +% 0;".into(),
        "    if a > 0 && q / a != b { return 0; }".into(),
        "    if probe != q { return 0; }".into(),
        "    return q;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, true)
}

fn t_slice_checked(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let cap = num(r, 100, 10000);
    let b = vec![
        format!("pub fn {name}(xs: &[]u32) -> u64 requires xs.len <= {cap} {{"),
        "    if xs.len == 0 { return 0; }".into(),
        "    let mut s: u64 = 0;".into(),
        "    for i in 0 ..< xs.len invariant s <= 4294967295 * i as u64 {".into(),
        "        s += xs[i] as u64;".into(),
        "    }".into(),
        "    return s;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, true)
}

fn t_slice_wrap(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 3, 251);
    let modn = num(r, 61, 997);
    let mut b = vec![
        format!("pub fn {name}(xs: &[]u32) -> u64 {{"),
        "    let mut s: u64 = 0;".into(),
        "    let mut n: u64 = 0;".into(),
        "    let mut w: u64 = 0;".into(),
        "    for i in 0 ..< xs.len {".into(),
        format!("        s +%= xs[i] as u64 *% {k} +% (i % {modn}) as u64;"),
        "        w +%= xs[i] as u64;".into(),
        "        if xs[i] > 100 {".into(),
        "            n +%= 1;".into(),
        "            s ^= w >> 3;".into(),
        "        }".into(),
        "    }".into(),
    ];
    b.push("    for i in 0 ..< xs.len {".into());
    b.push("        w +%= xs[i] as u64;".into());
    b.push("    }".into());
    if r.x(0.5) {
        b.push(format!("    return s +% n *% {} +% w;", num(r, 2, 31)));
    } else {
        b.push("    return s +% w;".into());
    }
    b.push("}".into());
    with_doc(r, c, b, false)
}

fn t_slice_transform(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let clause = r.x(0.35);
    let k = num(r, 2, 61);
    let modn = num(r, 61, 991);
    let mut b = vec![];
    if clause {
        b.push(format!("pub fn {name}(xs: &[]u32, dest: &mut []u32, f: u32) requires xs.len == dest.len {{"));
    } else {
        b.push(format!("pub fn {name}(xs: &[]u32, dest: &mut []u32, f: u32) {{"));
    }
    b.push("    let mut limit = xs.len;".into());
    b.push("    if dest.len < limit { limit = dest.len; }".into());
    b.push("    for i in 0 ..< limit {".into());
    b.push(format!("        dest[i] = xs[i] *% f +% ((i % {modn}) as u32) *% {k};"));
    b.push("        if dest[i] > 100000 {".into());
    b.push("            dest[i] +%= 1;".into());
    b.push("        }".into());
    b.push("    }".into());
    b.push("}".into());
    with_doc(r, c, b, clause)
}

fn t_while_sum(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 3, 97);
    let b = vec![
        format!("pub fn {name}(xs: &[]u32) -> u64 {{"),
        "    let mut i: usize = 0;".into(),
        "    let mut s: u64 = 0;".into(),
        "    while i < xs.len decreases xs.len - i {".into(),
        format!("        let here = xs[i] as u64 *% {k};"),
        "        s +%= here;".into(),
        "        i += 1;".into(),
        "    }".into(),
        "    return s;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_record_make(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 2, 31);
    let b = vec![
        format!("pub fn {name}(x: u32, y: u32, tag: u8) -> Point"),
        "    ensures result.tag == tag".into(),
        "{".into(),
        format!("    let score = x *% {k} +% y;"),
        "    let wide = score +% x;".into(),
        "    let kept = wide.min(1000000);".into(),
        "    return Point(x, y, score: kept, tag);".into(),
        "}".into(),
    ];
    with_doc(r, c, b, true)
}

fn t_point_method(r: &mut Rng, c: &mut Ctx) -> Made {
    let m = c.fresh_method(r, "Point");
    let k = num(r, 3, 61);
    let b = vec![
        format!("pub fn Point.{m}(self: &Self, other: &Point) -> u32 {{"),
        format!("    let base = self.x *% {k} +% other.y;"),
        "    let extra = self.score +% other.score;".into(),
        "    let both = base +% extra;".into(),
        "    if self.tag == other.tag {".into(),
        "        return both +% self.tag as u32;".into(),
        "    }".into(),
        "    return both;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_outcome_make(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let b = vec![
        format!("pub fn {name}(p: Point) -> Outcome {{"),
        "    let scored = p.score +% p.x;".into(),
        "    if p.tag == 0 { return .empty; }".into(),
        "    if p.tag == 1 { return .single(p.x); }".into(),
        "    if scored > 1000 { return .bad; }".into(),
        "    return .both(first: p.x as u64, second: p.y as u64);".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_outcome_value(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let b = vec![
        format!("pub fn {name}(o: &Outcome) -> u64 {{"),
        "    let base: u64 = 3;".into(),
        "    return match o {".into(),
        "        .empty => base;".into(),
        "        .single(v) => *v as u64 +% base;".into(),
        "        .both(first: a, second: b) => *a +% *b +% base;".into(),
        "        .bad => 9;".into(),
        "    }".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_failing_div(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 3, 41);
    let b = vec![
        format!("pub fn {name}(a: u32, b: u32) -> u32 else SmallError {{"),
        "    if b == 0 { fail .zero; }".into(),
        "    let q = a / b;".into(),
        "    let rest = a % b;".into(),
        format!("    let mixed = q *% {k} +% rest;"),
        "    if rest > q { return mixed +% 1; }".into(),
        "    return mixed;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_failing_lookup(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 2, 17);
    let b = vec![
        format!("pub fn {name}(xs: &[]u32, index: usize) -> u32 else SmallError {{"),
        "    if index >= xs.len { fail .bad; }".into(),
        "    let here = xs[index];".into(),
        "    let mut combined: u32 = here;".into(),
        "    if index + 1 < xs.len { combined +%= xs[index + 1]; } else { combined +%= 7; }".into(),
        format!("    return combined *% {k} +% ((index % 251) as u32);"),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_own_alloc(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let km = num(r, 61, 997);
    let cap = num(r, 64, 4096);
    let b = vec![
        format!("pub fn {name}(n: usize) -> u64 uses allocate {{"),
        format!("    let room = n.min({cap});"),
        "    let mut xs = pages.allocate_slice::[u32](room) else return 0;".into(),
        "    defer xs.free();".into(),
        "    for i in 0 ..< xs.len {".into(),
        format!("        xs[i] = ((i % {km}) as u32) *% 3 +% 1;"),
        "    }".into(),
        "    let first = sum_values(&xs);".into(),
        "    for i in 0 ..< xs.len { xs[i] +%= 1; }".into(),
        "    return first +% sum_values(&xs);".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_own_list(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let (a, bb, d) = (num(r, 1, 400), num(r, 1, 400), num(r, 1, 400));
    let b = vec![
        format!("pub fn {name}(room: usize) -> u64 else OutOfMemory uses allocate {{"),
        format!("    let mut seed: [3]u32 = [{a}, {bb}, {d}];"),
        "    let mut all: List[u32] = List.create(room)?;".into(),
        "    defer else all.free();".into(),
        "    all.append(&seed)?;".into(),
        "    let mut s: u64 = 0;".into(),
        "    for i in 0 ..< all.len { s +%= all.items()[i] as u64; }".into(),
        "    let count = all.len;".into(),
        "    all.free();".into(),
        "    return s +% count as u64;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_own_div(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let km = num(r, 61, 991);
    let b = vec![
        format!("pub fn {name}(n: usize, d: u32) -> u64 uses allocate {{"),
        "    let room = n.min(512);".into(),
        "    let mut xs = pages.allocate_slice::[u32](room) else return 0;".into(),
        "    defer xs.free();".into(),
        "    for i in 0 ..< xs.len {".into(),
        format!("        xs[i] = ((i % {km}) as u32) +% d;"),
        "    }".into(),
        "    let mut s: u64 = 0;".into(),
        "    for i in 0 ..< xs.len {".into(),
        "        let q = halve_or_fail(xs[i]) else return s;".into(),
        "        s +%= q as u64;".into(),
        "    }".into(),
        "    return s;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_lock(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 2, 19);
    if r.x(0.5) {
        let b = vec![
            format!("pub fn {name}(n: u32) uses lock total, wait, read seen {{"),
            format!("    let scaled = n *% {k};"),
            "    with t = total.lock() {".into(),
            "        *t +%= scaled as u64;".into(),
            "    }".into(),
            "    let now = seen.load(.relaxed);".into(),
            "    if now > 1000000 { return; }".into(),
            "}".into(),
        ];
        with_doc(r, c, b, false)
    } else {
        let b = vec![
            format!("pub fn {name}() -> u64 uses lock total, wait {{"),
            "    let extra: u64 = 0;".into(),
            "    with t = total.lock() {".into(),
            format!("        return *t +% {} +% extra;", num(r, 0, 97)),
            "    }".into(),
            "}".into(),
        ];
        with_doc(r, c, b, false)
    }
}

fn t_atomic(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    if r.x(0.5) {
        let b = vec![
            format!("pub fn {name}() -> u32 uses write seen, read seen {{"),
            "    let before = seen.fetch_add(1, .relaxed);".into(),
            "    let now = seen.load(.relaxed);".into(),
            "    return before +% now;".into(),
            "}".into(),
        ];
        with_doc(r, c, b, false)
    } else {
        let b = vec![
            format!("pub fn {name}() -> u32 uses read seen {{"),
            "    let now = seen.load(.relaxed);".into(),
            "    let again = seen.load(.acquire);".into(),
            "    return now +% again;".into(),
            "}".into(),
        ];
        with_doc(r, c, b, false)
    }
}

fn t_generic_scaled(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let (k1, k2, k3) = (num(r, 1, 9), num(r, 1, 9), num(r, 1, 9));
    let b = vec![
        format!("pub fn {name}[T: Scaled](a: &T, b: &T) -> u32 {{"),
        format!("    let left = a.scaled({k1});"),
        format!("    let right = b.scaled({k2});"),
        format!("    let again = a.scaled({k3});"),
        "    return left +% right +% again;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_bag_ops(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let b = vec![
        format!("pub fn {name}[T: type](bag: &mut Bag[T], place: usize in 0 ..< 4, item: T) -> optional[T] {{"),
        "    let old = bag.put(place, item);".into(),
        "    let mut present: usize = 0;".into(),
        "    for i in 0 ..< 4 {".into(),
        "        if bag.items[i].is_some() { present += 1; }".into(),
        "    }".into(),
        "    if present > bag.len() { return old; }".into(),
        "    return old;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_cross(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let Some(dep) = c.dep(r) else {
        return t_wrap_mix(r, c);
    };
    let clause = r.x(0.4);
    let k = num(r, 3, 97);
    let mut b = vec![];
    if clause {
        b.push(format!("pub fn {name}(a: u32, b: u32, xs: &[]u32) -> u64 requires xs.len <= 10000 {{"));
    } else {
        b.push(format!("pub fn {name}(a: u32, b: u32, xs: &[]u32) -> u64 {{"));
    }
    b.push(format!("    let p = {dep}.make_point(a, b, 1);"));
    b.push(format!("    let v = {dep}.point_value(&p);"));
    b.push(format!("    let m = {dep}.mix_value(a, b);"));
    b.push(format!("    let s = {dep}.sum_values(xs);"));
    b.push(format!("    let joined = v +% m as u64 *% {k} +% s;"));
    b.push("    return joined;".into());
    b.push("}".into());
    with_doc(r, c, b, clause)
}

fn t_float(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let t = (num(r, 5, 45) as f32) / 100.0;
    let b = vec![
        format!("pub fn {name}(a: f32, b: f32, w: f32) -> f32 {{"),
        format!("    let first = a + (b - a) * w * {t};"),
        "    let second = select(w > 0.5, first, a);".into(),
        "    let third = second * 0.5 + b * 0.25;".into(),
        "    return third - a * 0.125;".into(),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_recursive(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let bound = num(r, 100, 5000);
    let step = num(r, 1, 19);
    let b = vec![
        format!("pub fn {name}(n: u32 in 0 ..= {bound}) -> u64 requires n <= {bound} decreases n {{"),
        "    let base: u64 = 0;".into(),
        "    if n == 0 { return base; }".into(),
        format!("    return {step} +% base +% {name}(n - 1);"),
        "}".into(),
    ];
    with_doc(r, c, b, true)
}

fn t_table(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let k = num(r, 2, 31);
    let b = vec![
        format!("pub fn {name}(i: usize in 0 ..< 8) -> u32 {{"),
        "    let here = TABLE[i];".into(),
        "    let next_index = (i + 1) % 8;".into(),
        "    let next = TABLE[next_index];".into(),
        "    let last_index = (i + 7) % 8;".into(),
        "    let last = TABLE[last_index];".into(),
        format!("    return here *% {k} +% next +% last;"),
        "}".into(),
    ];
    with_doc(r, c, b, false)
}

fn t_counter(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = c.fresh(r);
    let clause = r.x(0.5);
    let mut b = vec![];
    if clause {
        b.push(format!("pub fn {name}(value: u64, limit: u64) -> Counter"));
        b.push("    ensures result.value <= result.limit".into());
        b.push("{".into());
    } else {
        b.push(format!("pub fn {name}(value: u64, limit: u64) -> Counter {{"));
    }
    b.push("    let held = value.min(limit);".into());
    b.push("    let room = limit - held;".into());
    b.push("    let kept = held +% room - room;".into());
    b.push("    return Counter(value: kept, limit);".into());
    b.push("}".into());
    with_doc(r, c, b, clause)
}

fn t_test(r: &mut Rng, c: &mut Ctx) -> Made {
    let name = format!("{}_checks", c.fresh(r));
    let (a, b, tag) = (num(r, 1, 90), num(r, 1, 90), num(r, 2, 9) as u8);
    let score = a.wrapping_mul(3).wrapping_add(b);
    let point_v = (a as u64)
        .wrapping_mul(31)
        .wrapping_add((b as u64).wrapping_mul(17))
        .wrapping_add((score as u64).wrapping_mul(7))
        .wrapping_add(tag as u64);
    let mix_v = a.wrapping_mul(c.k1).wrapping_add(b.wrapping_mul(c.k2));
    let bvec = vec![
        format!("fn {name}() -> bool on test {{"),
        format!("    let p = make_point({a}, {b}, {tag});"),
        "    let mut bag: Bag[u32] = Bag.new();".into(),
        "    let old = bag.put(1, 7);".into(),
        "    let values: [3]u32 = [4, 5, 6];".into(),
        format!("    let first_ok = point_value(&p) == {point_v} && mix_value({a}, {b}) == {mix_v};"),
        "    let second_ok = bag.len() == 1 && old.is_none() && sum_values(&values) == 15;".into(),
        "    return first_ok && second_ok;".into(),
        "}".into(),
    ];
    Made { text: join(&bvec), clause: false }
}

const CLAUSE_KINDS: [usize; 7] = [1, 2, 3, 7, 20, 22, 5];
const PLAIN_KINDS: [usize; 17] = [0, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23];

fn make_kind(kind: usize, r: &mut Rng, c: &mut Ctx) -> Made {
    match kind {
        0 => t_wrap_mix(r, c),
        1 => t_bounded_add(r, c),
        2 => t_bounded_mul(r, c),
        3 => t_slice_checked(r, c),
        4 => t_slice_wrap(r, c),
        5 => t_slice_transform(r, c),
        6 => t_while_sum(r, c),
        7 => t_record_make(r, c),
        8 => t_point_method(r, c),
        9 => t_outcome_make(r, c),
        10 => t_outcome_value(r, c),
        11 => t_failing_div(r, c),
        12 => t_failing_lookup(r, c),
        13 => t_own_alloc(r, c),
        14 => t_own_list(r, c),
        15 => t_own_div(r, c),
        16 => t_lock(r, c),
        17 => t_atomic(r, c),
        18 => t_generic_scaled(r, c),
        19 => t_bag_ops(r, c),
        20 => t_recursive(r, c),
        21 => t_float(r, c),
        22 => t_counter(r, c),
        23 => t_table(r, c),
        _ => t_cross(r, c),
    }
}

fn pad_fn(r: &mut Rng, c: &mut Ctx, want: usize) -> String {
    let name = c.fresh(r);
    let has_doc = want >= 8 && r.x(0.5);
    let mut b: Vec<String> = if has_doc {
        vec![format!("/// {}", pick(r, &NOTES))]
    } else {
        vec![]
    };
    b.push(format!("pub fn {name}(a: u32, b: u32) -> u32 {{"));
    b.push(format!("    let mut s: u32 = a *% {} +% b;", num(r, 3, 97)));
    let updates = want.saturating_sub(b.len() + 2);
    for i in 0..updates {
        if i % 5 == 4 {
            b.push("    s ^= s >> 3;".into());
        } else {
            b.push(format!("    s +%= {};", num(r, 1, 251)));
        }
    }
    b.push("    return s;".into());
    b.push("}".into());
    join(&b)
}

fn fault_fn(kind: usize, gidx: usize, seq: usize, r: &mut Rng) -> (String, &'static str) {
    let base = ["edge_at_seven", "add_counts", "reuse_buffer", "buffer_len", "peek_total"][kind];
    let name = format!("{base}_m{gidx}k{seq}");
    let (text, refusal) = match kind {
        0 => (
            format!(
                "pub fn {name}(xs: &[]u32) -> u32 requires xs.len <= 4 {{\n    return xs[7]; // index-unproven\n}}"
            ),
            "index-unproven",
        ),
        1 => (
            format!("pub fn {name}(a: u32, b: u32) -> u32 {{\n    return a + b; // overflow-possible\n}}"),
            "overflow-possible",
        ),
        2 => (
            format!(
                "pub fn {name}() -> u64 uses allocate {{\n    let xs = pages.allocate_slice::[u32](8) else return 0;\n    let ys = xs;\n    let n = ys.len as u64;\n    ys.free();\n    return n + xs.len as u64; // used-after-move\n}}"
            ),
            "used-after-move",
        ),
        3 => (
            format!(
                "pub fn {name}() -> u64 uses allocate {{\n    let xs = pages.allocate_slice::[u32](8) else return 0;\n    return xs.len as u64; // value-leaked\n}}"
            ),
            "value-leaked",
        ),
        _ => {
            let _ = r;
            (
                format!(
                    "pub fn {name}() -> u64 uses lock total, wait {{\n    let g = total.lock(); // borrow-escapes\n    return *g;\n}}"
                ),
                "borrow-escapes",
            )
        }
    };
    (text, refusal)
}

fn module_text(
    r: &mut Rng,
    gidx: usize,
    layer: usize,
    dep_names: &[String],
    regular_target: usize,
    faults: &[(String, &'static str)],
    totals: &mut (usize, usize),
) -> String {
    let mut c = Ctx {
        deps: dep_names.to_vec(),
        used: BTreeSet::new(),
        counter: 0,
        clause_fns: 0,
        all_fns: 0,
        k1: num(r, 3, 47),
        k2: num(r, 3, 37),
    };
    for reserved in ["mix_value", "sum_values", "make_point", "point_value", "halve_or_fail", "Bag.new", "Bag.put", "Bag.len"] {
        c.used.insert(reserved.to_string());
    }
    for f in faults {
        for w in f.0.split(|ch: char| !ch.is_alphanumeric() && ch != '_') {
            if w.starts_with("edge_at_seven") || w.starts_with("add_counts") || w.starts_with("reuse_buffer")
                || w.starts_with("buffer_len") || w.starts_with("peek_total")
            {
                c.used.insert(w.to_string());
            }
        }
    }
    let mut out: Vec<String> = vec![
        format!("// Layer {} module {}. Values move through records, slices and owners.", layer, gidx),
        "// The public helpers stay free of conditions so that callers in higher layers stay simple.".into(),
    ];
    if !dep_names.is_empty() {
        let mut uses: Vec<String> = dep_names.to_vec();
        uses.push("std.list.List".into());
        out.push(format!("use {};", uses.join(", ")));
    } else {
        out.push("use std.list.List;".into());
    }
    out.push("declare app: domain(memory: 8 << 20);".into());
    out.push(String::new());
    let table: Vec<String> = (0..8).map(|_| num(r, 1, 997).to_string()).collect();
    out.push("pub record Point { pub x: u32; pub y: u32; pub score: u32; pub tag: u8; }".into());
    out.push("pub union Outcome { empty; single(u32); both(first: u64, second: u64); bad; }".into());
    out.push("pub union SmallError { zero; bad; }".into());
    out.push("pub interface Scaled { fn scaled(self: &Self, factor: u32) -> u32; }".into());
    out.push(format!("pub const TABLE: [8]u32 = [{}];", table.join(", ")));
    out.push(format!("pub const LIMIT: u32 = {};", num(r, 100, 9000)));
    out.push(String::new());
    out.push("implement Scaled for Point {".into());
    out.push("    fn scaled(self: &Self, factor: u32) -> u32 {".into());
    out.push("        let base = self.x *% factor;".into());
    out.push("        return base +% self.y *% 3 +% self.score +% self.tag as u32;".into());
    out.push("    }".into());
    out.push("}".into());
    c.all_fns += 1;
    out.push("pub record Bag[T: type] { items: [4]optional[T]; used: usize; invariant used <= 4; }".into());
    out.push("pub record Counter { pub value: u64; pub limit: u64; }".into());
    out.push("static total: locked[u64] = locked.new(0);".into());
    out.push(format!("static seen: atomic[u32] = atomic.new({});", num(r, 0, 97)));
    out.push(String::new());
    let header: Vec<String> = vec![
        "pub fn Bag.new() -> Self {".into(),
        "    let items: [4]optional[T] = [.none; 4];".into(),
        "    return Bag(items, used: 0);".into(),
        "}".into(),
        "pub fn Bag.put(self: &mut Self, place: usize in 0 ..< 4, item: T) -> optional[T] {".into(),
        "    let old = self.items[place].replace(.some(item));".into(),
        "    if self.used < 4 { self.used += 1; }".into(),
        "    return old;".into(),
        "}".into(),
        "pub fn Bag.len(self: &Self) -> usize {".into(),
        "    let used = self.used;".into(),
        "    return used;".into(),
        "}".into(),
        "pub fn mix_value(a: u32, b: u32) -> u32 {".into(),
        format!("    let left = a *% {}; ", c.k1),
        format!("    return left +% b *% {};", c.k2),
        "}".into(),
        "pub fn sum_values(xs: &[]u32) -> u64 {".into(),
        "    let mut s: u64 = 0;".into(),
        "    for i in 0 ..< xs.len { s +%= xs[i] as u64; }".into(),
        "    return s;".into(),
        "}".into(),
        "pub fn make_point(x: u32, y: u32, tag: u8) -> Point {".into(),
        "    let score = x *% 3 +% y;".into(),
        "    return Point(x, y, score, tag);".into(),
        "}".into(),
        "pub fn point_value(p: &Point) -> u64 {".into(),
        "    let base = p.x as u64 *% 31 +% p.y as u64 *% 17;".into(),
        "    return base +% p.score as u64 *% 7 +% p.tag as u64;".into(),
        "}".into(),
        "pub fn halve_or_fail(a: u32) -> u32 else SmallError {".into(),
        "    if a == 0 { fail .zero; }".into(),
        "    let half = a / 2;".into(),
        "    return half;".into(),
        "}".into(),
    ];
    c.all_fns += 9;
    for (i, l) in header.into_iter().enumerate() {
        if i == 4 || i == 9 || i == 13 || i == 17 || i == 22 || i == 26 || i == 30 {
            out.push(String::new());
        }
        out.push(l);
    }
    // one guaranteed user of every dependency, of the list and of the two statics
    if !dep_names.is_empty() {
        let nm = c.fresh(r);
        out.push(String::new());
        out.push(format!("pub fn {nm}(a: u32, b: u32) -> u32 {{"));
        out.push("    let mut s: u32 = a;".into());
        for d in dep_names {
            out.push(format!("    s +%= {d}.mix_value(a, b);"));
        }
        out.push("    return s;".into());
        out.push("}".into());
        c.all_fns += 1;
    }
    for m in [t_own_list(r, &mut c), t_lock(r, &mut c), t_atomic(r, &mut c)] {
        c.all_fns += 1;
        c.clause_fns += usize::from(m.clause);
        out.push(String::new());
        out.extend(m.text.lines().map(str::to_string));
    }
    // two tests per module, guaranteed helpers only
    for _ in 0..2 {
        let t = t_test(r, &mut c);
        c.all_fns += 1;
        if out.len() + 1 + lines_of(&t.text) + 6 < regular_target {
            out.push(String::new());
            out.extend(t.text.lines().map(str::to_string));
        }
    }
    while out.len() + 7 < regular_target {
        let want_clause = (c.clause_fns as f64 + 1.0) / (c.all_fns as f64 + 1.0) < 0.34;
        let mut made: Option<Made> = None;
        for _ in 0..10 {
            let kind = if want_clause {
                CLAUSE_KINDS[r.to(CLAUSE_KINDS.len())]
            } else if r.x(0.22) {
                24 // cross escape handled as wrap when no deps
            } else {
                PLAIN_KINDS[r.to(PLAIN_KINDS.len())]
            };
            let m = make_kind(kind, r, &mut c);
            let need = lines_of(&m.text) + 1;
            if out.len() + need <= regular_target.saturating_sub(6) || out.len() + need == regular_target {
                made = Some(m);
                break;
            }
        }
        let Some(m) = made else { break };
        c.all_fns += 1;
        c.clause_fns += usize::from(m.clause);
        out.push(String::new());
        out.extend(m.text.lines().map(str::to_string));
    }
    if out.len() < regular_target {
        let rest = regular_target - out.len();
        if rest >= 6 {
            let text = pad_fn(r, &mut c, rest - 1);
            c.all_fns += 1;
            out.push(String::new());
            out.extend(text.lines().map(str::to_string));
        } else {
            // fill the last lines with short comments on the module text above
            while out.len() < regular_target {
                out.push("//".into());
            }
        }
    }
    totals.0 += c.clause_fns;
    totals.1 += c.all_fns;
    for (text, _) in faults {
        if !out.last().is_some_and(|l| l.is_empty()) {
            out.push(String::new());
        }
        out.extend(text.lines().map(str::to_string));
    }
    out.join("\n") + "\n"
}

pub fn run(args: &[String]) -> bool {
    if args.len() < 3 {
        eprintln!("usage: gab big-gen SEED LINES DIR [--faults N]");
        return false;
    }
    let Ok(seed) = args[0].parse::<u64>() else {
        eprintln!("big-gen: SEED is no number");
        return false;
    };
    let Ok(lines) = args[1].parse::<usize>() else {
        eprintln!("big-gen: LINES is no number");
        return false;
    };
    if lines == 0 {
        eprintln!("big-gen: LINES is 0");
        return false;
    }
    let dir = &args[2];
    let mut faults: usize = 0;
    let mut i = 3;
    while i < args.len() {
        if args[i] == "--faults" && i + 1 < args.len() {
            let Ok(n) = args[i + 1].parse::<usize>() else {
                eprintln!("big-gen: --faults wants a number");
                return false;
            };
            faults = n;
            i += 2;
        } else if let Some(v) = args[i].strip_prefix("--faults=") {
            let Ok(n) = v.parse::<usize>() else {
                eprintln!("big-gen: --faults wants a number");
                return false;
            };
            faults = n;
            i += 1;
        } else {
            eprintln!("big-gen: unknown argument {}", args[i]);
            return false;
        }
    }
    let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let count = if lines < 600 { 1 } else { (lines / 550).max(2) };
    let layers = (8 + r.to(5)).min(count).max(1);
    // modules per layer, the earlier layers take the remainder
    let (base, extra) = (count / layers, count % layers);
    let mut layer_of: Vec<usize> = vec![];
    let mut names: Vec<String> = vec![];
    for l in 0..layers {
        let n = base + usize::from(l < extra);
        for k in 0..n {
            layer_of.push(l);
            names.push(format!("bg{l}x{k}"));
        }
    }
    // target sizes that add up to LINES
    let avg = lines / count;
    let vary = (avg / 5).max(1);
    let min_size = if avg >= 300 { 300 } else { avg.saturating_sub(40).max(90) };
    let mut sizes: Vec<usize> = (0..count)
        .map(|_| avg.saturating_add(r.to(2 * vary + 1)).saturating_sub(vary).clamp(min_size, 800).max(1))
        .collect();
    let mut sum: usize = sizes.iter().sum();
    let mut at = 0usize;
    while sum < lines {
        if sizes[at % count] < 800 {
            sizes[at % count] += 1;
            sum += 1;
        }
        at += 1;
        if at > 4 * lines + 16 {
            break;
        }
    }
    at = 0;
    while sum > lines {
        if sizes[at % count] > min_size {
            sizes[at % count] -= 1;
            sum -= 1;
        }
        at += 1;
        if at > 4 * lines + 16 {
            break;
        }
    }
    if count == 1 {
        sizes[0] = lines;
    }
    // faults spread over the modules in order from a seeded start
    let start = if count > 0 { r.to(count) } else { 0 };
    let mut per_module: Vec<Vec<(String, &'static str)>> = (0..count).map(|_| vec![]).collect();
    let mut fault_lines: Vec<usize> = vec![0; count];
    let mut seq_in_module = vec![0usize; count];
    for j in 0..faults {
        let m = (start + j) % count;
        let kind = j % 5;
        let (text, refusal) = fault_fn(kind, m, seq_in_module[m], &mut r);
        seq_in_module[m] += 1;
        fault_lines[m] += lines_of(&text) + 1;
        per_module[m].push((text, refusal));
    }
    // dependencies: 2 to 6 modules of lower layers
    let mut deps_of: Vec<Vec<usize>> = vec![];
    for m in 0..count {
        let lowers: Vec<usize> = (0..m).filter(|&k| layer_of[k] < layer_of[m]).collect();
        let k = if lowers.is_empty() {
            0
        } else if lowers.len() == 1 {
            1
        } else {
            (2 + r.to(5)).min(6).min(lowers.len())
        };
        let mut pool = lowers.clone();
        for t in 0..k {
            let j = t + r.to(pool.len() - t);
            pool.swap(t, j);
        }
        let mut chosen: Vec<usize> = pool[..k].to_vec();
        chosen.sort_unstable();
        deps_of.push(chosen);
    }
    // write the files; remove stale generated files of an earlier run in this directory first
    if let Err(e) = std::fs::create_dir_all(dir) {
        eprintln!("big-gen: {dir}: {e}");
        return false;
    }
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            let n = e.file_name().to_string_lossy().to_string();
            if n.starts_with("bg") && n.ends_with(".gab") {
                let _ = std::fs::remove_file(e.path());
            }
        }
    }
    let mut totals = (0usize, 0usize);
    let mut written = 0usize;
    let mut manifest: Vec<String> = vec![];
    for m in 0..count {
        let dep_names: Vec<String> = deps_of[m].iter().map(|&d| names[d].clone()).collect();
        let regular = sizes[m].saturating_sub(fault_lines[m]);
        let text = module_text(
            &mut r,
            m,
            layer_of[m],
            &dep_names,
            regular,
            &per_module[m],
            &mut totals,
        );
        let total_lines = text.lines().count();
        written += total_lines;
        // fault lines inside the finished text
        let mut seen = 0usize;
        for (idx, l) in text.lines().enumerate() {
            for (_, name) in &per_module[m] {
                if l.ends_with(&format!("// {name}")) {
                    manifest.push(format!("fault {}:{} {name}", format!("{}/{}.gab", dir.trim_end_matches('/'), names[m]), idx + 1));
                    seen += 1;
                }
            }
        }
        let _ = seen;
        let path = format!("{}/{}.gab", dir.trim_end_matches('/'), names[m]);
        if let Err(e) = std::fs::write(&path, &text) {
            eprintln!("big-gen: {path}: {e}");
            return false;
        }
    }
    println!(
        "big-gen seed={seed} lines_want={lines} lines_written={written} modules={count} layers={layers} faults={faults} clause_fns={} of {} ({:.1}%)",
        totals.0,
        totals.1,
        if totals.1 > 0 { 100.0 * totals.0 as f64 / totals.1 as f64 } else { 0.0 }
    );
    for m in &manifest {
        println!("{m}");
    }
    true
}
