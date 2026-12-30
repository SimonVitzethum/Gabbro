//! Types: numbers are `Int`, slices and arrays are lists, records and unions become types of Lean.
use super::*;

pub fn bits(n: &str) -> Option<(u32, bool)> { if !is_int(n) { return None; } Some((width(n) as u32, n.starts_with('i'))) }
/// What only marks a value: the value itself is the same.
pub fn bare(t: &Ty) -> Ty {
    let mut t = behind(t);
    while matches!(ntype(&t), "secret" | "le" | "be" | "inverted" | "exposed" | "cleared") && !targs(&t).is_empty() { t = behind(&targs(&t)[0]); }
    t
}
pub fn optional(t: &Ty) -> Option<Ty> { let t = bare(t); if ntype(&t) == "?" || ntype(&t) == "optional" { targs(&t).first().cloned() } else { None } }
pub fn element(t: &Ty) -> Option<Ty> { match &*bare(t) { Tk::S(x) | Tk::A(_, x) => Some(x.clone()), _ => None } }

impl<'a> Lx<'a> {
    pub fn ty(&mut self, t: &Ty) -> R<String> {
        let t = bare(t);
        if let Some(x) = optional(&t) { let x = self.ty(&x)?; return Ok(format!("Option {}", paren(&x))); }
        Ok(match &*t {
            Tk::S(x) | Tk::A(_, x) => { let x = self.ty(x)?; format!("List {}", paren(&x)) }
            Tk::Tup(v) if v.is_empty() => "Unit".into(),
            Tk::Tup(v) => v.iter().map(|x| self.ty(&x.1).map(|s| paren_prod(&s))).collect::<R<Vec<_>>>()?.join(" × "),
            Tk::G(n) => {
                let x = self.p.d(self.fun);
                if let Some((_, b)) = x.gens.iter().find(|g| g.0 == *n) { let k = self.gen_of(n, b, x.m)?; if let Gen::Word = k { return Ok("Int".into()); } if let Gen::Fun(d) = k { let args: Vec<Str> = b[0].split_once('[').map(|a| a.1.trim_end_matches(']').split(',').map(|s| s.trim().into()).collect()).unwrap_or_default(); return self.arrow(d, &args); } }
                word(n)
            }
            Tk::Lit => "Int".into(),
            Tk::N(n, a, d, _) => {
                if bits(n).is_some() { return Ok("Int".into()); }
                match (&**n, d) {
                    ("bool", _) => "Bool".into(),
                    ("()" | "void" | "unit", _) => "Unit".into(),
                    (_, Some(d)) if &*self.p.d(*d).kind == "fn" && self.p.d(*d).sig.is_some() => return self.arrow(*d, &[]),
                    ("Self", None) => return Err("a type of its own here".into()),
                    (_, Some(d)) if matches!(&*self.p.d(*d).kind, "record" | "union" | "enum") => {
                        self.declare(*d)?;
                        let mut s = self.name_of(*d);
                        let gens = self.p.d(*d).gens.len();
                        let x = self.p.d(*d);
                        let kinds: Vec<Gen> = x.gens.iter().map(|g| self.gen_of(&g.0, &g.1, x.m)).collect::<R<_>>()?;
                        if a.is_empty() && gens > 0 { for (g, k) in self.p.d(*d).gens.clone().iter().zip(&kinds) { if !matches!(k, Gen::Type) { continue; } s.push(' '); s.push_str(&word(&g.0)); } }
                        for (x, k) in a.iter().zip(&kinds) { if !matches!(k, Gen::Type) { continue; } let x = self.ty(x)?; s.push(' '); s.push_str(&paren(&x)); }
                        s
                    }
                    _ if is_float(n) => return Err(format!("numbers of the type {n}")),
                    _ => return Err(format!("the type {}", show(&t))),
                }
            }
            _ => return Err(format!("the type {}", show(&t))),
        })
    }

    fn declare(&mut self, d: usize) -> R<()> {
        if let Some(r) = self.types.get(&d) { return r.clone(); }
        self.types.insert(d, Err(format!("the type {} contains itself", self.p.d(d).name)));
        let r = self.shape(d);
        self.types.insert(d, r.clone());
        r
    }
    fn shape(&mut self, d: usize) -> R<()> {
        let x = self.p.d(d);
        if x.attrs.iter().any(|a| a.contains("opaque")) { return Err(format!("the right {}", x.name)); }
        let mut nums = vec![];
        for (g, b) in &x.gens { if let Ok(Gen::Number) = self.gen_of(g, b, x.m) { nums.push(word(g)); } else if !matches!(self.gen_of(g, b, x.m), Ok(Gen::Type)) { return Err(format!("the parameter {g} of the type {}", x.name)); } }
        let name = self.name_of(d);
        let of: Vec<_> = x.gens.iter().filter(|g| !nums.contains(&word(&g.0))).collect();
        let kept = std::mem::replace(&mut self.gens, nums.clone());
        let was = std::mem::replace(&mut self.clause, true);
        let r = self.shaped(d, &name, &of, &nums);
        self.gens = kept; self.clause = was;
        r
    }
    fn shaped(&mut self, d: usize, name: &str, of: &[&(Str, Vec<Str>)], nums: &[String]) -> R<()> {
        let x = self.p.d(d);
        let gens: String = of.iter().map(|g| format!(" ({} : Type)", word(&g.0))).collect();
        let args: String = of.iter().map(|g| format!(" {}", word(&g.0))).collect();
        let mut s = String::new();
        let mut ok = vec![];
        if &*x.kind == "record" {
            let _ = writeln!(s, "structure {name}{gens} where");
            for (f, t) in &x.fields { let lt = self.ty(t)?; let _ = writeln!(s, "  {} : {lt}", word(f)); if let Some(q) = self.fits(t, &format!("x.{}", word(f)))? { ok.push(q); } }
            let base = self.vars.len();
            let me = self.bind("self", Arc::new(Tk::N(x.name.clone(), vec![], Some(d), None)), None);
            self.vars[me].lean = "x".into();
            for n in nums { let k = self.bind(n, named("usize"), None); self.vars[k].lean = n.clone(); }
            for e in &x.inv { match self.prop(e) { Ok(q) => ok.push(format!("({q})")), Err(w) => { let n = format!("{name}: an invariant is left out: {w}"); self.notes.push(n); } } }
            self.vars.truncate(base);
        } else {
            let _ = writeln!(s, "inductive {name}{gens} where");
            for (c, fs) in &x.cases {
                let mut one = format!("  | {}", word(c));
                for (f, t) in fs { let lt = self.ty(t)?; let _ = write!(one, " ({} : {lt})", word(if f.is_empty() { "value" } else { f })); }
                let mut q = vec![];
                for (k, (_, t)) in fs.iter().enumerate() { if let Some(y) = self.fits(t, &format!("a{k}"))? { q.push(y); } }
                let bs: String = (0..fs.len()).map(|k| format!(" a{k}")).collect();
                ok.push(format!("| .{}{bs} => {}", word(c), if q.is_empty() { "True".into() } else { q.join(" ∧ ") }));
                let _ = writeln!(s, "{one}");
            }
        }
        s.push_str(if x.cases.is_empty() && &*x.kind != "record" { "" } else { "deriving Inhabited, DecidableEq, Repr\n" });
        let _ = writeln!(s, "/-- The values that the type has in the program. -/\ndef {name}.ok{gens}{} (x : {name}{args}) : Prop :=", nums.iter().map(|n| format!(" ({n} : Int)")).collect::<String>());
        if &*x.kind == "record" { let _ = writeln!(s, "  {}\n", if ok.is_empty() { "True".into() } else { ok.join(" ∧\n  ") }); } else { let _ = writeln!(s, "  match x with\n  {}\n", ok.join("\n  ")); }
        self.text.push_str(&s);
        Ok(())
    }

    /// What holds of every value of the type, beyond its type in Lean.
    pub fn fits(&mut self, t: &Ty, x: &str) -> R<Option<String>> {
        let mut m = vec![];
        let y = if x.starts_with('y') { format!("{x}'") } else { "y".into() };
        if let Tk::N(_, _, _, Some(r)) = &*behind(t) {
            if let (Ok(lo), Ok(hi)) = (self.pure(&r.lo), self.pure(&r.hi)) { m.push(format!("{lo} ≤ {x} ∧ {x} {} {hi}", if &*r.op == "..<" { "<" } else { "≤" })); }
        }
        let t = bare(t);
        if let Some(o) = optional(&t) { if let Some(q) = self.fits(&o, &y)? { m.push(format!("(∀ {y} ∈ {x}, {q})")); } return Ok(join(m)); }
        match &*t {
            Tk::S(e) => { m.push(format!("Gab.len {x} < 2 ^ 63")); if let Some(q) = self.fits(e, &y)? { m.push(format!("(∀ {y} ∈ {x}, {q})")); } }
            Tk::A(n, e) => { if let Some(k) = crate::emit::types::array_len(self.p, n) { m.push(format!("Gab.len {x} = {k}")); } else if self.gens.iter().any(|g| **g == **n) { m.push(format!("Gab.len {x} = {n}")); } if let Some(q) = self.fits(e, &y)? { m.push(format!("(∀ {y} ∈ {x}, {q})")); } }
            Tk::N(n, a, d, _) => {
                if let Some((w, s)) = bits(n) { m.push(if s { format!("(-2 ^ {}) ≤ {x} ∧ {x} < 2 ^ {}", w - 1, w - 1) } else { format!("0 ≤ {x} ∧ {x} < 2 ^ {w}") }); }
                else if let Some(d) = d { if self.types.get(d).is_some_and(|r| r.is_ok()) { let y = self.p.d(*d); let mut g = String::new(); let mut nums = String::new(); let mut good = true;
                    for (k, q) in y.gens.iter().enumerate() { if let Ok(Gen::Number) = self.gen_of(&q.0, &q.1, y.m) { let s = a.get(k).map(show).unwrap_or(q.0.to_string()); match crate::emit::types::const_of(self.p, &s) { Some(v) => nums.push_str(&format!(" {v}")), None if self.gens.contains(&s) => nums.push_str(&format!(" {s}")), None => good = false } } else { g.push_str(" _"); } }
                    g.push_str(&nums);
                    if good { m.push(format!("{}.ok{g} {}", self.name_of(*d), paren(x))); } } }
            }
            _ => {}
        }
        Ok(join(m))
    }
}
fn join(m: Vec<String>) -> Option<String> { if m.is_empty() { None } else { Some(m.join(" ∧ ")) } }
