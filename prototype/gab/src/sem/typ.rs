//! Written types become types; fields, cases and signatures of declarations.
use super::ty::*;
use super::{Decl, Named, Sem, Sig};
use crate::base::ast::{expr, Ep, K};
use crate::base::name::{name, Name};
use crate::base::rx::rx;
use crate::base::tree::{Np, X};
use std::sync::Arc;

/// The classes that the document names in the place of a type: they fit everything here.
const CLASSES: &str = " direction word heap holder predicate function question_name session_name state_name \
protocol_name static_place type level_name domain_name device_name interface_name function_type register_layout \
register_name vertex_type pipeline_name pixel_format lane_pattern atomics_only host_numbers architecture byte_order \
sizes boot_way processor_start areas controller timer_source disturbance units idle_states revisions capabilities \
trigger executable_format family folder window_place raster depth targets functions fault_kind timing_channel \
library_roles media_format provider scheduler_place channel_name session_side interrupt_name messages_name \
function_name tag_context_name arguments moving_arguments result_of received fields_of values bits_of texel tickets \
area ";

pub fn is_class(n: &str) -> bool {
    CLASSES.contains(&format!(" {n} "))
}

fn is_constant_name(n: &str) -> bool {
    rx(r"[A-Z][A-Z0-9_]*").full(n).is_some()
}

impl Sem {
    /// The value of a constant expression: literals and arithmetic over them, and
    /// names of constants, bare or behind the name of their module.
    pub fn const_value(&mut self, e: &Ep, m: Mi, depth: u32) -> Option<i128> {
        if depth > 16 {
            return None;
        }
        match &e.k {
            K::Lit("INT", t) => number_literal(t),
            K::Un("-", a) => Some(self.const_value(a, m, depth + 1)?.saturating_neg()),
            K::Bin(op @ ("+" | "-" | "*" | "<<"), a, b) => {
                let (x, y) = (self.const_value(a, m, depth + 1)?, self.const_value(b, m, depth + 1)?);
                Some(match &**op {
                    "+" => x.saturating_add(y),
                    "-" => x.saturating_sub(y),
                    "*" => x.saturating_mul(y),
                    _ => (0..y.min(300)).fold(x, |x, _| x.saturating_mul(2)),
                })
            }
            K::Id(n) => {
                let d = self.find_kind(m, n, "const")?;
                let (dm, de) = (self.d(d).m, expr_of(&self.d(d))?);
                self.const_value(&de, dm, depth + 1)
            }
            K::Fld(..) => {
                let path = super::fun::Fun::txt(e);
                let (head, tail) = path.rsplit_once('.')?;
                let mi = Mi(self.mods.iter().position(|mm| mm.name == name(head))? as u32);
                let d = self.find_kind(mi, tail, "const")?;
                let de = expr_of(&self.d(d))?;
                self.const_value(&de, mi, depth + 1)
            }
            _ => None,
        }
    }
    /// The declared range of a constant that has no value of its own, as the
    /// texts of its ends and whether the high end is excluded:
    /// `usize in 0 ..= 12288`, `usize in 1 ..< 4096`.
    fn const_range(d: &Decl) -> Option<(String, String, bool)> {
        let mut found: Option<(String, String, bool)> = None;
        d.node.visit(&mut |n| {
            if found.is_some() || n.n != "range" || n.c.len() < 3 {
                return;
            }
            let end = |k: usize| n.c[k].node().map_or_else(|| n.c[k].text(), |q| q.spaced());
            found = Some((end(0), end(2), n.c[1].text().trim() == "..<"));
        });
        found
    }
    /// The interval of a constant declared with a range: its low end to its
    /// high end (less one where the range excludes it).
    fn range_interval(&mut self, rg: &(String, String, bool), types: &Bound, dm: Mi, depth: u32) -> Option<(i128, i128)> {
        let lo = self.len_interval_at(&rg.0, types, dm, depth + 1)?;
        let hi = self.len_interval_at(&rg.1, types, dm, depth + 1)?;
        let hi = if rg.2 { hi.1.checked_sub(1)? } else { hi.1 };
        if lo.0 > hi {
            return None;
        }
        Some((lo.0, hi))
    }
    /// The value of a constant as text, or the text itself.
    /// A length as an interval `[low, high]`: a constant that the target
    /// fixes and whose declaration gives a range stands for that range, a
    /// constant with a value for that value twice. See `len_value` for the
    /// exact end and `len_high` for the end a frame is charged.
    pub fn len_interval(&mut self, expr: &str, types: &Bound, m: Mi) -> Option<(u64, u64)> {
        let (lo, hi) = self.len_interval_at(expr, types, m, 0)?;
        Some((u64::try_from(lo).ok()?, u64::try_from(hi).ok()?))
    }
    /// The high end of a length interval: what a frame is charged for it.
    pub fn len_high(&mut self, expr: &str, types: &Bound, m: Mi) -> Option<u64> {
        self.len_interval(expr, types, m).map(|(_, hi)| hi)
    }
    /// The low end of a length interval.
    pub fn len_low(&mut self, expr: &str, types: &Bound, m: Mi) -> Option<u64> {
        self.len_interval(expr, types, m).map(|(lo, _)| lo)
    }
    /// The exact value of a length, where the interval is one value. An
    /// offset that must be exact asks here and stays unknown (`None`) where
    /// the length is a range.
    pub fn len_value(&mut self, expr: &str, types: &Bound, m: Mi) -> Option<u64> {
        let (lo, hi) = self.len_interval(expr, types, m)?;
        if lo == hi { Some(lo) } else { None }
    }

    fn len_interval_at(&mut self, expr: &str, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
        // A constant that names itself through the bound, or a circle of
        // constants, has no value here: unknown, never a walk without end.
        if depth > 32 {
            return None;
        }
        let x = self;
        fn ws(s: &str, pos: &mut usize) {
            while s.as_bytes().get(*pos).is_some_and(|c| c.is_ascii_whitespace()) {
                *pos += 1;
            }
        }
        fn eat(s: &str, pos: &mut usize, tok: &str) -> bool {
            ws(s, pos);
            if s[*pos..].starts_with(tok) {
                *pos += tok.len();
                true
            } else {
                false
            }
        }
        fn ident(s: &str, pos: &mut usize) -> Option<String> {
            ws(s, pos);
            let bytes = s.as_bytes();
            let start = *pos;
            while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
                *pos += 1;
            }
            if *pos == start {
                return None;
            }
            let mut name = s[start..*pos].to_string();
            loop {
                let save = *pos;
                ws(s, pos);
                if *pos < bytes.len() && bytes[*pos] == b'.' && bytes.get(*pos + 1).is_some_and(|c| c.is_ascii_alphabetic() || *c == b'_') {
                    *pos += 1;
                    let st = *pos;
                    while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
                        *pos += 1;
                    }
                    name.push('.');
                    name.push_str(&s[st..*pos]);
                } else {
                    *pos = save;
                    break;
                }
            }
            Some(name)
        }
        fn atom(x: &mut Sem, s: &str, pos: &mut usize, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
            ws(s, pos);
            let bytes = s.as_bytes();
            if *pos < bytes.len() && bytes[*pos].is_ascii_digit() {
                let start = *pos;
                while *pos < bytes.len() && (bytes[*pos].is_ascii_alphanumeric() || bytes[*pos] == b'_') {
                    *pos += 1;
                }
                let text: String = s[start..*pos].chars().filter(|c| *c != '_').collect();
                let v = if let Some(hex) = text.strip_prefix("0x") {
                    i128::from_str_radix(hex, 16).ok()?
                } else {
                    text.parse::<i128>().ok()?
                };
                return Some((v, v));
            }
            let name = ident(s, pos)?;
            if name == "size_of" {
                if !eat(s, pos, "::") || !eat(s, pos, "[") {
                    return None;
                }
                ws(s, pos);
                let start = *pos;
                while *pos < bytes.len() && bytes[*pos] != b']' {
                    *pos += 1;
                }
                let inner = s[start..*pos].trim().to_string();
                if !eat(s, pos, "]") || !eat(s, pos, "(") || !eat(s, pos, ")") {
                    return None;
                }
                let t = match types.get(&crate::base::name::name(&inner)) {
                    Some(t) => t.clone(),
                    None => {
                        let head = inner.split('[').next().unwrap_or("").trim();
                        let mut found = None;
                        for kind in ["record", "layout", "union", "type"] {
                            if let Some(d) = x.find_kind(m, crate::base::name::name(head), kind) {
                                found = Some(d);
                                break;
                            }
                        }
                        T::N(crate::base::name::name(head), vec![].into(), found, None)
                    }
                };
                let t = x.subst(&t, types);
                return x.layout_span(&t, m, types).map(|(lo, hi, _)| (lo as i128, hi as i128));
            }
            if let Some(v) = types.get(&crate::base::name::name(&name)) {
                return match v {
                    T::Const(c) if c.to_string() == name => None,
                    T::Const(c) => {
                        let c = c.to_string();
                        x.len_interval_at(&c, types, m, depth + 1)
                    }
                    T::Gen(g) if *g == crate::base::name::name(&name) => None,
                    other => other.to_string().parse::<i128>().ok().map(|v| (v, v)),
                };
            }
            if let Some((head, tail)) = name.rsplit_once('.') {
                let ht = types.get(&crate::base::name::name(head)).cloned().or_else(|| {
                    types.values().find_map(|v| {
                        let d = v.decl()?;
                        let pos = x.d(d).gens.iter().position(|g| &*g.0 == head)?;
                        v.args().get(pos).cloned()
                    })
                });
                if let Some(ht) = &ht {
                    let key = x.owner_key(ht);
                    if let Some(v) = x.constants.get(&(key, crate::base::name::name(tail))) {
                        let v = v.parse::<i128>().ok()?;
                        return Some((v, v));
                    }
                }
                for mm in x.all_mods() {
                    let mn = x.m(mm).name;
                    if mn == crate::base::name::name(head) || mn.to_string().ends_with(&format!(".{head}")) {
                        if let Some(d) = x.find_kind(mm, crate::base::name::name(tail), "const") {
                            let decl = x.d(d).clone();
                            let dm = decl.m;
                            if let Some(de) = expr_of(&decl) {
                                let text = len_text(&de);
                                return x.len_interval_at(&text, types, dm, depth + 1);
                            }
                            // A constant the target fixes (`cpu.vector_state_bytes`)
                            // stands for the range its declaration gives.
                            if let Some(rg) = Sem::const_range(&decl) {
                                return x.range_interval(&rg, types, dm, depth + 1);
                            }
                            return None;
                        }
                    }
                }
                return None;
            }
            if let Some(d) = x.find_kind(m, crate::base::name::name(&name), "const") {
                let decl = x.d(d).clone();
                let dm = decl.m;
                if let Some(de) = expr_of(&decl) {
                    let text = len_text(&de);
                    return x.len_interval_at(&text, types, dm, depth + 1);
                }
                if let Some(rg) = Sem::const_range(&decl) {
                    return x.range_interval(&rg, types, dm, depth + 1);
                }
                return None;
            }
            let v = x.value_of(Some(m), &name);
            let v = v.parse::<i128>().ok()?;
            Some((v, v))
        }
        fn unary(x: &mut Sem, s: &str, pos: &mut usize, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
            if eat(s, pos, "-") {
                let (lo, hi) = unary(x, s, pos, types, m, depth)?;
                return Some((hi.checked_neg()?, lo.checked_neg()?));
            }
            if eat(s, pos, "+") {
                return unary(x, s, pos, types, m, depth);
            }
            if eat(s, pos, "(") {
                let v = parse_expr(x, s, pos, types, m, depth)?;
                if !eat(s, pos, ")") {
                    return None;
                }
                return Some(v);
            }
            atom(x, s, pos, types, m, depth)
        }
        fn mul(x: &mut Sem, s: &str, pos: &mut usize, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
            let mut v = unary(x, s, pos, types, m, depth)?;
            loop {
                if eat(s, pos, "*") {
                    let r = unary(x, s, pos, types, m, depth)?;
                    let cs = [v.0.checked_mul(r.0)?, v.0.checked_mul(r.1)?, v.1.checked_mul(r.0)?, v.1.checked_mul(r.1)?];
                    v = (*cs.iter().min()?, *cs.iter().max()?);
                } else if eat(s, pos, "/") {
                    let r = unary(x, s, pos, types, m, depth)?;
                    if r.0 <= 0 && 0 <= r.1 {
                        return None;
                    }
                    let cs = [v.0.checked_div(r.0)?, v.0.checked_div(r.1)?, v.1.checked_div(r.0)?, v.1.checked_div(r.1)?];
                    v = (*cs.iter().min()?, *cs.iter().max()?);
                } else if eat(s, pos, "%") {
                    let r = unary(x, s, pos, types, m, depth)?;
                    v = if v.0 == v.1 && r.0 == r.1 {
                        if r.0 == 0 {
                            return None;
                        }
                        let q = v.0.checked_rem(r.0)?;
                        (q, q)
                    } else if v.0 >= 0 && r.0 > 0 {
                        (0, v.1.min(r.1 - 1))
                    } else if v.1 <= 0 && r.0 > 0 {
                        (v.0.max(-(r.1 - 1)), 0)
                    } else {
                        return None;
                    };
                } else {
                    return Some(v);
                }
            }
        }
        fn add(x: &mut Sem, s: &str, pos: &mut usize, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
            let mut v = mul(x, s, pos, types, m, depth)?;
            loop {
                if eat(s, pos, "+") {
                    let r = mul(x, s, pos, types, m, depth)?;
                    v = (v.0.checked_add(r.0)?, v.1.checked_add(r.1)?);
                } else if eat(s, pos, "-") {
                    // The high end of a difference takes the low end of the
                    // term subtracted, never its high end.
                    let r = mul(x, s, pos, types, m, depth)?;
                    v = (v.0.checked_sub(r.1)?, v.1.checked_sub(r.0)?);
                } else {
                    return Some(v);
                }
            }
        }
        fn parse_expr(x: &mut Sem, s: &str, pos: &mut usize, types: &Bound, m: Mi, depth: u32) -> Option<(i128, i128)> {
            let mut v = add(x, s, pos, types, m, depth)?;
            loop {
                if eat(s, pos, "<<") || eat(s, pos, ">>") {
                    // The operator just eaten decides; recover it from the text before pos.
                    let left = matches!(s[..*pos].trim_end().strip_suffix("<<"), Some(_));
                    let r = add(x, s, pos, types, m, depth)?;
                    let mut lo: Option<i128> = None;
                    let mut hi: Option<i128> = None;
                    for b in [v.0, v.1] {
                        for sh in [r.0, r.1] {
                            if !(0..=1024).contains(&sh) {
                                return None;
                            }
                            let q = if left { b.checked_shl(sh as u32)? } else { b.checked_shr(sh as u32)? };
                            lo = Some(lo.map_or(q, |z: i128| z.min(q)));
                            hi = Some(hi.map_or(q, |z: i128| z.max(q)));
                        }
                    }
                    v = (lo?, hi?);
                } else {
                    return Some(v);
                }
            }
        }
        let mut pos = 0usize;
        let v = parse_expr(x, expr, &mut pos, types, m, depth)?;
        ws(expr, &mut pos);
        if pos != expr.len() {
            return None;
        }
        Some(v)
    }


    pub fn value_of(&mut self, m: Option<Mi>, s: &str) -> Name {
        let s = name(&without_gaps(s));
        if let Some(v) = number_literal(&s) {
            return name(&v.to_string());
        }
        let Some(m) = m else { return s };
        // A qualified constant names its module: `other.FOUR`.
        let (m, bare) = match s.rsplit_once('.') {
            Some((head, tail)) if rx(r"[A-Z][A-Z0-9_]*").full(tail).is_some() => {
                match self.mods.iter().position(|mm| mm.name == name(head)) {
                    Some(i) => (Mi(i as u32), name(tail)),
                    None => (m, s),
                }
            }
            _ => (m, s),
        };
        if self.m(m).d.contains_key(bare) || rx(r"[A-Z_0-9]+").full(bare).is_some() {
            if let Some(d) = self.find_kind(m, bare, "const") {
                let (dm, de) = (self.d(d).m, expr_of(&self.d(d)));
                if let Some(de) = de {
                    if let Some(v) = self.const_value(&de, dm, 0) {
                        return name(&v.to_string());
                    }
                    return s;
                }
            }
        }
        s
    }
    pub fn typ(&mut self, x: &Np, m: Mi, gs: &[Name], own: Option<&T>) -> T {
        if x.n != "type" && x.n != "value_type" {
            return self.named_type(x, m, gs, own);
        }
        let c = &x.c;
        let last = |s: &mut Sem| s.typ(c.last().unwrap().node().unwrap(), m, gs, own);
        match &c[0] {
            X::N(n) if n.n == "name_type" => {
                let t = self.named_type(n, m, gs, own);
                let (true, T::N(n, a, d, _)) = (c.len() > 1, &t) else { return t };
                if is_float(n) {
                    self.err(x.l, "type-mismatch", "a range of a float type");
                }
                let range = c[2].node().map(|r| (r.clone(), m));
                T::N(n, a.clone(), *d, Some(Arc::new(Extra { range, ..Extra::default() })))
            }
            X::N(_) => last(self),
            X::T(t) if t.t == "&" => borrow(c[1].t(), last(self)),
            X::T(t) if t.t == "dyn" => {
                let z = last(self);
                self.check_dyn(&z, x.l);
                T::Dyn(Arc::new(z))
            }
            X::T(_) if c.len() == 4 => {
                let n = match c[1].node() {
                    // The length as an expression: literals, arithmetic and constants
                    // of this or another module all fold to their value.
                    Some(len) => {
                        let e = expr(len);
                        if let K::Fld(..) = &e.k {
                            let path = super::fun::Fun::txt(&e);
                            if let Some((head, tail)) = path.rsplit_once('.') {
                                if let Some(mi) = self.mods.iter().position(|mm| mm.name == name(head)).map(|i| Mi(i as u32)) {
                                    if mi != m || self.facing {
                                        if let Some(d) = self.find_kind(mi, tail, "const") {
                                            let dcl = self.d(d);
                                            let hidden = if mi != m {
                                                !self.visible_to(&dcl, m)
                                            } else {
                                                !(dcl.public && !dcl.folder_pub)
                                            };
                                            if hidden {
                                                self.err(x.l, "access-private", path);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.const_value(&e, m, 0).map_or_else(|| self.value_of(Some(m), &len_text(&e)), |v| name(&v.to_string()))
                    }
                    None => self.value_of(Some(m), &c[1].text()),
                };
                array(n, last(self))
            }
            X::T(_) => slice(last(self)),
        }
    }
    /// An interface behind `dyn`: no constants, `self` behind a borrow, no other `Self`, no parameters.
    fn check_dyn(&mut self, z: &T, l: usize) {
        let Some(i) = z.decl().filter(|d| self.d(*d).kind == "interface") else { return };
        let i = self.d(i);
        if i.node.all(&["interface_part"]).any(|q| super::load::bare(q).c[0].is(&["const"])) {
            self.err(l, "dyn-form", format!("{} has constants", i.name));
        }
        for (n, f) in &i.parts {
            let f = self.d(*f);
            if f.kind != "fn" {
                continue;
            }
            let text = f.node.text();
            let own = rx(r"\bself:(?:&(?:mut)?Self\b|own\[Self\])");
            if !own.is(&text) {
                self.err(l, "dyn-form", format!("{}.{n} takes no self behind a borrow or an owner", i.name));
                continue;
            }
            let first = own.cap(&text).unwrap();
            let rest = format!("{}{}", &text[..first.start()], &text[first.end()..]);
            let rest = rx(r"\bofSelf\b").replace(&rest, |_| String::new());
            if rx(r"\bSelf\b").is(&rest) {
                self.err(l, "dyn-form", format!("{}.{n} names Self beside self", i.name));
            } else if !super::load::gens(&f.node).is_empty() {
                self.err(l, "dyn-form", format!("{}.{n} has parameters", i.name));
            }
        }
    }
    /// Has the interface a function that ends its object?
    pub fn ends_itself(&self, z: &T) -> bool {
        let Some(i) = z.decl().filter(|d| self.d(*d).kind == "interface") else { return false };
        let i = self.d(i);
        i.parts.iter().any(|(_, f)| rx(r"\bself:own\[Self\]").is(&self.d(*f).node.text()))
    }
    fn named_type(&mut self, x: &Np, m: Mi, gs: &[Name], own: Option<&T>) -> T {
        let p = x.c[0].node().unwrap().names();
        let mut a = vec![];
        for z in x.all(&["generic_args"]).flat_map(|y| y.all(&["generic_arg"])) {
            a.push(self.argument(z, m, gs, own));
        }
        let n = *p.last().unwrap();
        let single = p.len() == 1;
        if !single && gs.contains(&p[0]) {
            // `S.T`: what the type `S` gives for the parameter `T` of its interface.
            return T::Gen(name(&p.join(".")));
        }
        let mut d = if single {
            match self.plain_name(n, &a, x.l, m, gs, own) {
                Ok(t) => return t,
                Err(d) => d,
            }
        } else {
            match self.in_module(&p, m) {
                Ok(t) => return t,
                Err(d) => d,
            }
        };
        if single && self.hold.contains(n) && d.is_none_or(|d| matches!(d, Named::M(_))) {
            return T::Const(n);
        }
        if let Some(Named::M(x)) = d {
            d = self.core_d(n).or_else(|| self.m(x).d.get(n).copied()).map(Named::D);
        }
        let Some(Named::D(i)) = d else {
            self.err(x.l, "name-unknown", format!("type {}", p.join(".")));
            return T::Any;
        };
        let d = self.d(i);
        let named = d.m != m || self.facing && matches!(d.kind, "record" | "union" | "layout");
        let hidden = if d.m != m {
            !self.visible_to(&d, m)
        } else if self.facing {
            !(d.public && !d.folder_pub)
        } else {
            false
        };
        if !single && named && hidden && d.kind != "role" {
            self.err(x.l, "access-private", format!("type {}", p.join(".")));
        }
        match d.kind {
            "type" => match d.node.one("type") {
                Some(t) => {
                    let t = self.typ(t, d.m, &d.gen_names(), None);
                    let b = d.gen_names().into_iter().zip(a).collect();
                    self.subst(&t, &b)
                }
                None => n_of(d.name, a, Some(i)),
            },
            "declare" | "static" | "const" | "fn" => constant(&p.join(".")),
            _ => {
                if a.len() > d.gens.len() && !matches!(d.name, "ticket" | "NotStarted") {
                    self.err(x.l, "argument-mismatch", format!("{} takes {} arguments", d.name, d.gens.len()));
                }
                if !a.is_empty() || d.gens.len() == 1 {
                    for g in d.gen_names().into_iter().skip(a.len()) {
                        let Some(t) = self.default_of(&d, g) else { break };
                        a.push(t);
                    }
                }
                n_of(d.name, a, Some(i))
            }
        }
    }
    /// A name without a path: the type it is, or the declaration it leads to.
    fn plain_name(
        &mut self, n: Name, a: &[T], l: usize, m: Mi, gs: &[Name], own: Option<&T>,
    ) -> Result<T, Option<Named>> {
        if gs.contains(&n) {
            return Ok(T::Gen(n));
        }
        if n == "Self" {
            return Ok(own.cloned().unwrap_or(u("Self")));
        }
        if is_primitive(n) || n == "guest" && a.is_empty() {
            return Ok(u(n));
        }
        if n == "vec" && a.first().is_some_and(|x| x.n() == "secret") {
            self.err(l, "type-mismatch", "a vector of labelled lanes");
        }
        if matches!(n, "vec" | "mask" | "le" | "be" | "inverted") {
            return Ok(n_of(n, a.to_vec(), None));
        }
        let own_d = self.m(m).d.get(n).copied();
        if own_d.is_none() && n == "integer" {
            return Ok(T::Int);
        }
        if own_d.is_none() && is_class(n) {
            return Ok(match n {
                "result_of" | "received" | "bits_of" | "texel" => n_of(n, a.to_vec(), None),
                _ => T::Any,
            });
        }
        let from_core = matches!(n, "space" | "pages" | "resources").then(|| self.core_d(n)).flatten();
        let d = own_d.or(from_core).map(Named::D).or_else(|| self.find(m, n));
        if matches!(d, Some(Named::M(_))) && self.hold.contains(n) {
            return Ok(T::Const(n));
        }
        Err(d)
    }
    fn in_module(&mut self, p: &[Name], m: Mi) -> Result<T, Option<Named>> {
        let std = self.m(m).is_language().then(|| self.module_named(&format!("gabbro.{}", p[0]))).flatten();
        match std.map(Named::M).or_else(|| self.find(m, p[0])) {
            Some(Named::M(x)) => match self.m(x).d.get(p[1]) {
                Some(d) => Err(Some(Named::D(*d))),
                None if is_class(p[1]) => Ok(T::Any),
                None => Err(None),
            },
            Some(Named::D(_)) => Ok(constant(&p.join("."))),
            None => Err(None),
        }
    }
    /// An argument in brackets: a type, or a constant.
    pub fn argument(&mut self, z: &Np, m: Mi, gs: &[Name], own: Option<&T>) -> T {
        match &z.c[0] {
            X::N(t) if t.n == "type" => {
                if let Some(nt) = t.c[0].node().filter(|x| x.n == "name_type" && t.c.len() == 1) {
                    let p = name(&nt.c[0].text());
                    let d = self.m(m).d.get(p).map(|d| self.d(*d).kind);
                    let is_type = matches!(d, Some("record" | "layout" | "union" | "type"));
                    if is_constant_name(p) && !gs.contains(&p) && !is_type {
                        return T::Const(self.value_of(Some(m), p));
                    }
                    if super::first_part(p) == "pages" && nt.c.len() == 1 {
                        return self.core_t("pages", vec![]);
                    }
                }
                self.typ(t, m, gs, own)
            }
            X::N(t) if t.n == "function_literal" => self.literal(t),
            X::N(t) if t.n == "literal" => T::Const(self.value_of(Some(m), &t.text())),
            X::T(t) if t.t == "." => {
                let bare = z.c[1].s();
                // A level this module declares is named with its module, so a level of the
                // same name in another module stays another level.
                if self.is_level_decl(m, bare) {
                    constant(&format!("{}.{}", self.m(m).name, bare))
                } else {
                    constant(&format!(".{bare}"))
                }
            }
            _ => constant(&z.text()),
        }
    }
    pub fn subst(&self, t: &T, b: &Bound) -> T {
        if b.is_empty() {
            return t.clone();
        }
        let length = |n: Name| {
            let n = b.get(n).map_or(n, |x| name(&x.to_string()));
            self.constant_of(n, b)
        };
        match t {
            T::Gen(n) => b.get(n).cloned().unwrap_or_else(|| t.clone()),
            T::N("Self", ..) if b.contains_key("Self") => b["Self"].clone(),
            T::N(n, a, d, Some(x)) => {
                let mut bound = b.clone();
                bound.extend(x.bound.iter().map(|(k, v)| (*k, self.subst(v, b))));
                let extra = Extra { range: x.range.clone(), bound, fields: x.fields.clone() };
                T::N(n, a.clone(), *d, Some(Arc::new(extra)))
            }
            T::N("own", a, d, None) => n_of("own", a.iter().map(|x| self.subst(x, b)).collect(), *d),
            T::N("texel", a, ..) => texel(self.subst(&a[0], b)),
            T::N("bits_of", a, ..) => {
                let x = self.subst(&a[0], b).to_string().parse::<u32>();
                match [8, 16, 32, 64, 128].iter().find(|w| x.as_ref().is_ok_and(|x| *w >= x)) {
                    Some(w) => u(name(&format!("u{w}"))),
                    None => t.clone(),
                }
            }
            T::Array(n, x) => array(length(n), self.subst(x, b)),
            T::Const(n) => b.get(n).cloned().unwrap_or_else(|| T::Const(self.constant_of(n, b))),
            _ => t.map(&mut |x| self.subst(x, b)),
        }
    }
    /// `A.TAG` with A bound to a type: the constant of its implementation.
    fn constant_of(&self, n: Name, b: &Bound) -> Name {
        let Some((head, c)) = n.split_once('.').filter(|(h, c)| !h.is_empty() && !c.contains('.')) else {
            return n;
        };
        let ht = b.get(&name(head)).cloned().or_else(|| {
            b.values().find_map(|v| {
                let d = v.decl()?;
                let pos = self.d(d).gens.iter().position(|g| &*g.0 == head)?;
                v.args().get(pos).cloned()
            })
        });
        let Some(ht) = ht else { return n };
        let key = self.owner_key(&ht);
        if let Some(v) = self.constants.get(&(key, name(c))).copied().filter(|v| !v.is_empty()) {
            return v;
        }
        // `A.KEY + 8` with `A` bound here: put the constant's value in and
        // keep the rest of the length text for `len_value` to count.
        let tail: String = c.chars().take_while(|ch| ch.is_ascii_alphanumeric() || *ch == '_').collect();
        if tail.is_empty() {
            return n;
        }
        match self.constants.get(&(key, name(&tail))).copied().filter(|v| !v.is_empty()) {
            Some(v) => name(&n.replacen(&format!("{head}.{tail}"), &v, 1)),
            None => n,
        }
    }
    /// The types of all members of a record, a layout or a union.
    pub fn fields(&mut self, i: Di) -> Arc<Fields> {
        if let Some(f) = &self.known(i).fields {
            return f.clone();
        }
        let d = self.d(i);
        let members = d.node.all(&["member"]).filter_map(|q| q.names().first().copied());
        let hold = ["self"].into_iter().chain(members).collect();
        let before = std::mem::replace(&mut self.hold, hold);
        let gs = d.gen_names();
        let mut r = vec![];
        let kinds: &[&str] = match d.kind {
            "record" => &["member"],
            "layout" => &["place", "role"],
            _ => &[],
        };
        for me in d.node.all(kinds) {
            if let Some(t) = me.one("type") {
                r.push((me.names()[0], self.typ(t, d.m, &gs, None)));
            }
        }
        if d.kind == "union" {
            for (case, parts) in self.cases(i) {
                r.extend(parts.into_iter().map(|(n, t)| (super::joined(case, n), t)));
            }
        }
        self.hold = before;
        let r = Arc::new(r);
        self.k(i).fields = Some(r.clone());
        r
    }
    pub fn cases(&mut self, i: Di) -> Vec<(Name, Fields)> {
        if let Some(c) = self.synth_cases.get(&i) {
            return c.clone();
        }
        let d = self.d(i);
        let gs = d.gen_names();
        let mut all = vec![];
        for ca in d.node.all(&["case"]) {
            let mut f = vec![];
            for y in ca.all(&["type"]) {
                f.push(("", self.typ(y, d.m, &gs, None)));
            }
            for p in ca.all(&["field"]) {
                f.push((p.c[0].s(), self.typ(p.the("type"), d.m, &gs, None)));
            }
            all.push((ca.c[0].s(), f));
        }
        all
    }
    /// Is this a union whose cases have no parts, so that `as` gives the code of one, or its place among them?
    pub fn only_names(&mut self, t: &T) -> bool {
        let Some(i) = t.decl().filter(|i| self.d(*i).kind == "union") else { return false };
        self.cases(i).iter().all(|c| c.1.is_empty())
    }
    /// The code of each case that has one, its place among them otherwise.
    pub fn codes_of(&self, i: Di) -> Vec<i128> {
        let code = |c: &Np| {
            let e = c.one("expr")?.text();
            let n = number_literal(e.trim_start_matches('-'))?;
            Some(if e.starts_with('-') { -n } else { n })
        };
        self.d(i).node.all(&["case"]).enumerate().map(|(n, c)| code(c).unwrap_or(n as i128)).collect()
    }
    /// The type of the codes of a union that has them, and whether every value of it is the code of a case.
    pub fn codes(&self, t: &T) -> Option<(T, bool)> {
        let d = self.d(t.decl()?);
        let ty = Some(&d).filter(|d| d.kind == "union")?.node.one("type")?;
        let word = ty.text();
        let codes = d.node.all(&["case"]).filter(|c| c.one("expr").is_some()).count() as u64;
        let bits = word.trim_start_matches(['u', 'i']).parse::<u32>().unwrap_or(64);
        let open = d.node.all(&["case"]).any(|c| c.one("expr").is_none());
        Some((T::N(crate::base::name::name(&word), vec![].into(), None, None), open || bits < 64 && codes == 1 << bits))
    }
    /// The codes of a union: each case has one, no two the same, and at most one case takes all others.
    pub fn check_codes(&mut self, i: Di) {
        let d = self.d(i);
        let ty = d.node.one("type").map(|t| t.text());
        let (mut seen, mut open) = (vec![], 0);
        for c in d.node.all(&["case"]) {
            let code = c.one("expr").map(|e| e.text());
            let bad = match (&ty, &code) {
                (None, Some(_)) => Some("a code in a union without a type for them".to_string()),
                (Some(t), None) => {
                    open += 1;
                    (open > 1 || c.one("type").map(|x| x.text()).as_ref() != Some(t)).then(|| "a case without a code".to_string())
                }
                (Some(t), Some(e)) => {
                    let n = number_literal(e.trim_start_matches('-')).map(|n| if e.starts_with('-') { -(n as i128) } else { n as i128 });
                    let w = t[1..].parse::<u32>().unwrap_or(64);
                    let (lo, hi) = if t.starts_with('i') { (-(1i128 << (w - 1)), 1i128 << (w - 1)) } else { (0, 1i128 << w.min(126)) };
                    let twice = seen.contains(e);
                    seen.push(e.clone());
                    if twice {
                        Some(format!("{e} twice"))
                    } else {
                        n.filter(|n| *n < lo || *n >= hi).map(|n| format!("{n} is no {t}"))
                    }
                }
                _ => None,
            };
            if let Some(text) = bad {
                self.err(c.l, "case-code", format!("{}.{}: {text}", d.name, c.c[0].s()));
            }
        }
    }
    pub fn case(&mut self, i: Di, n: &str) -> Option<Fields> {
        self.cases(i).into_iter().find(|c| c.0 == n).map(|c| c.1)
    }
    /// The arguments of a type by the names of its parameters.
    pub fn bound_of(&self, t: &T) -> Bound {
        match t.decl() {
            Some(d) => self.d(d).gens.iter().map(|g| g.0).zip(t.args().iter().cloned()).collect(),
            None => Bound::new(),
        }
    }
    /// The members of a named type with its arguments put in.
    pub fn members(&mut self, t: &T) -> Fields {
        let Some(d) = t.decl() else { return vec![] };
        let b = self.bound_of(t);
        self.fields(d).iter().map(|(n, x)| (*n, self.subst(x, &b))).collect()
    }
    pub fn signature(&mut self, i: Di) -> Arc<Sig> {
        if let Some(s) = &self.known(i).sig {
            return s.clone();
        }
        let d = self.d(i);
        let before = std::mem::replace(&mut self.at, (d.at.0, d.at.1));
        let mut gs = d.gen_names();
        if let Some(i) = d.interface {
            gs.extend(self.d(i).gen_names());
        }
        let own = self.owner_type(&d);
        let hold = std::mem::replace(&mut self.hold, d.params.iter().map(|p| p.0).collect());
        let params: Vec<(Name, T)> = d.params.iter().map(|(n, t)| (*n, self.typ(t, d.m, &gs, Some(&own)))).collect();
        let result = d.result.as_ref().map_or(unit(), |r| self.result_type(r, &d, &gs, &own));
        let error = d.error.as_ref().map_or(T::Nil, |e| self.typ(e, d.m, &gs, Some(&own)));
        if d.result.is_some() && result.is_unit() {
            self.err(d.node.l, "value-unused", format!("{} spells out that it gives nothing back", d.name));
        }
        // No `&out` parameter has a type that holds something linear (10.1).
        for (n, t) in &params {
            if t.mode() == Some("out") && self.linear(&t.deref()) {
                self.err(d.node.l, "value-leaked", format!("{n}: {t} holds linear values"));
            }
        }
        self.at = before;
        self.hold = hold;
        let s = Arc::new(Sig { params, result, error });
        self.k(i).sig = Some(s.clone());
        s
    }
    fn result_type(&mut self, r: &Np, d: &Decl, gs: &[Name], own: &T) -> T {
        if let Some(t) = r.one("type") {
            return self.typ(t, d.m, gs, Some(own));
        }
        let parts = r.all(&["field"]);
        let parts = parts.map(|p| (p.c[0].s(), self.typ(p.the("type"), d.m, gs, Some(own)))).collect();
        T::Tuple(Arc::new(parts))
    }
    /// The function that a function type describes.
    pub fn function_of(&mut self, i: Di) -> Di {
        let d = self.d(i);
        let mut f = self.blank_decl("fn", d.m, d.name, &d.node);
        super::load::read_signature(&mut f, d.node.the("fn_type").the("signature"));
        (f.gens, f.at, f.public) = (d.gens.clone(), d.at, d.public);
        self.add_decl(f)
    }
    pub fn is_function_type(&self, i: Di) -> bool {
        let d = self.d(i);
        d.kind == "type" && d.node.one("fn_type").is_some()
    }
    /// The function type a named type stands for.
    pub fn function_type(&self, t: &T) -> Option<Di> {
        t.decl().filter(|d| self.is_function_type(*d))
    }
}

/// The value of one pixel of a format.
fn texel(format: T) -> T {
    let x = format.to_string();
    if !x.starts_with('.') {
        return n_of("texel", vec![format], None);
    }
    let one = u(if x.contains("_uint") {
        "u32"
    } else if x.contains("_int") {
        "i32"
    } else {
        "f32"
    });
    let channels = rx(r"^\.(rgba|bgra|rgb|rg|r|d)\d").cap(&x).map_or(4, |m| match m.g(1) {
        "r" | "d" => 1,
        "rg" => 2,
        _ => 4,
    });
    if channels == 1 {
        return one;
    }
    n_of("vec", vec![one, constant(&channels.to_string())], None)
}

/// The text without spaces and without the `_` inside its numbers; those of its names stay.
/// The text of a length expression that did not fold: its arithmetic, so an
/// instance can evaluate it (`N * 2`, `FULL + 1`, `size_of::[T]()`), instead
/// of the kind of its root node.
pub fn len_text(e: &Ep) -> String {
    match &e.k {
        K::Lit(_, n) | K::Id(n) => n.to_string(),
        K::Dot(n) => format!(".{n}"),
        K::Bin(op, l, r) => format!("({} {op} {})", len_text(l), len_text(r)),
        K::Un(op, a) => format!("{op}{}", len_text(a)),
        K::Fld(a, n) => format!("{}.{}", len_text(a), n),
        K::Gen(a, args) => format!("{}::[{}]", len_text(a), args.iter().map(|a| a.text()).collect::<Vec<_>>().join(",")),
        K::Call(f, _) => format!("{}()", len_text(f)),
        K::Try(a) | K::As(a, _) => len_text(a),
        _ => e.kind().to_string(),
    }
}

fn without_gaps(t: &str) -> String {
    let (mut out, mut number, mut word) = (String::new(), false, false);
    for c in t.chars().filter(|c| *c != ' ') {
        let inside = c.is_alphanumeric() || c == '_';
        if inside && !word {
            number = c.is_ascii_digit();
        }
        word = inside;
        if !(c == '_' && number) {
            out.push(c);
        }
    }
    out
}

/// The constant value of a character or a number; what is too large for the type stays as large as possible.
pub fn number_literal(t: &str) -> Option<i128> {
    let b = t.as_bytes();
    if b.first() == Some(&b'\'') {
        return (b.len() == 3).then(|| b[1] as i128);
    }
    let t = t.replace(['_', ' '], "");
    let v = match (t.strip_prefix("0x"), t.strip_prefix("0b")) {
        (Some(h), _) => u128::from_str_radix(h, 16),
        (_, Some(b)) => u128::from_str_radix(b, 2),
        _ => t.parse(),
    };
    v.ok().map(|v| v.min(i128::MAX as u128) as i128)
}

/// The value of an expression of number literals.
pub fn literal_value(e: &Ep) -> Option<i128> {
    match &e.k {
        K::Lit("INT", t) => number_literal(t),
        K::Un("-", a) => Some(literal_value(a)?.saturating_neg()),
        K::Bin(op @ ("+" | "-" | "*" | "<<"), a, b) => {
            let (x, y) = (literal_value(a)?, literal_value(b)?);
            Some(match *op {
                "+" => x.saturating_add(y),
                "-" => x.saturating_sub(y),
                "*" => x.saturating_mul(y),
                _ => (0..y.min(300)).fold(x, |x, _| x.saturating_mul(2)),
            })
        }
        _ => None,
    }
}

pub fn expr_of(d: &Decl) -> Option<Ep> {
    d.node.one("expr").map(expr)
}
