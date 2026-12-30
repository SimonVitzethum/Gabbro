//! LLVM type rendering and named-type registration.
use std::sync::Arc;
use super::types::Bind;
use super::cx::*;
use super::types::*;
use crate::vc::prog::*;

impl Cx {
    /// The LLVM type of a Gabbro type. Aggregates are referenced by pointer elsewhere.
    pub fn llty(&mut self, t: &Ty) -> R<String> {
        let t = plain(t);
        Ok(match &*t {
            Tk::Any | Tk::Lit => "i64".into(),
            Tk::G(n) => {
                return Err(notr(&format!("generic type {n}"), 0));
            }
            Tk::C(s) => {
                // The bare `function` and a closure literal's instance type
                // (`literal_7_0`, which may capture) are the pair; a declared
                // fn type standing by its fn name is one code pointer.
                if &**s == "function" || s.starts_with("literal_") {
                    "{ ptr, ptr }".into()
                } else if self.p.decls_all().iter().any(|d| &*d.name == &**s && &*d.kind == "fn") {
                    // A declared fn type by name: one code pointer (point 3).
                    "ptr".into()
                } else {
                    "i64".into()
                }
            }
            Tk::R(_, x) => {
                if is_slice_like(x) {
                    "%gab.slice".into()
                } else {
                    "ptr".into()
                }
            }
            Tk::S(_) => "%gab.slice".into(),
            Tk::D(_) => "{ ptr, ptr }".into(),
            Tk::A(n, x) => {
                let len = array_len(&self.p, n).ok_or_else(|| notr(&format!("array length {n}"), 0))?;
                format!("[{} x {}]", len, self.llty(x)?)
            }
            Tk::Tup(v) => {
                if v.is_empty() {
                    "{ i8 }".into()
                } else {
                    let parts: Vec<String> = v.iter().map(|x| self.llty(&x.1)).collect::<R<Vec<_>>>()?;
                    format!("{{ {} }}", parts.join(", "))
                }
            }
            Tk::X(k, s) => match &**k {
                "fn" => "ptr".into(),
                "ctor" | "mod" | "type" | "plat" | "case" => {
                    let _ = s;
                    "ptr".into()
                }
                _ => return Err(notr(&format!("type {k} {s}"), 0)),
            },
            Tk::N(n, a, d, _) => {
                if is_int(n) {
                    format!("i{}", width(n))
                } else if &**n == "bool" {
                    "i1".into()
                } else if matches!(&**n, "unit" | "never") {
                    "i8".into()
                } else if &**n == "f32" {
                    "float".into()
                } else if &**n == "f64" {
                    "double".into()
                } else if &**n == "f16" {
                    "half".into()
                } else if &**n == "bf16" {
                    "bfloat".into()
                } else if matches!(&**n, "secret" | "le" | "be" | "inverted" | "smooth" | "flat" | "exposed" | "register" | "flushed" | "cleared" | "platform")
                    && !a.is_empty()
                {
                    self.llty(&a[0])?
                } else if matches!(&**n, "own" | "lent" | "common") && !a.is_empty() && held(&t).map_or(false, |(inner, fat)| fat && ntype(&plain(&inner)) == "unwritten") {
                    "{ ptr, i64, i64 }".into()
                } else if &**n == "device_part" {
                    "{ i64, i64 }".into()
                } else if &**n == "device_address" {
                    "i64".into()
                } else if &**n == "pages" || matches!(&**n, "own" | "lent" | "common") && !a.is_empty() && held(&t).map_or(false, |(_, fat)| fat) {
                    "%gab.slice".into()
                } else if &**n == "unwritten" {
                    "{ ptr, i64, i64 }".into()
                } else if matches!(&**n, "own" | "lent" | "common" | "started" | "task" | "job_scope" | "copying"
                    | "queue" | "ticket" | "moving" | "session" | "link" | "channel" | "handle" | "slot" | "published" | "writer"
                    | "retired" | "reader" | "cursor" | "per_context" | "per_cpu" | "chain" | "linked" | "window" | "space"
                    | "memory" | "party" | "level" | "key" | "sealer" | "Sealer" | "Opener" | "session_secret" | "chain" | "linked" | "device" | "register_file" | "code" | "fiber" | "execution" | "cpu"
                    | "interrupt" | "timer" | "power" | "counter" | "debug" | "trace" | "firmware" | "bus" | "attest" | "protected")
                {
                    "{ ptr }".into()
                } else if &**n == "atomic" && !a.is_empty() {
                    // A 16-byte element travels as the i128 word its atomic
                    // accesses use: i128 carries the 16-byte alignment those
                    // accesses need, in globals, allocas and record fields
                    // alike (the PTX backend keeps the element's own type).
                    if !self.is_ptx() && size_align(&self.p, &a[0], 0).map(|x| x.0) == Some(16) {
                        "i128".into()
                    } else {
                        format!("{{ {} }}", self.llty(&a[0])?)
                    }
                } else if lock_kind(&t).is_some() && !a.is_empty() {
                    format!("{{ i32, {} }}", self.llty(&a[0])?)
                } else if &**n == "deadline" || &**n == "Instant" {
                    "i64".into()
                } else if &**n == "group_memory" && a.len() >= 2 {
                    let len = const_of(&self.p, &show(&a[1])).ok_or_else(|| notr("group memory length", 0))?;
                    format!("[{} x {}]", len, self.llty(&a[0])?)
                } else if &**n == "vec" && a.len() >= 2 {
                    let len = const_of(&self.p, &show(&a[1])).ok_or_else(|| notr("vec length", 0))?;
                    format!("<{} x {}>", len, self.llty(&a[0])?)
                } else if &**n == "appender" {
                    "{ ptr, ptr, i64, i64 }".into()
                } else if matches!(&**n, "lane_id" | "group_id" | "grid_id" | "subgroup_id") {
                    "{ i64, i64, i64, i64, i64, i64, i64, i64 }".into()
                } else if &**n == "view" {
                    let r = if a.len() >= 2 { const_of(&self.p, &show(&a[1])).unwrap_or(0) } else { 0 };
                    format!("{{ ptr, [{} x i64], [{} x i64] }}", r, r)
                } else if &**n == "tile" {
                    if a.len() >= 3 {
                        let rows = const_of(&self.p, &show(&a[1])).ok_or_else(|| notr("tile rows", 0))?;
                        let cols = const_of(&self.p, &show(&a[2])).ok_or_else(|| notr("tile columns", 0))?;
                        format!("[{} x [{} x {}]]", rows, cols, self.llty(&a[0])?)
                    } else {
                        return Err(notr("tile type", 0));
                    }
                } else if &**n == "offsets" {
                    "{ ptr, i64 }".into()
                } else if &**n == "function" {
                    "{ ptr, ptr }".into()
                } else if &**n == "rank" {
                    "{ i64, i64 }".into()
                } else if &**n == "drain" {
                    "%gab.slice".into()
                } else if &**n == "passes" {
                    "{ ptr, i64, i64, i64 }".into()
                } else if &**n == "arena" {
                    "{ ptr }".into()
                } else if &**n == "item" {
                    "i64".into()
                } else if &**n == "function" {
                    "{ ptr, ptr }".into()
                } else if &**n == "rank" {
                    "i64".into()
                } else if &**n == "arguments" {
                    "%gab.slice".into()
                } else if &**n == "view" || &**n == "tile" || &**n == "matrix" || &**n == "texture" || &**n == "clip_position" {
                    return Err(notr(&format!("type {n}"), 0));
                } else if let Some(di) = d {
                    self.named_type(*di, &t)?
                } else if matches!(&**n, "f8" | "f8_wide" | "internal" | "float8") {
                    return Err(notr(&format!("type {n}"), 0));
                } else if a.is_empty() && (n.chars().next().is_some_and(|c| c.is_lowercase())) {
                    // An opaque lowercase type of the core that no rule above names.
                    "{ ptr }".into()
                } else {
                    return Err(notr(&format!("type {n}"), 0));
                }
            }
        })
    }

    /// The stated offsets of a layout's fields; a layout
    /// without stated places packs its fields in order.
    pub fn layout_offsets(&self, di: usize) -> Vec<u64> {
        let decl = &self.p.d(di);
        let found: Vec<Option<u64>> =
            (0..decl.fields.len()).map(|i| decl.places.get(i).copied().flatten().map(|v| v as u64)).collect();
        if found.iter().all(|v| v.is_none()) {
            let mut off = 0u64;
            let mut out = Vec::new();
            for (_, f) in &decl.fields {
                out.push(off);
                let (sz, al) = size_align(&self.p, f, 0).unwrap_or((8, 8));
                off = (off + sz + al - 1) / al * al;
            }
            return out;
        }
        let mut out = Vec::new();
        let mut cur = 0u64;
        for (i, v) in found.iter().enumerate() {
            let off = v.unwrap_or(cur);
            out.push(off);
            let f = &decl.fields[i].1;
            let (sz, _) = size_align(&self.p, f, 0).unwrap_or((8, 8));
            cur = off + sz;
        }
        out
    }

    /// The index of a layout field in its emitted struct, counting the
    /// padding fields the stated places insert.
    pub fn layout_index(&self, di: usize, field_idx: usize) -> usize {
        let offsets = self.layout_offsets(di);
        let decl = &self.p.d(di);
        let args: Vec<Ty> = vec![];
        let mut idx = field_idx;
        let mut cur = 0u64;
        for i in 0..=field_idx {
            let off = offsets.get(i).copied().unwrap_or(cur);
            if off > cur {
                idx += 1;
            }
            let f = subst_field(&self.p, di, &decl.fields[i].1, &args);
            let (sz, _) = size_align(&self.p, &f, 0).unwrap_or((8, 8));
            cur = off + sz;
        }
        idx
    }

    fn named_type(&mut self, di: usize, t: &Ty) -> R<String> {
        let key = show(&plain(t));
        if let Some(n) = self.typedef_seen.get(&key) {
            return Ok(n.clone());
        }
        let name = format!("%gab_t{}", mangle(&key));
        // Reserve first so recursive references terminate; the definition is filled below (LLVM
        // assemblies allow a named type to be defined after a use in the same module only when
        // the definition precedes functions, which the assembly order guarantees).
        // Reserve only on success below; a failed definition must not poison later calls.
        let decl = self.p.d(di).clone_decl();
        let plain_t = plain(t);
        let args = targs(&plain_t);
        // A bodyless fn declaration is a function type: it travels as the
        // single code pointer (no captures, SYNTAX 7.5; speed10 point 3).
        if &*decl.kind == "fn" && self.p.d(di).body.is_none() && self.p.d(di).sig.is_some() {
            return Ok("ptr".into());
        }
        // A function type alias (`type Step = fn(x: u32) -> u32`) carries its
        // signature on a bodyless fn declaration of the same name: it travels
        // as the single code pointer, not as an empty record (point 3).
        if &*decl.kind == "type" && decl.fields.is_empty() {
            let has_stub = self.p.decls_all().iter().any(|d| &*d.kind == "fn" && &*d.name == decl.name.as_str() && d.m == self.p.d(di).m && d.sig.is_some());
            if has_stub && self.p.d(di).gens.is_empty() {
                return Ok("ptr".into());
            }
            // A parameterized fn-type alias (a generic bound such as `Turn`)
            // stands for the closure's own {ptr, ptr} pair, as before point 3.
            if has_stub {
                return Ok("{ ptr, ptr }".into());
            }
        }
        // The optional of a held value stands as the held value itself
        // (null is `.none`); see `nullable_optional`.
        if &*decl.kind == "union" && &*decl.name == "optional" && args.first().is_some_and(|x| held(x).is_some()) {
            let inner = args[0].clone();
            return self.llty(&inner);
        }
        // A type alias stands for its type: `type Step = fn(x: u32) -> u32`
        // is the function type, not an empty record of its own.
        if &*decl.kind == "type" {
            if let Some(inner) = &self.p.d(di).ty {
                let inner = subst_field(&self.p, di, inner, args);
                return self.llty(&inner);
            }
        }
        let def = if &*decl.kind == "layout" {
            // A layout fixes every byte: its storage is a byte array of its stated size,
            // fields addressed by their offsets (see field_place_of_value).
            match layout_byte_size(&self.p, t) {
                Some(sz) => format!("[{sz} x i8]"),
                None => {
                    let mut parts = vec![];
                    for (_, f) in &decl.fields {
                        let f = subst_field(&self.p, di, f, args);
                        parts.push(self.llty(&f)?);
                    }
                    format!("{{ {} }}", parts.join(", "))
                }
            }
        } else if &*decl.kind == "union" {
            let mut cases: Vec<Vec<String>> = vec![];
            let mut structs: Vec<(u64, u64, String)> = vec![];
            for (_, fs) in &decl.cases {
                let mut tys = vec![];
                let mut raw: Vec<Ty> = vec![];
                for (_, f) in fs {
                    let f = subst_field(&self.p, di, f, args);
                    raw.push(f.clone());
                    tys.push(self.llty(&f)?);
                }
                let payload = if tys.is_empty() { "i8".into() } else { format!("{{ {} }}", tys.join(", ")) };
                let (s, al) = size_align(&self.p, &Arc::new(Tk::Tup(raw.iter().map(|x| ("".into(), x.clone())).collect())), 0)
                    .ok_or_else(|| notr("union case size", 0))?;
                cases.push(vec![payload.clone()]);
                structs.push((s, al, payload));
            }
            let (maxs, maxa, _) = structs.iter().fold((0, 1, String::new()), |b, x| {
                (b.0.max(x.0), b.1.max(x.1), b.2.clone())
            });
            // The payload: the widest-aligned case, padded to the largest case. Its alignment
            // gives the payload its place after the tag.
            let (_, _, wide) = structs.iter().filter(|x| x.1 == maxa).fold((0, 0, String::new()), |b, x| {
                if x.0 > b.0 || b.2.is_empty() { (x.0, x.1, x.2.clone()) } else { b }
            });
            let wide_size = structs.iter().filter(|x| x.2 == wide).map(|x| x.0).next().unwrap_or(0);
            if std::env::var("GAB_DEBUG").is_ok() {
                eprintln!("union {name} structs={structs:?} maxs={maxs} maxa={maxa} wide={wide:?} wide_size={wide_size}");
            }
            let payload = if maxs > wide_size {
                format!("{{ {}, [{} x i8] }}", wide, maxs - wide_size)
            } else {
                wide
            };
            let payload = copied_whole(&payload, &structs, maxs, maxa, &self.typedefs);
            let _ = cases;
            format!("{{ i32, {} }}", payload)
        } else if decl.fields.is_empty() {
            "{ i8 }".into()
        } else if &*decl.kind == "layout" {
            let offsets = self.layout_offsets(di);
            let mut parts: Vec<String> = vec![];
            let mut cur = 0u64;
            for (i, (_, f)) in decl.fields.iter().enumerate() {
                let f = subst_field(&self.p, di, f, args);
                let (sz, _) = size_align(&self.p, &f, 0).unwrap_or((8, 8));
                let off = offsets.get(i).copied().unwrap_or(cur);
                if off > cur {
                    parts.push(format!("[{} x i8]", off - cur));
                    cur = off;
                }
                parts.push(self.llty(&f)?);
                cur = off + sz;
            }
            if let Some((total, _)) = size_align(&self.p, &plain(t), 0) {
                if total > cur {
                    parts.push(format!("[{} x i8]", total - cur));
                }
            }
            // Packed: a layout's fields and padding sit at their stated
            // places, with no alignment the fields would not otherwise have.
            format!("<{{ {} }}>", parts.join(", "))
        } else {
            let mut parts = vec![];
            for (_, f) in &decl.fields {
                let f = subst_field(&self.p, di, f, args);
                parts.push(self.llty(&f)?);
            }
            // What `@align` asks for beyond the fields stands behind them.
            if super::types::stated_align(&decl.attrs) > 1 && !decl.fields.is_empty() {
                let (mut end, mut most) = (0u64, 1u64);
                for (_, f) in &decl.fields {
                    let (s, a) = size_align(&self.p, &subst_field(&self.p, di, f, args), 0).unwrap_or((8, 8));
                    (end, most) = (super::types::align_up(end, a) + s, most.max(a));
                }
                let all = size_align(&self.p, &plain(t), 0).map_or(0, |x| x.0);
                if all > super::types::align_up(end, most) { parts.push(format!("[{} x i8]", all - end)); }
            }
            format!("{{ {} }}", parts.join(", "))
        };
        self.typedef_seen.insert(key.clone(), name.clone());
        self.typedefs.push(format!("{name} = type {def}"));
        Ok(name)
    }

}

impl super::cx::FnCtx<'_> {
    /// A fresh zeroed alloca (or shared alloca in a kernel) holding a value of this type.
    pub fn alloca(&mut self, t: &Ty, shared: bool) -> R<String> {
        self.alloca_z(t, shared, true)
    }

    /// A fresh alloca whose bytes are not written: the caller fills every
    /// byte it will read (an `uninit` let, a constructor writing into its
    /// target place). No heap fallback at any size: a large local takes
    /// its place once, hoisted in the frame, and the entry's stack is
    /// made that large (SYNTAX counts the value as stack depth).
    pub fn alloca_uninit(&mut self, t: &Ty, shared: bool) -> R<String> {
        self.alloca_z(t, shared, false)
    }

    fn alloca_z(&mut self, t: &Ty, shared: bool, zero: bool) -> R<String> {
        let lt = self.cx.llty(t)?;
        // Plant wide-slot: a later wide temporary takes the place of an
        // earlier one of the same type, living or not (the removed
        // dead-slot reuse, entry keeping its old name). The wide fuzzer
        // reads the earlier local after the later one is built.
        if !shared && super::cx::gab_plant("wide-slot") {
            if let Some((size, _)) = size_align(&self.cx.p, &plain(t), 0) {
                if size > 16 {
                    if let Some((_, p)) = self.plant_wide_slots.iter().find(|(l2, _)| l2 == &lt) {
                        return Ok(p.clone());
                    }
                }
            }
        }
        let r = self.fresh();
        if shared && self.cx.is_ptx() {
            self.emit(format!("{r} = alloca {lt}, addrspace(3)"));
        } else if !shared && !self.cx.is_ptx() {
            // Hoisted into the entry block when the function is finished; the
            // zeroing below stays at this place, so a temporary made in a loop
            // body is re-zeroed each pass but takes its stack once.
            self.entry_allocas.push(format!("{r} = alloca {lt}"));
        } else {
            // Hoisted into the entry block when the function is finished; the
            // zeroing below stays at this place, so a temporary made in a loop
            // body is re-zeroed each pass but takes its stack once.
            self.entry_allocas.push(format!("{r} = alloca {lt}"));
        }
        if !shared {
            if let Some((size, _)) = size_align(&self.cx.p, &plain(t), 0) {
                self.frame_bytes += size;
                if super::cx::gab_plant("wide-slot") && size > 16 {
                    self.plant_wide_slots.push((lt.clone(), r.clone()));
                }
                // Plant skip-zero: a temporary that must stand zeroed (an
                // optional's `.none`, a union's empty arm) keeps the bytes
                // of the previous pass over this hoisted slot. The wide
                // fuzzer alternates `.some`/`.none` in a loop over it.
                if zero && size > 0 && !super::cx::gab_plant("skip-zero") {
                    self.emit(format!("call void @llvm.memset.p0.i64(ptr {r}, i8 0, i64 {size}, i1 false)"));
                }
            }
        }
        Ok(r)
    }

    /// Copy the storage of `t` from `src` (a pointer) to `dst` (a pointer).
    pub fn copy_mem(&mut self, t: &Ty, dst: &str, src: &str) {
        if let Some((size, _)) = size_align(&self.cx.p, &plain(t), 0) {
            if size > 0 {
                if self.cx.opts.check {
                    // No check of the source: a whole-value copy is the
                    // emitter's own doing, and the copy writes every byte of
                    // the destination. Reads of single fields still check.
                    self.emit(format!("call void @gab_shadow_write(ptr {dst}, i64 {size})"));
                }
                self.emit(format!("call void @llvm.memcpy.p0.p0.i64(ptr {dst}, ptr {src}, i64 {size}, i1 false)"));
            }
        } else if std::env::var("GAB_DEBUG").is_ok() {
            eprintln!("copy_mem without a size for {}", show(&plain(t)));
        }
    }
}


/// A piece of a type in memory: its place, its size, whether it is an address, and whether some of its bits are not
/// copied with it.
struct Bit { at: u64, size: u64, address: bool, partial: bool }

/// The pieces of the LLVM type at the start of `s`, which lies at `at`; the result is what follows, its size and its
/// alignment.
fn pieces<'a>(s: &'a str, at: u64, defs: &[String], out: &mut Vec<Bit>) -> Option<(&'a str, u64, u64)> {
    let s = s.trim_start();
    let list = |mut s: &'a str, end: &str, packed: bool, out: &mut Vec<Bit>| {
        let (mut o, mut al) = (at, 1);
        loop {
            s = s.trim_start().trim_start_matches(',').trim_start();
            if let Some(rest) = s.strip_prefix(end) { return Some((rest, align_up(o, al) - at, al)); }
            let mut own = vec![];
            let (_, _, a) = pieces(s, 0, defs, &mut own)?;
            if !packed { o = align_up(o, a); al = al.max(a); }
            let (rest, n, _) = pieces(s, o, defs, out)?;
            o += n;
            s = rest;
        }
    };
    if let Some(rest) = s.strip_prefix("<{") { return list(rest, "}>", true, out); }
    if let Some(rest) = s.strip_prefix('{') { return list(rest, "}", false, out); }
    if s.starts_with('[') || s.starts_with('<') {
        let (n, mut rest) = s[1..].split_once(" x ")?;
        let (mut o, mut last) = (at, (0, 1));
        let start = rest;
        for _ in 0..n.trim().parse::<u64>().ok()? {
            let (r, size, al) = pieces(start, o, defs, out)?;
            o += size;
            last = (size, al);
            rest = r;
        }
        if o == at { let (r, _, al) = pieces(start, at, defs, &mut vec![])?; rest = r; last.1 = al; }
        let al = if s.starts_with('<') { (o - at).max(1).next_power_of_two() } else { last.1 };
        return Some((&rest.trim_start()[1..], o - at, al));
    }
    let end = s.find(|c: char| !(c.is_alphanumeric() || matches!(c, '%' | '_' | '.' | '"'))).unwrap_or(s.len());
    let (word, rest) = s.split_at(end);
    if word.starts_with('%') {
        let def = defs.iter().find_map(|d| d.strip_prefix(word)?.strip_prefix(" = type "))?;
        let (_, n, al) = pieces(def, at, defs, out)?;
        return Some((rest, n, al));
    }
    let (size, partial) = match word {
        "ptr" | "double" => (8, false),
        "float" => (4, false),
        "half" | "bfloat" => (2, false),
        _ => { let n = word.strip_prefix('i')?.parse::<u64>().ok()?; (n.div_ceil(8).next_power_of_two(), n % 8 != 0 || !n.is_power_of_two()) }
    };
    out.push(Bit { at, size, address: word == "ptr", partial });
    Some((rest, size, size))
}

/// A union is copied as a value of one type, and between the pieces of that type nothing is copied. So the case that
/// gives the type may have no gap where another case holds something; otherwise the payload is words, or addresses
/// where a case has one.
fn copied_whole(payload: &str, structs: &[(u64, u64, String)], size: u64, align: u64, defs: &[String]) -> String {
    let covers = |text: &str| {
        let mut own = vec![];
        pieces(text, 0, defs, &mut own)?;
        own.sort_by_key(|b| b.at);
        let mut end = 0;
        for b in &own { if b.partial || b.at != end { return Some(false); } end = b.at + b.size; }
        Some(end >= size)
    };
    let alone = structs.iter().filter(|x| x.2 != "i8").map(|x| &x.2).collect::<std::collections::BTreeSet<_>>().len() <= 1;
    if alone || covers(payload) != Some(false) { return payload.to_string(); }
    let unit = align.min(16);
    let mut address = vec![false; size.div_ceil(unit) as usize];
    for (_, _, text) in structs {
        let mut own = vec![];
        if pieces(text, 0, defs, &mut own).is_none() { return payload.to_string(); }
        for b in own { if b.address && unit == 8 { address[(b.at / unit) as usize] = true; } }
    }
    let units: Vec<String> = address.iter().map(|&a| if a { "ptr".into() } else { format!("i{}", 8 * unit) }).collect();
    format!("{{ {} }}", units.join(", "))
}
