//! `gab body-gen [root] [out]` and `gab body-agg [manifest]` (chk11 item 2):
//! body mutation for the checker, in the tool. For declarations of std and
//! examples/language whose header promises something (a `uses` clause, or
//! pub), change the BODY and keep the header: another static for a static,
//! another static for a lock receiver, another field for `self.<field>`,
//! another callee for a callee — and the place-swap also behind a local, a
//! record made for the mutant, an optional, an array, a loop variable and a
//! helper with `from`, each together with the swap. Writes mutant files,
//! the twin of each (the same text with the right place in it, shape kept)
//! and a manifest TSV for `gab header-run` (judge `base`; the twin path
//! stands in the last column). A pair counts only when the mutant is
//! refused and its twin accepted. `body-agg` reads the
//! runner verdicts from stdin; an accepted mutant is `covered` when the
//! header text already names the swapped-in place, else a finding.
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::Read as _;
use std::path::{Path, PathBuf};

/// Mask comments and strings byte for byte: every byte becomes a space,
/// so offsets in the masked text are offsets in the original.
fn mask(text: &str) -> String {
    let mut b: Vec<u8> = text.bytes().collect();
    let (mut i, n) = (0usize, b.len());
    while i < n {
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'/' {
            while i < n && b[i] != b'\n' {
                b[i] = b' ';
                i += 1;
            }
        } else if b[i] == b'"' {
            b[i] = b' ';
            i += 1;
            while i < n && b[i] != b'"' {
                if b[i] != b'\n' {
                    b[i] = b' ';
                }
                if b[i] == b'\\' && i + 1 < n {
                    i += 1;
                    if b[i] != b'\n' {
                        b[i] = b' ';
                    }
                }
                i += 1;
            }
            if i < n {
                b[i] = b' ';
                i += 1;
            }
        } else {
            i += 1;
        }
    }
    String::from_utf8(b).unwrap_or_default()
}

fn match_close(m: &[u8], open: usize, op: u8, cl: u8) -> usize {
    let mut d = 0i32;
    for i in open..m.len() {
        if m[i] == op {
            d += 1;
        } else if m[i] == cl {
            d -= 1;
            if d == 0 {
                return i;
            }
        }
    }
    m.len().saturating_sub(1)
}

struct Decl {
    name: String,
    header: String,
    body: String,
    bstart: usize,
    hstart: usize,
}

fn find_fns(text: &str, ms: &str) -> Vec<Decl> {
    let mut out = vec![];
    let bytes = ms.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if ms[i..].starts_with("fn ") || ms[i..].starts_with("fn\t") {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            if prev_ok {
                let name_start = i + 3;
                let mut j = name_start;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_' || bytes[j] == b'.') {
                    j += 1;
                }
                let full = &ms[name_start..j];
                if !full.is_empty() && full.chars().next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_') {
                    // header end: first { or ; at depth 0 of ()[]
                    let (mut par, mut brk, mut pos, mut kind) = (0i32, 0i32, j, ';');
                    while pos < bytes.len() {
                        match bytes[pos] {
                            b'(' => par += 1,
                            b')' => par -= 1,
                            b'[' => brk += 1,
                            b']' => brk -= 1,
                            b'{' if par == 0 && brk == 0 => {
                                kind = '{';
                                break;
                            }
                            b';' if par == 0 && brk == 0 => break,
                            _ => {}
                        }
                        pos += 1;
                    }
                    let mut hs = ms[..i].rfind('\n').map_or(0, |p| p + 1);
                    // extend over attribute lines above
                    loop {
                        if hs == 0 {
                            break;
                        }
                        let prev_end = hs - 1;
                        let prev_start = ms[..prev_end].rfind('\n').map_or(0, |p| p + 1);
                        let line = ms[prev_start..prev_end].trim();
                        if line.starts_with('@') || line == "pub" {
                            hs = prev_start;
                        } else {
                            break;
                        }
                    }
                    let (bstart, body) = if kind == '{' {
                        let close = match_close(bytes, pos, b'{', b'}');
                        (pos + 1, ms[pos + 1..close].to_string())
                    } else {
                        (pos, String::new())
                    };
                    out.push(Decl {
                        name: full.rsplit('.').next().unwrap_or(full).to_string(),
                        header: text[hs..pos].to_string(),
                        body,
                        bstart,
                        hstart: hs,
                    });
                    i = j;
                    continue;
                }
            }
        }
        i += 1;
    }
    out
}

fn word_occurrences(body: &str, word: &str, base: usize) -> Vec<(usize, usize)> {
    let b = body.as_bytes();
    let mut out = vec![];
    let mut from = 0usize;
    while let Some(rel) = body[from..].find(word) {
        let s = from + rel;
        let e = s + word.len();
        let before_ok = s == 0 || !(b[s - 1].is_ascii_alphanumeric() || b[s - 1] == b'_' || b[s - 1] == b'.');
        let after_ok = e >= b.len() || !(b[e].is_ascii_alphanumeric() || b[e] == b'_');
        if before_ok && after_ok {
            out.push((base + s, base + e));
        }
        from = s + 1;
    }
    out
}

fn statics_of(m: &str) -> Vec<String> {
    let mut out = vec![];
    for line in m.lines() {
        let t = line.trim_start();
        let t = t.strip_prefix("pub ").unwrap_or(t);
        if let Some(rest) = t.strip_prefix("static ") {
            let rest = rest.trim_start();
            let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
            if !name.is_empty() {
                out.push(name);
            }
        }
    }
    out
}

fn record_fields(m: &str) -> HashMap<String, Vec<(String, String)>> {
    let mut out: HashMap<String, Vec<(String, String)>> = HashMap::new();
    let mut i = 0usize;
    while let Some(rel) = m[i..].find("record ") {
        let s = i + rel + 7;
        let rest = &m[s..];
        let name: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if name.is_empty() {
            i = s;
            continue;
        }
        let Some(brace_rel) = m[s..].find('{') else { break };
        let brace = s + brace_rel;
        let close = match_close(m.as_bytes(), brace, b'{', b'}');
        let inner = &m[brace + 1..close];
        let mut fields = vec![];
        let (mut depth, mut cur) = (0i32, String::new());
        let flush = |cur: &str, fields: &mut Vec<(String, String)>| {
            let t = cur.trim();
            let t = t.strip_prefix("pub ").unwrap_or(t);
            if let Some((f, ty)) = t.split_once(':') {
                let f = f.trim();
                if !f.is_empty() && f.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && f != "invariant" {
                    fields.push((f.to_string(), ty.trim().trim_end_matches(';').trim().to_string()));
                }
            }
        };
        for c in inner.chars() {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                ';' | '\n' if depth == 0 => {
                    flush(&cur, &mut fields);
                    cur = String::new();
                    continue;
                }
                _ => {}
            }
            cur.push(c);
        }
        flush(&cur, &mut fields);
        out.insert(name, fields);
        i = close + 1;
    }
    out
}

struct Mut {
    kind: String,
    item: String,
    edits: Vec<(usize, usize, String)>,
    /// The same text with the right place in it: the twin. A pair counts
    /// only when the twin is accepted, so a refusal the shape itself
    /// causes (name-unknown, syntax) proves nothing about the swap.
    twin: Vec<(usize, usize, String)>,
    plain: bool,
}

fn stmt_start(m: &str, occ: usize) -> Option<usize> {
    // The enclosing statement's start. An expression block (`let x = if c
    // { ... }`, `return ... { ... }`) is not a statement of its own: the
    // binding belongs before the whole statement, so step outward over
    // such a `{` while the segment before it is an expression context.
    let mut p = occ;
    for _ in 0..4 {
        let bnd = m[..p].rfind([';', '{', '}'])?;
        let start = bnd + 1;
        let seg = &m[start..p];
        if m.as_bytes()[bnd] == b'{' && !seg.contains("fn ") && !seg.trim_start().starts_with("fn ") {
            let prev = m[..bnd].rfind([';', '{', '}']).map_or(0, |q| q + 1);
            let before = &m[prev..bnd];
            let t = before.trim_start();
            if before.contains(" = ") || t.starts_with("return ") || before.contains("=>") || (t.starts_with("let ") && before.contains('=')) {
                p = bnd;
                continue;
            }
        }
        if seg.contains("=>") || seg.trim_start().starts_with('.') {
            return None;
        }
        let (mut par, mut brk) = (0i32, 0i32);
        for c in seg.chars() {
            match c {
                '(' => par += 1,
                ')' => par -= 1,
                '[' => brk += 1,
                ']' => brk -= 1,
                _ => {}
            }
        }
        if par != 0 || brk != 0 {
            return None;
        }
        let mut q = start;
        while q < p && matches!(m.as_bytes()[q], b' ' | b'\t') {
            q += 1;
        }
        return Some(q);
    }
    None
}

fn stmt_end(m: &str, from: usize) -> Option<usize> {
    let (mut par, mut brk, mut brc) = (0i32, 0i32, 0i32);
    for (i, c) in m[from..].char_indices() {
        match c {
            '(' => par += 1,
            ')' => par -= 1,
            '[' => brk += 1,
            ']' => brk -= 1,
            '{' => brc += 1,
            '}' => {
                if par == 0 && brk == 0 && brc == 0 {
                    return None;
                }
                brc -= 1;
            }
            ';' if par == 0 && brk == 0 && brc == 0 => return Some(from + i),
            _ => {}
        }
    }
    None
}

fn cap1(s: &str) -> String {
    let mut c = s.chars();
    match c.next() {
        Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
        None => String::new(),
    }
}

fn self_mode(header: &str) -> &'static str {
    let Some(p) = header.find("self:") else { return "" };
    let rest = header[p + 5..].trim_start();
    if rest.starts_with("&mut") { "mut" } else if rest.starts_with("&out") { "out" } else if rest.starts_with('&') { "shared" } else { "owned" }
}

fn ident(s: &str) -> String {
    s.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect()
}

fn mutants_for_decl(d: &Decl, text: &str, m: &str, statics: &[String], fields_by_record: &HashMap<String, Vec<(String, String)>>, names: &BTreeSet<String>, modes: &HashMap<String, String>) -> Vec<Mut> {
    let mut out: Vec<Mut> = vec![];
    let body = &d.body;
    if body.trim().is_empty() {
        return out;
    }
    let full = d.header.split("fn").nth(1).and_then(|h| h.trim().split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.')).next()).unwrap_or(&d.name).to_string();
    let owner = full.rsplit_once('.').map(|(o, _)| o.to_string());
    // static-swap
    for s in statics {
        if let Some(&(a, b)) = word_occurrences(body, s, d.bstart).first() {
            if let Some(t) = statics.iter().find(|t| *t != s) {
                out.push(Mut { kind: "static-swap".into(), item: format!("{s}->{t}"), edits: vec![(a, b, t.clone())], twin: vec![], plain: false });
            }
        }
    }
    // lock-swap: first `<static>.lock...(`
    'lock: for (i, _) in body.match_indices(".lock") {
        let pre = &body[..i];
        let start = pre.rfind(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).map_or(0, |p| p + 1);
        let s = &pre[start..];
        if statics.iter().any(|t| t == s) {
            if let Some(t) = statics.iter().find(|t| *t != s) {
                out.push(Mut { kind: "lock-swap".into(), item: format!("{s}->{t}"), edits: vec![(d.bstart + start, d.bstart + i, t.clone())], twin: vec![], plain: false });
            }
            break 'lock;
        }
    }
    // place-swap and the ways behind it
    if let Some(owner) = &owner {
        if let Some(fields) = fields_by_record.get(owner) {
            for (f, ft) in fields {
                let occs = word_occurrences(body, &format!("self.{f}"), d.bstart);
                let Some(&(a0, b0)) = occs.first() else { continue };
                let Some((g0, gt0)) = fields.iter().find(|(g, _)| g != f) else { continue };
                let plain = !gt0.contains("atomic") && !gt0.contains("locked") && !gt0.contains("spin_locked") && !gt0.contains("rw_locked") && !gt0.contains("monitor") && !gt0.contains("per_context") && !gt0.contains("per_cpu") && !gt0.contains("published") && !gt0.contains("durable");
                out.push(Mut { kind: "place-swap".into(), item: format!("self.{f}->self.{g0}"), edits: vec![(a0, b0, format!("self.{g0}"))], twin: vec![], plain });
                // ways: every occurrence of the place (at most three) and
                // every other field in its place, only where the access
                // continues with `.` (a chain)
                for &(a, b) in occs.iter().take(3) {
                if m.as_bytes().get(b) != Some(&b'.') {
                    continue;
                }
                for (g, gt) in fields.iter().filter(|(g, _)| g != f) {
                let item = format!("self.{f}->self.{g}");
                // The way behind the place must borrow as the chained call
                // receives: a shared borrow where `&mut` is needed makes the
                // twin itself invalid, and an owned receiver takes the place
                // itself, which no borrow shape can stand for. The mode is
                // the one the corpus declares for a method of this name
                // (`&mut` also serves where `&` is expected).
                let chain: String = m[b + 1..].chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
                let cmode = modes.get(&chain).map(String::as_str).unwrap_or("shared");
                if cmode == "owned" || cmode == "out" {
                    continue;
                }
                let bor = if cmode == "mut" { "&mut " } else { "&" };
                let bor_t = if cmode == "mut" { "&mut" } else { "&" };
                let _ = (bor, bor_t);
                // A shared-borrow field cannot stand behind a `&mut` chain.
                if cmode == "mut" && gt.starts_with('&') && !gt.starts_with("&mut") && !gt.starts_with("&out") {
                    continue;
                }
                // Nor can a shared `self` lend `&mut` to the way (unless
                // the field already is a `&mut` the place copies).
                if cmode == "mut" && self_mode(&d.header) == "shared" && !gt.starts_with("&mut") && !gt.starts_with("&out") {
                    continue;
                }
                let (place_g, type_g) = eff_place(gt, g, cmode);
                let (place_f, type_f) = eff_place(ft, f, cmode);
                out.push(Mut { kind: "way-array".into(), item: item.clone(), edits: vec![(a, b, format!("([{place_g}][0])"))], twin: vec![(a, b, format!("([{place_f}][0])"))], plain });
                // A declaration inserted for a mutant stands at top level only.
                let top_level = {
                    let mut depth = 0i32;
                    for c in m[..d.hstart].bytes() {
                        if c == b'{' {
                            depth += 1;
                        } else if c == b'}' {
                            depth -= 1;
                        }
                    }
                    depth == 0
                };
                // way-record: a record made for this mutant stands in the value's way
                if top_level {
                    let rname = format!("Bm{}{}{}", cap1(&ident(owner)), cap1(&ident(&d.name)), cap1(g));
                    // The record stands at the end of the file: an
                    // insertion before the declaration would shift every
                    // later line of the file by three.
                    out.push(Mut {
                        kind: "way-record".into(),
                        item: item.clone(),
                        edits: vec![(text.len(), text.len(), format!("\nrecord {rname} {{\n    v: {type_g};\n}}\n")), (a, b, format!("{rname}(v: {place_g}).v"))],
                        twin: vec![(text.len(), text.len(), format!("\nrecord {rname} {{\n    v: {type_f};\n}}\n")), (a, b, format!("{rname}(v: {place_f}).v"))],
                        plain,
                    });
                }
                // way-helper: a helper with `from` gives the swapped place out
                if top_level {
                    let dmode = self_mode(&d.header);
                    let need_mut = cmode == "mut" || gt.starts_with("&mut") || gt.starts_with("&out");
                    let helper_arg: Option<String> = if need_mut {
                        match dmode {
                            "mut" => Some("self".to_string()),
                            "owned" => Some("&mut self".to_string()),
                            _ => None,
                        }
                    } else {
                        self_arg(&d.header)
                    };
                    if let Some(arg) = helper_arg {
                        let hself = if need_mut { format!("&mut {owner}") } else { format!("&{owner}") };
                        let hname = format!("bm_{}_{}_{}", ident(owner).to_lowercase(), ident(&d.name), g);
                        out.push(Mut {
                            kind: "way-helper".into(),
                            item: item.clone(),
                            edits: vec![(text.len(), text.len(), format!("\nfn {hname}(self: {hself}) -> {type_g} from self {{ return {place_g}; }}\n")), (a, b, format!("{hname}({arg})"))],
                            twin: vec![(text.len(), text.len(), format!("\nfn {hname}(self: {hself}) -> {type_f} from self {{ return {place_f}; }}\n")), (a, b, format!("{hname}({arg})"))],
                            plain,
                        });
                    }
                }
                // The shapes that bind a name first need the statement's start
                // and end. A `defer` statement runs its text after the
                // binding's scope, so no binding shape stands before it.
                // A second touch of the place beside the binding borrows
                // against itself in the twin; the twin run drops those.
                if let Some(ss) = stmt_start(m, a) {
                    if !m[ss..a].trim_start().starts_with("defer") {
                    if let Some(se) = stmt_end(m, ss) {
                    out.push(Mut { kind: "way-local".into(), item: item.clone(), edits: vec![(ss, ss, format!("let bm = {place_g}; ")), (a, b, "bm".into())], twin: vec![(ss, ss, format!("let bm = {place_f}; ")), (a, b, "bm".into())], plain });
                    out.push(Mut {
                        kind: "way-optional".into(),
                        item: item.clone(),
                        edits: vec![(ss, ss, format!("let bm: optional[{type_g}] = .some({place_g}); if let .some(bm2) = bm {{ ")), (se + 1, se + 1, " }".into()), (a, b, "bm2".into())],
                        twin: vec![(ss, ss, format!("let bm: optional[{type_f}] = .some({place_f}); if let .some(bm2) = bm {{ ")), (se + 1, se + 1, " }".into()), (a, b, "bm2".into())],
                        plain,
                    });
                    // way-loop: the statement inside a one-pass loop over the
                    // place, only where the place stands in the statement
                    // itself, not in a header or a nested block before it
                    if !m[ss..a].contains(['{', '}']) {
                        out.push(Mut {
                            kind: "way-loop".into(),
                            item: item.clone(),
                            edits: vec![(ss, ss, format!("for bm in [{place_g}] {{ ")), (se + 1, se + 1, " }".into()), (a, b, "bm".into())],
                            twin: vec![(ss, ss, format!("for bm in [{place_f}] {{ ")), (se + 1, se + 1, " }".into()), (a, b, "bm".into())],
                            plain,
                        });
                    }
                    }
                    }
                }
                } // every other field
                } // every occurrence
            }
        }
    }
    // callee-swap
    let mut called: Vec<&str> = vec![];
    {
        let bb = body.as_bytes();
        let mut i = 0usize;
        while i < bb.len() {
            if bb[i].is_ascii_alphabetic() || bb[i] == b'_' {
                let s = i;
                while i < bb.len() && (bb[i].is_ascii_alphanumeric() || bb[i] == b'_') {
                    i += 1;
                }
                let w = &body[s..i];
                let mut j = i;
                while j < bb.len() && bb[j] == b' ' {
                    j += 1;
                }
                if bb.get(j) == Some(&b'(') && names.contains(w) && !called.contains(&w) {
                    called.push(w);
                }
            } else {
                i += 1;
            }
        }
    }
    for c in called {
        if let Some(&(a, b)) = word_occurrences(body, c, d.bstart).first() {
            if let Some(t) = names.iter().find(|t| **t != c && !matches!(t.as_str(), "if" | "while" | "for" | "match" | "return")) {
                out.push(Mut { kind: "callee-swap".into(), item: format!("{c}->{t}"), edits: vec![(a, b, t.clone())], twin: vec![], plain: false });
            }
            break;
        }
    }
    let _ = text;
    out
}

fn self_arg(header: &str) -> Option<String> {
    match self_mode(header) {
        "mut" | "shared" | "out" => Some("self".into()),
        "owned" => Some("&self".into()),
        _ => None,
    }
}

/// The place standing for `self.<field>` behind a way, and the type of
/// that place. A field whose type is already a borrow stands for itself
/// (`self.f`, of the field's type); a borrow of a borrow is not written.
fn eff_place(field_ty: &str, field: &str, cmode: &str) -> (String, String) {
    if field_ty.starts_with('&') {
        (format!("self.{field}"), field_ty.trim().to_string())
    } else if cmode == "mut" {
        (format!("&mut self.{field}"), format!("&mut {field_ty}"))
    } else {
        (format!("&self.{field}"), format!("&{field_ty}"))
    }
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    let mut es: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
    es.sort();
    for p in es {
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|x| x == "gab") {
            out.push(p);
        }
    }
}

fn gen(root: &Path, out_dir: &Path) -> bool {
    let mut files: Vec<(PathBuf, String, String)> = vec![]; // path, group, mname
    let mut std_files = vec![];
    walk(&root.join("std"), &mut std_files);
    for p in std_files {
        let rel = p.strip_prefix(root).unwrap_or(&p).to_string_lossy().into_owned();
        files.push((p, rel.clone(), rel));
    }
    let lang = root.join("examples").join("language");
    let mut lang_files = vec![];
    walk(&lang, &mut lang_files);
    for p in lang_files {
        let rel = p.strip_prefix(&lang).unwrap_or(&p).to_string_lossy().into_owned();
        files.push((p, rel.clone(), rel));
    }
    let mut mode_sets: HashMap<String, BTreeSet<String>> = HashMap::new();
    for (path, _, _) in &files {
        let Ok(text) = std::fs::read_to_string(path) else { continue };
        let m = mask(&text);
        for d in find_fns(&text, &m) {
            let sm = self_mode(&d.header);
            if !sm.is_empty() {
                mode_sets.entry(d.name.clone()).or_default().insert(sm.to_string());
            }
        }
    }
    let modes: HashMap<String, String> = mode_sets
        .iter()
        .map(|(k, v)| {
            let m = if v.contains("owned") { "owned" } else if v.contains("mut") { "mut" } else if v.contains("out") { "out" } else { "shared" };
            (k.clone(), m.to_string())
        })
        .collect();
    let mutdir = out_dir.join("mutants");
    let _ = std::fs::create_dir_all(&mutdir);
    let twindir = out_dir.join("twins");
    let _ = std::fs::create_dir_all(&twindir);
    let mut manifest: Vec<String> = vec![];
    let mut counter = 0usize;
    for (path, group, mname) in &files {
        let Ok(text) = std::fs::read_to_string(path) else { continue };
        let m = mask(&text);
        let decls = find_fns(&text, &m);
        let statics = statics_of(&m);
        let records = record_fields(&m);
        let names: BTreeSet<String> = decls.iter().map(|d| d.name.clone()).collect();
        let mut per_decl_kind: HashMap<(String, String), usize> = HashMap::new();
        for d in &decls {
            let promised = d.header.contains("uses") || d.header.split("fn").next().is_some_and(|h| h.trim_start().strip_prefix("pub").is_some() || h.contains(" pub ") || h.starts_with("pub"));
            if !promised && !d.header.contains("uses") {
                continue;
            }
            for mu in mutants_for_decl(d, &text, &m, &statics, &records, &names, &modes) {
                let key = (mu.kind.clone(), d.name.clone());
                let n = per_decl_kind.entry(key).or_default();
                *n += 1;
                if *n > 48 {
                    continue;
                }
                counter += 1;
                let mid = format!("b{counter:06}");
                let mut mutant = text.clone();
                let mut edits = mu.edits.clone();
                edits.sort_by(|x, y| y.0.cmp(&x.0).then(y.1.cmp(&x.1)));
                for (s, e, r) in &edits {
                    mutant.replace_range(s.clone()..e.clone(), r);
                }
                let mpath = mutdir.join(format!("{mid}.gab"));
                if std::fs::write(&mpath, &mutant).is_err() {
                    return false;
                }
                let mut twin = text.clone();
                let mut tedits = mu.twin.clone();
                tedits.sort_by(|x, y| y.0.cmp(&x.0).then(y.1.cmp(&x.1)));
                for (s, e, r) in &tedits {
                    twin.replace_range(s.clone()..e.clone(), r);
                }
                let tpath = twindir.join(format!("{mid}t.gab"));
                if std::fs::write(&tpath, &twin).is_err() {
                    return false;
                }
                let into = mu.item.split("->").nth(1).unwrap_or("");
                let named = !into.is_empty() && (mu.plain || word_occurrences(&d.header, into, 0).len() > 0);
                let covered = if named { "1" } else { "0" };
                let pubf = if d.header.split("fn").next().is_some_and(|h| h.contains("pub")) { "1" } else { "0" };
                let pstr = path.to_string_lossy();
                let mpstr = mpath.to_string_lossy();
                let tpstr = tpath.to_string_lossy();
                manifest.push([mid.as_str(), &mu.kind, &mu.item, "base", group, mname, mname, &mpstr, &pstr, covered, &d.name, pubf, &tpstr].join("\t"));
            }
        }
    }
    let _ = std::fs::create_dir_all(out_dir);
    let man = out_dir.join("manifest.tsv");
    if std::fs::write(&man, manifest.join("\n") + "\n").is_err() {
        return false;
    }
    println!("gen: {counter} mutants, {} files -> {}", files.len(), man.display());
    true
}

fn agg(manifest: &Path) -> bool {
    let Ok(text) = std::fs::read_to_string(manifest) else { return false };
    let mut man: HashMap<String, Vec<String>> = HashMap::new();
    for line in text.lines() {
        let f: Vec<String> = line.split('\t').map(str::to_string).collect();
        if f.len() >= 11 {
            man.insert(f[0].clone(), f);
        }
    }
    let mut input = String::new();
    let _ = std::io::stdin().read_to_string(&mut input);
    let mut res: HashMap<String, Vec<String>> = HashMap::new();
    for line in input.lines() {
        let f: Vec<String> = line.split('\t').map(str::to_string).collect();
        if f.len() >= 4 && man.contains_key(&f[0]) {
            res.insert(f[0].clone(), f);
        }
    }
    let mut table: BTreeMap<String, [usize; 5]> = BTreeMap::new();
    let mut findings: Vec<[String; 6]> = vec![];
    let mut covered_rows: Vec<[String; 5]> = vec![];
    let mut ids: Vec<&String> = man.keys().collect();
    ids.sort();
    for mid in ids {
        let f = &man[mid];
        let t = table.entry(f[1].clone()).or_default();
        let Some(r) = res.get(mid) else {
            t[4] += 1;
            continue;
        };
        t[0] += 1;
        match r[1].as_str() {
            "refused" => t[1] += 1,
            "accepted" => {
                if f.len() > 9 && f[9] == "1" {
                    t[2] += 1;
                    covered_rows.push([mid.clone(), f[1].clone(), f[8].clone(), f[10].clone(), f[2].clone()]);
                } else {
                    t[3] += 1;
                    findings.push([mid.clone(), f[1].clone(), f[8].clone(), f[10].clone(), f[2].clone(), r.get(3).cloned().unwrap_or_default()]);
                }
            }
            _ => t[4] += 1,
        }
    }
    println!("kind\tmutants\trefused\tcovered\tfindings\tother");
    let mut tot = [0usize; 5];
    for (k, t) in &table {
        println!("{}\t{}\t{}\t{}\t{}\t{}", k, t[0], t[1], t[2], t[3], t[4]);
        for i in 0..5 {
            tot[i] += t[i];
        }
    }
    println!("TOTAL\t{}\t{}\t{}\t{}\t{}", tot[0], tot[1], tot[2], tot[3], tot[4]);
    let dir = manifest.parent().unwrap_or(Path::new("."));
    let mut fh = String::from("id\tkind\tfile\tdecl\titem\tnote\n");
    for x in &findings {
        fh.push_str(&x.join("\t"));
        fh.push('\n');
    }
    let _ = std::fs::write(dir.join("findings.tsv"), fh);
    let mut ch = String::from("id\tkind\tfile\tdecl\titem\n");
    for x in &covered_rows {
        ch.push_str(&x.join("\t"));
        ch.push('\n');
    }
    let _ = std::fs::write(dir.join("covered.tsv"), ch);
    println!("findings: {}, covered: {}", findings.len(), covered_rows.len());
    true
}

pub fn run(args: &[String]) -> bool {
    let phase = args.first().map(String::as_str).unwrap_or("body-gen");
    match phase {
        "body-agg" => {
            let man = args.get(1).map(PathBuf::from).unwrap_or_else(|| PathBuf::from("prototype/tests/chk11body/manifest.tsv"));
            agg(&man)
        }
        _ => {
            let root = args.get(1).map(PathBuf::from).unwrap_or_else(|| std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")));
            let out = args.get(2).map(PathBuf::from).unwrap_or_else(|| root.join("prototype").join("t").join("chk11body"));
            gen(&root, &out)
        }
    }
}
