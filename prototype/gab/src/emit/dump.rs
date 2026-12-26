//! Temporary inspection of the typed program, for the compiler that reads it.
use super::types::Bind;
use super::load;
use crate::base::doc::{read, Doc};
use crate::base::tree::Reader;
use crate::vc::prog::*;
use std::sync::Arc;

fn ty(t: &Ty) -> String {
    show(t)
}
fn ex(e: &Ex, out: &mut String, ind: usize) {
    let pad = " ".repeat(ind);
    match &e.k {
        K::Lit(k, s, n) => out.push_str(&format!("Lit({k},{s},{n})")),
        K::Id(n) => out.push_str(&format!("Id({n})")),
        K::Dot(n) => out.push_str(&format!(".{n}")),
        K::Uninit => out.push_str("uninit"),
        K::Arr(a) => {
            out.push_str("Arr[");
            for x in a {
                ex(x, out, ind);
                out.push(' ');
            }
            out.push(']');
        }
        K::Rep(a, b) => {
            out.push_str("Rep(");
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Un(o, a) => {
            out.push_str(&format!("Un({o},"));
            ex(a, out, ind);
            out.push(')');
        }
        K::As(a, t) => {
            out.push_str(&format!("As({t},"));
            ex(a, out, ind);
            out.push(')');
        }
        K::Bin(o, a, b) => {
            out.push_str(&format!("Bin({o},"));
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Rng(o, a, b) => {
            out.push_str(&format!("Rng({o},"));
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Gen(a, g) => {
            out.push_str(&format!("Gen({:?},", g.iter().map(|x| x.as_ref().map(ty)).collect::<Vec<_>>()));
            ex(a, out, ind);
            out.push(')');
        }
        K::Fld(a, n) => {
            out.push_str(&format!("Fld({n},"));
            ex(a, out, ind);
            out.push(')');
        }
        K::Idx(a, b) => {
            out.push_str("Idx(");
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Idxn(a, b) => {
            out.push_str("Idxn(");
            ex(a, out, ind);
            for x in b {
                out.push(',');
                ex(x, out, ind);
            }
            out.push(')');
        }
        K::Quant(w, ns, r, b) => {
            out.push_str(&format!("Quant({w},{ns:?},"));
            ex(r, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Sum(n, r, b) => {
            out.push_str(&format!("Sum({n},"));
            ex(r, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Orelse(a, b) => {
            out.push_str("Orelse(");
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(')');
        }
        K::Try(a) => {
            out.push_str("Try(");
            ex(a, out, ind);
            out.push(')');
        }
        K::Lend(a, b, c) => {
            out.push_str("Lend(");
            ex(a, out, ind);
            out.push(',');
            ex(b, out, ind);
            out.push(',');
            ex(c, out, ind);
            out.push(')');
        }
        K::Call(c) => {
            out.push_str(&format!(
                "Call(fun={:?} ctor={:?} drv={:?} failt={} never={} b={:?} f=",
                c.fun,
                c.ctor,
                c.drv,
                c.failt.as_ref().map(ty).unwrap_or_default(),
                c.never,
                c.b.iter().map(|(k, v)| format!("{k}={}", ty(v))).collect::<Vec<_>>()
            ));
            ex(&c.f, out, ind);
            if let Some(r) = &c.recv {
                out.push_str(" recv=");
                ex(r, out, ind);
            }
            out.push_str(" args=[");
            for (n, a) in &c.a {
                out.push_str(&format!("{:?}:", n.as_ref().map(|x| &**x)));
                ex(a, out, ind);
                out.push(' ');
            }
            out.push(']');
            out.push(')');
        }
    }
    let _ = pad;
    if let Some(t) = &e.ty {
        out.push_str(&format!(":{}", ty(t)));
    }
    out.push_str(&format!("@{}", e.l));
}
fn bd(b: &Bd, out: &mut String) {
    match b {
        Bd::V(n) => out.push_str(n),
        Bd::Skip => out.push('_'),
        Bd::Tup(v) => {
            out.push('(');
            for x in v {
                bd(x, out);
                out.push(',');
            }
            out.push(')');
        }
    }
}
fn end(e: &End, out: &mut String, ind: usize) {
    match e {
        End::None => {}
        End::Val(x) => {
            out.push_str(" else ");
            ex(x, out, ind);
        }
        End::Block(n, b) => {
            out.push_str(&format!(" else {} {{", n.as_ref().map(|x| &**x).unwrap_or("")));
            blk(b, out, ind + 2);
            out.push('}');
        }
    }
}
fn blk(b: &Blk, out: &mut String, ind: usize) {
    for s in b.iter() {
        out.push('\n');
        out.push_str(&" ".repeat(ind));
        out.push_str(&format!("L{} ", s.l));
        st(&s.k, out, ind);
    }
}
fn pat(p: &Pat, out: &mut String) {
    match p {
        Pat::Any => out.push('_'),
        Pat::Val(v) => {
            out.push_str("Val(");
            for x in v {
                ex(x, out, 0);
                out.push(' ');
            }
            out.push(')');
        }
        Pat::Case(n, parts) => {
            out.push_str(&format!(".{n}("));
            for (k, b) in parts {
                out.push_str(&format!("{:?}=", k.as_ref().map(|x| &**x)));
                bd(b, out);
                out.push(',');
            }
            out.push(')');
        }
    }
}
fn st(k: &Sk, out: &mut String, ind: usize) {
    match k {
        Sk::Let(b, t, v, e) => {
            out.push_str("let ");
            bd(b, out);
            if let Some(t) = t {
                out.push_str(&format!(":{}", ty(t)));
            }
            if let Some(v) = v {
                out.push('=');
                ex(v, out, ind);
            }
            end(e, out, ind);
        }
        Sk::Assign(p, op, v, e) => {
            out.push_str(&format!("assign{op} "));
            ex(p, out, ind);
            out.push('=');
            ex(v, out, ind);
            end(e, out, ind);
        }
        Sk::Expr(e2, e) => {
            ex(e2, out, ind);
            end(e, out, ind);
        }
        Sk::Assert(e2) => {
            out.push_str("assert ");
            ex(e2, out, ind);
        }
        Sk::Defer(b, onerr) => {
            out.push_str(&format!("defer{} {{", if *onerr { " else" } else { "" }));
            blk(b, out, ind + 2);
            out.push('}');
        }
        Sk::Block(b) => {
            out.push('{');
            blk(b, out, ind + 2);
            out.push('}');
        }
        Sk::Return(v, e, err, parts) => {
            out.push_str("return ");
            if let Some(v) = v {
                ex(v, out, ind);
            }
            if let Some(err) = err {
                out.push_str(" err=");
                ex(err, out, ind);
            }
            if let Some(parts) = parts {
                out.push_str(" parts=[");
                for (n, x) in parts {
                    out.push_str(&format!("{n}="));
                    ex(x, out, ind);
                }
                out.push(']');
            }
            end(e, out, ind);
        }
        Sk::Break(l) => out.push_str(&format!("break{:?}", l.as_ref().map(|x| &**x))),
        Sk::Continue(l) => out.push_str(&format!("continue{:?}", l.as_ref().map(|x| &**x))),
        Sk::If(c, a, e2) => {
            out.push_str("if ");
            ex(c, out, ind);
            out.push('{');
            blk(a, out, ind + 2);
            out.push('}');
            if let Some(e2) = e2 {
                out.push_str(" else {");
                blk(e2, out, ind + 2);
                out.push('}');
            }
        }
        Sk::When(c, a, e2) => {
            out.push_str("when ");
            ex(c, out, ind);
            out.push('{');
            blk(a, out, ind + 2);
            out.push('}');
            if let Some(e2) = e2 {
                out.push_str(" else {");
                blk(e2, out, ind + 2);
                out.push('}');
            }
        }
        Sk::Match(e2, arms) => {
            out.push_str("match ");
            ex(e2, out, ind);
            for (ps, b) in arms {
                out.push_str(" [");
                for p in ps {
                    pat(p, out);
                    out.push('|');
                }
                out.push_str("] => {");
                blk(b, out, ind + 2);
                out.push('}');
            }
        }
        Sk::With(g, b, e2) => {
            out.push_str("with [");
            for (n, x) in g {
                out.push_str(&format!("{:?}=", n.as_ref().map(|x| &**x)));
                ex(x, out, ind);
                out.push(' ');
            }
            out.push_str("] {");
            blk(b, out, ind + 2);
            out.push('}');
            if let Some(e2) = e2 {
                out.push_str(" else {");
                blk(e2, out, ind + 2);
                out.push('}');
            }
        }
        Sk::Loop(l) => {
            out.push_str(&format!(
                "loop kind={} label={:?} down={} meets={} v={} n={:?} src={} each={} cl={:?} c={}",
                l.kind,
                l.label.as_ref().map(|x| &**x),
                l.down,
                match l.meets {
                    Meets::None => "none",
                    Meets::Jobs => "jobs",
                    Meets::Lanes => "lanes",
                    Meets::Workers => "workers",
                },
                l.v.as_ref().map(|v| {
                    let mut s = String::new();
                    bd(v, &mut s);
                    s
                }).unwrap_or_default(),
                l.n.as_ref().map(|x| &**x),
                l.src.as_ref().map(|x| {
                    let mut s = String::new();
                    ex(x, &mut s, 0);
                    s
                }).unwrap_or_default(),
                l.each.as_ref().map(ty).unwrap_or_default(),
                l.cl.iter().map(|(k, _)| &**k).collect::<Vec<_>>(),
                l.c.as_ref().map(|x| {
                    let mut s = String::new();
                    ex(x, &mut s, 0);
                    s
                }).unwrap_or_default()
            ));
            out.push('{');
            blk(&l.b, out, ind + 2);
            out.push('}');
            if let Some(e2) = &l.e {
                out.push_str(" else {");
                blk(e2, out, ind + 2);
                out.push('}');
            }
        }
    }
}

pub fn run(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    let files: Vec<(String, String)> = args.iter().map(|p| (p.clone(), read(p))).collect();
    let (s, p) = load(d, reader, &files);
    for r in s.refusals() {
        println!("REFUSAL {r}");
    }
    let wanted: Vec<usize> = p
        .order_all()
        .iter()
        .copied()
        .filter(|i| {
            files.iter().any(|(f, _)| {
                let base = f.rsplit('/').next().unwrap_or(f);
                &*p.d(*i).at.0 == base || &*p.d(*i).at.0 == f.as_str()
            }) || files.is_empty()
        })
        .collect();
    let show_all = std::env::var("DUMPALL").is_ok();
    for (i, x) in p.decls_all().iter().enumerate() {
        let mine = files.iter().any(|(f, _)| {
            let base = f.rsplit('/').next().unwrap_or(f);
            &*x.at.0 == base || &*x.at.0 == f.as_str()
        });
        if !mine && !show_all && !wanted.contains(&i) {
            continue;
        }
        println!(
            "DECL {i} kind={} owner={} name={} m={} gens={:?} attrs={:?} from={:?} takes={:?} pub={} imp={:?} at={:?} line={} waits={} std={} fns={:?}",
            x.kind, x.owner, x.name, x.m,
            x.gens.iter().map(|(g, b)| format!("{g}:{:?}", b)).collect::<Vec<_>>(),
            x.attrs, x.from, x.takes, x.public, x.imp, x.at, x.line, x.waits, x.std, x.fns
        );
        if let Some(sig) = &x.sig {
            println!(
                "  sig params=[{}] result={} error={}",
                sig.0.iter().map(|(n, t)| format!("{n}:{}", ty(t))).collect::<Vec<_>>().join(", "),
                ty(&sig.1),
                sig.2.as_ref().map(ty).unwrap_or_default()
            );
        }
        if !x.fields.is_empty() {
            println!("  fields=[{}]", x.fields.iter().map(|(n, t)| format!("{n}:{}", ty(t))).collect::<Vec<_>>().join(", "));
        }
        if !x.cases.is_empty() {
            println!(
                "  cases=[{}] codes={:?}",
                x.cases
                    .iter()
                    .map(|(n, f)| format!("{n}({})", f.iter().map(|(a, t)| format!("{a}:{}", ty(t))).collect::<Vec<_>>().join(",")))
                    .collect::<Vec<_>>()
                    .join(" "),
                x.codes
            );
        }
        if let Some(t) = &x.ty {
            println!("  ty={}", ty(t));
        }
        if let Some(v) = &x.val {
            let mut s2 = String::new();
            ex(v, &mut s2, 0);
            println!("  val={s2}");
        }
        if let Some(on) = &x.on {
            let mut s2 = String::new();
            ex(on, &mut s2, 0);
            println!("  on={s2}");
        }
        if !x.cl.is_empty() {
            for (k, c) in &x.cl {
                let mut s2 = String::new();
                ex(c, &mut s2, 0);
                println!("  clause {k}: {s2}");
            }
        }
        if let Some(b) = &x.body {
            let mut s2 = String::new();
            blk(b, &mut s2, 2);
            println!("  body:{s2}");
        }
    }
    println!("fnvalues={:?}", p.fnvalues_all().iter().map(|(g, f, w, l, m)| (g, f, w.clone(), l, m)).collect::<Vec<_>>());
    println!("statics={:?}", p.statics_all());
    println!("implconst={}", p.implconst_all().len());
    for (t, k, e, m) in p.implconst_all() {
        let mut s2 = String::new();
        ex(e, &mut s2, 0);
        println!("  implconst {t}.{k} m={m}: {s2}");
    }
    println!("methods={}", p.methods_len());
    true
}
