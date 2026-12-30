//! Functions that the compiler in Gabbro translates: `GAB_OWN` names them, `GAB_SELFC` is that compiler. Its bytes stand
//! in the module beside the text for LLVM, and the function calls them. This is the way to try it one function at a time.
use super::cx::*;
use crate::low;
use crate::vc::prog::*;
use std::fmt::Write;

/// How much of the stack each of those functions takes, as their compiler says it.
static STACKS: std::sync::Mutex<Vec<(String, u64)>> = std::sync::Mutex::new(vec![]);
pub fn stacks() -> Vec<(String, u64)> { STACKS.lock().unwrap().clone() }

/// The bytes of the function as text of the module, when it is one of those; the call of them is in `f`.
pub fn body(f: &mut FnCtx, name: &str, params: &[(String, Ty)]) -> R<Option<String>> {
    let Ok(all) = std::env::var("GAB_OWN") else { return Ok(None) };
    if !all.split(',').any(|n| n == name) { return Ok(None); }
    let label = format!("gab_own_{}", f.info.name);
    let g = match low::host(&f.cx.p, f.info.decl, &f.bind, &label, params, &f.result_ty) { Ok(g) => g, Err(e) => { eprintln!("{name}: NOT: {e}"); return Ok(None) } };
    let code = match bytes(&g, &label) { Ok(c) => c, Err(e) => { eprintln!("{name}: NOT: {e}"); return Ok(None) } };
    eprintln!("{name}: {} nodes, {} bytes", g.n.len(), code.len());
    let block = f.fresh();
    let size = g.args.max(8);
    f.entry_allocas.push(format!("{block} = alloca [{size} x i8], align 16"));
    let mut at = 0u32;
    for (n, t) in params {
        let place = f.lookup(n).ok_or("a parameter without a place")?.place;
        let word = low::Low::is_word(&f.cx.p, &f.bind, t);
        let (bytes, copied) = if word { (super::types::size_align(&f.cx.p, t, 0).map_or(8, |s| s.0) as u32, true) } else if let Tk::R(_, x) = &**t { (if matches!(&*plain(x), Tk::S(_)) { 16 } else { 8 }, true) } else { (8, false) };
        at = at.next_multiple_of(bytes.min(8));
        let to = f.ins(&format!("getelementptr i8, ptr {block}, i64 {at}"));
        if copied {
            let ty = if bytes == 16 { "{ ptr, i64 }".to_string() } else { format!("i{}", 8 * bytes) };
            let v = f.ins(&format!("load {ty}, ptr {place}"));
            f.emit(format!("store {ty} {v}, ptr {to}"));
        } else { f.emit(format!("store ptr {place}, ptr {to}")); }
        at += bytes;
    }
    at = at.next_multiple_of(8);
    let to = f.ins(&format!("getelementptr i8, ptr {block}, i64 {at}"));
    f.emit(format!("store ptr {}, ptr {to}", f.ret_out));
    if let Some(s) = f.failed_slot.clone() { f.emit(format!("store i8 0, ptr {s}")); }
    f.emit(format!("call void @{label}(ptr {block}, ptr null)"));
    let mut o = format!("module asm \".text\"\nmodule asm \".p2align 6\"\nmodule asm \".globl {label}\"\nmodule asm \".type {label},@function\"\nmodule asm \"{label}:\"\n");
    for line in code.chunks(32) { let _ = writeln!(o, "module asm \".byte {}\"", line.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",")); }
    let _ = writeln!(o, "module asm \".size {label}, .-{label}\"\ndeclare void @{label}(ptr, ptr)");
    Ok(Some(o))
}

fn bytes(g: &back::gir::Gir, label: &str) -> Result<Vec<u8>, String> {
    let selfc = std::env::var("GAB_SELFC").map_err(|_| "GAB_SELFC is not set")?;
    let dir = std::env::var("GAB_OWN_DIR").unwrap_or_else(|_| ".gtmp".into());
    let (from, to) = (format!("{dir}/{label}.gir"), format!("{dir}/{label}.bin"));
    std::fs::write(&from, back::text::write(g)).map_err(|e| format!("{from}: {e}"))?;
    let o = std::process::Command::new(&selfc).args(["host", &from, &to]).output().map_err(|e| format!("{selfc}: {e}"))?;
    if !o.status.success() { return Err(format!("{selfc}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))); }
    let said = String::from_utf8_lossy(&o.stdout).into_owned();
    let stack = said.lines().find_map(|l| l.strip_prefix("stack ")?.parse().ok()).ok_or("no size of the stack")?;
    STACKS.lock().unwrap().push((label.to_string(), stack));
    std::fs::read(&to).map_err(|e| format!("{to}: {e}"))
}
