//! `gab lean … --check`: the proofs of a folder hold, and they speak about the program as it stands now.
//!
//! The exported files must be the ones the program gives today, byte for byte; Lean must accept every file of the
//! folder; and no theorem may rest on more than the three axioms of Lean. The last covers `sorry`, `native_decide` and
//! axioms of one's own, because Lean itself reports what a theorem rests on.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const AXIOMS: &str = r#"
open Lean in
run_cmd
  let env ← getEnv
  let mut theorems : Nat := 0
  for (name, info) in env.constants.map₁.toList do
    let some at_ := env.getModuleIdxFor? name | continue
    unless OURS.contains env.header.moduleNames[at_.toNat]! do continue
    if let .axiomInfo _ := info then logError m!"an axiom of its own: {name}"
    if let .thmInfo _ := info then
      theorems := theorems + (if name.isInternal then 0 else 1)
      for a in ← Elab.Command.liftCoreM (collectAxioms name) do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do logError m!"{name} rests on {a}"
  logInfo m!"theorems: {theorems}"
"#;

/// The modules a file imports.
fn imports(text: &str) -> Vec<String> {
    text.lines().filter_map(|l| l.trim().strip_prefix("import ")).flat_map(|l| l.split_whitespace().map(String::from).collect::<Vec<_>>()).collect()
}

fn lean(dir: &Path, args: &[&str]) -> Result<String, String> {
    let r = Command::new("lean").args(["-M", "4096", "-Dlinter.unusedVariables=false"]).args(args).current_dir(dir).env("LEAN_PATH", ".check").output();
    let r = r.map_err(|e| format!("lean does not start: {e}"))?;
    let said = format!("{}{}", String::from_utf8_lossy(&r.stdout), String::from_utf8_lossy(&r.stderr));
    if r.status.success() { Ok(said) } else { Err(said) }
}

pub fn proofs(out: &str, now: &[(&str, &str)]) -> bool {
    match run(Path::new(out), now) {
        Ok(said) => { println!("{said}"); true }
        Err(e) => { println!("lean: NOT confirmed: {}", e.trim_end()); false }
    }
}

fn run(dir: &Path, now: &[(&str, &str)]) -> Result<String, String> {
    for (f, text) in now {
        let there = std::fs::read_to_string(dir.join(f)).map_err(|e| format!("{f}: {e}"))?;
        if there != *text { return Err(format!("{f} is not what the program gives now; export again and look at the proofs")); }
    }
    let mut files: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for e in std::fs::read_dir(dir).map_err(|e| e.to_string())? {
        let p = e.map_err(|e| e.to_string())?.path();
        if p.extension().is_none_or(|x| x != "lean") { continue; }
        let name = p.file_stem().unwrap_or_default().to_string_lossy().into_owned();
        files.insert(name, imports(&std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?));
    }
    // From an empty folder: a file built earlier says nothing about the text of today.
    let built = dir.join(".check");
    if built.exists() { std::fs::remove_dir_all(&built).map_err(|e| e.to_string())?; }
    std::fs::create_dir_all(&built).map_err(|e| e.to_string())?;
    let mut left: Vec<String> = files.keys().cloned().collect();
    while !left.is_empty() {
        let Some(i) = left.iter().position(|f| !files[f].iter().any(|m| left.contains(m))) else { return Err(format!("these import each other: {}", left.join(", "))) };
        let f = left.remove(i);
        lean(dir, &["-o", &format!(".check/{f}.olean"), &format!("{f}.lean")]).map_err(|e| format!("{f}.lean\n{e}"))?;
    }
    let names = || files.keys();
    let ours = names().map(|f| format!("`{f}")).collect::<Vec<_>>().join(", ");
    let text = format!("import Lean\n{}{}", names().map(|f| format!("import {f}\n")).collect::<String>(), AXIOMS.replace("OURS", &format!("[{ours}]")));
    std::fs::write(built.join("Axioms.lean"), text).map_err(|e| e.to_string())?;
    let said = lean(dir, &[".check/Axioms.lean"])?;
    let n = said.split("theorems: ").nth(1).and_then(|s| s.split_whitespace().next()).ok_or("the count of theorems is missing")?;
    Ok(format!("lean: confirmed: {} files, {n} theorems, no axioms but the three of Lean", files.len()))
}
