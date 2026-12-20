#!/usr/bin/env python3
"""The guardian of the Lean model `core/` (the only Lean package of the repository).

    ./instrumente/pruefe-lean.py [--no-build]

Stages (each prints what it measured; a stage that cannot run is NOT a pass):
  1. build:    `lake build` of `core/` with `LEAN_NUM_THREADS` set. The package build runs the package guard
               `#check_core` (tier-1 size, pins, layout: at most 20 entries per folder, every Lean file below
               500 lines, forbidden tokens, decision guard), so a green build includes those checks.
  2. axioms:   the goal theorems in GOALS depend on exactly `propext`, `Classical.choice`, `Quot.sound`.
  3. sorry:    no `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `sorryAx`, `unsafe` and no
               `axiom` in the Lean code of `core/` (comments stripped; `Core/Waechter` is skipped because the guard
               modules name the forbidden tokens themselves and the Lean guard audits them).
  4. module:   every tracked Lean file except `lakefile.lean` starts with `module`.
  5. lakefile: `core/lakefile.toml` carries exactly the pinned elaboration budget (PERFECT-MODEL §6.8).
  6. roots:    every tracked Lean file of `core/` is imported, directly or not, by the root `Core`.
  7. leche:    the export of `core/` (module `Core` with its import closure) is rechecked by the external checker
               con-leche (shipped with the toolchain) in `--verified` mode; only its exit 0 with a positive count
               of accepted declarations passes.

Exit 0 green, 1 red, 2 nothing measured. `--no-build` skips stage 1 (the other stages read the existing
build state)."""
import os, pathlib, re, subprocess, sys

W = pathlib.Path(__file__).resolve().parent.parent
CORE = W / "core"
ENV = {**os.environ, "LC_ALL": "C", "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "8")}
ENV.pop("ELAN_TOOLCHAIN", None)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
GOALS: list[str] = []  # filled by the generic theorem of the minimal language model
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|bv_decide|ofReduceBool|sorryAx|unsafe)\b")
AXIOM = re.compile(r"^\s*axiom\s+([A-Za-z0-9_.']+)", re.M)
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$", re.M)


def run(cmd, cwd, limit):
    try:
        p = subprocess.run(cmd, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=limit)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, f"time limit of {limit} s exceeded"


def strip_comments(t):
    out, i, depth = [], 0, 0
    while i < len(t):
        if t.startswith("/-", i): depth += 1; i += 2
        elif depth and t.startswith("-/", i): depth -= 1; i += 2
        elif depth: i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i); i = len(t) if j < 0 else j
        else: out.append(t[i]); i += 1
    return "".join(out)


def tracked_lean():
    names = subprocess.run(["git", "ls-files", "core/*.lean"], cwd=W, capture_output=True, text=True).stdout.split()
    return [W / n for n in names if pathlib.Path(n).name != "lakefile.lean"]


def stage_build():
    rc, out = run(["lake", "build"], CORE, 5400)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", out)
    ok = rc == 0 and bool(jobs)
    print(f"  1 build:    {'ok' if ok else 'RED'} ({jobs[-1] + ' jobs' if jobs else out.strip().splitlines()[-1:]})")
    return ok


def stage_axioms():
    if not GOALS:
        print("  2 axioms:   NOT MEASURED (no goal theorem is proved yet)")
        return False
    scratch = CORE / ".lake" / "guardian"
    scratch.mkdir(parents=True, exist_ok=True)
    probe = scratch / "Axioms.lean"
    probe.write_text("import Core\n" + "".join(f"#print axioms {g}\n" for g in GOALS), encoding="utf-8")
    rc, out = run(["lake", "env", "lean", str(probe)], CORE, 1800)
    lines = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    found = {n for n, _ in lines}
    bad = [n for n, a in lines if not {x.strip() for x in a.split(",") if x.strip()} <= STANDARD]
    missing = [g for g in GOALS if g not in found]
    ok = rc == 0 and not missing and not bad
    print(f"  2 axioms:   {'ok' if ok else 'RED'} ({len(found)} of {len(GOALS)} goal theorems measured"
          f"{', missing: ' + ', '.join(missing) if missing else ''}"
          f"{', foreign axioms: ' + ', '.join(bad) if bad else ''})")
    return ok


def stage_sorry():
    n, findings = 0, []
    for f in sorted(CORE.rglob("*.lean")):
        if ".lake" in f.parts or "Waechter" in f.parts: continue
        code = strip_comments(f.read_text(encoding="utf-8"))
        n += 1
        findings += [f"{f.relative_to(W)}: {m.group(1)}" for m in FORBIDDEN.finditer(code)]
        findings += [f"{f.relative_to(W)}: axiom {m.group(1)}" for m in AXIOM.finditer(code)]
    print(f"  3 sorry:    {'ok' if n and not findings else 'RED'} ({n} files, {len(findings)} violations)")
    for b in findings[:10]: print("     ", b)
    return n > 0 and not findings


def stage_module():
    files = tracked_lean()
    bad = [f for f in files if not re.match(r"\s*module\b", strip_comments(f.read_text(encoding="utf-8")))]
    print(f"  4 module:   {'ok' if files and not bad else 'RED'} ({len(files) - len(bad)} of {len(files)} Lean files are modules)")
    for f in bad[:10]: print("     not a module:", f.relative_to(W))
    return bool(files) and not bad


def stage_lakefile(path=None):
    """The elaboration budget of `core/` is pinned in its lakefile, which no Lean source audit can see: exactly
    `-M4096 -DElab.async=true -DmaxHeartbeats=100000` for the package and `-M8192` for the root library."""
    import tomllib
    path = path or (CORE / "lakefile.toml")
    try:
        data = tomllib.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except Exception as e:
        print(f"  5 lakefile: RED (unreadable: {e})")
        return False
    libs = {l.get("name"): l.get("weakLeanArgs") for l in data.get("lean_lib", [])}
    ok = (data.get("weakLeanArgs") == ["-M4096", "-DElab.async=true", "-DmaxHeartbeats=100000"]
          and libs.get("Core") == ["-j12", "-DmaxErrors=0", "-M8192"]
          and libs.get("CoreModules") == ["-j2"])
    print(f"  5 lakefile: {'ok' if ok else 'RED'} (package {data.get('weakLeanArgs')}, "
          f"Core {libs.get('Core')}, CoreModules {libs.get('CoreModules')})")
    return ok


def stage_roots():
    """Every tracked Lean file of `core/` is reached from the root `Core` (a module no root imports is never
    built and rots unseen)."""
    def source(m):
        f = CORE / (m.replace(".", "/") + ".lean")
        return f if f.is_file() else None
    start = source("Core")
    seen, todo = {start}, [start]
    while todo:
        f = todo.pop()
        for line in IMPORT.findall(strip_comments(f.read_text(encoding="utf-8"))):
            for m in line.split():
                g = source(m)
                if g and g not in seen: seen.add(g); todo.append(g)
    files = tracked_lean()
    orphans = [f for f in files if f not in seen]
    print(f"  6 roots:    {'ok' if files and not orphans else 'RED'} ({len(files) - len(orphans)} of {len(files)} "
          f"Lean files reached from Core, {len(orphans)} unreached)")
    for f in orphans[:10]: print("     unreached:", f.relative_to(W))
    return bool(files) and not orphans


def stage_leche():
    """The export of `core/` is rechecked by con-leche in its verified mode, the external checker proved in Lean
    never to accept a theorem of type `False`. The export streams through a FIFO, so no multi-GB file is written."""
    rc, pre = run(["lean", "--print-prefix"], CORE, 120)
    bindir = pathlib.Path(pre.strip().splitlines()[-1]) / "bin" if rc == 0 and pre.strip() else None
    if bindir is None or not (bindir / "con-leche").exists() or not (bindir / "leanexport").exists():
        print(f"  7 leche:    RED (con-leche/leanexport missing from the toolchain: {pre.strip()[-200:]})")
        return False
    scratch = CORE / ".lake" / "leche"
    scratch.mkdir(parents=True, exist_ok=True)
    fifo = scratch / "core.ndjson"
    if fifo.exists() or fifo.is_fifo(): fifo.unlink()
    os.mkfifo(fifo)
    try:
        with open(scratch / "export.err", "w") as err:
            exp = subprocess.Popen(["sh", "-c", f'exec lake env "{bindir / "leanexport"}" Core > "{fifo}"'],
                                   cwd=CORE, env=ENV, stderr=err)
            rc, out = run([str(bindir / "con-leche"), "--verified", "--jobs=4", str(fifo)], CORE, 3600)
            try: erc = exp.wait(timeout=600)
            except subprocess.TimeoutExpired: exp.kill(); erc = 124
    finally:
        fifo.unlink(missing_ok=True)
    n = re.findall(r"accepted (\d+) declarations \(--verified\)", out)
    ok = rc == 0 and erc == 0 and bool(n) and int(n[-1]) > 0
    print(f"  7 leche:    {'ok' if ok else 'RED'} (export rc={erc}, con-leche rc={rc}, "
          f"{n[-1] + ' declarations' if n else out.strip()[-200:]})")
    return ok


def main():
    if not CORE.is_dir(): print("ABORT: core/ is missing -- nothing measured"); return 2
    print("== Guardian: Lean model core/ ==")
    stages = ([] if "--no-build" in sys.argv else [stage_build]) + [stage_axioms, stage_sorry, stage_module,
                                                                     stage_lakefile, stage_roots, stage_leche]
    results = [s() for s in stages]
    print("== LEAN:", "GREEN" if all(results) else "RED", "==")
    return 0 if all(results) else 1


if __name__ == "__main__":
    sys.exit(main())
