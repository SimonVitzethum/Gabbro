#!/usr/bin/env python3
"""The acceptance of the Lean model `core/`, the gate before `master`.

    ./instrumente/abnahme.py [--no-build]

Stages; each prints what it measured:
  1. build:   `lake build` of `core/` from its sources: the earlier build of the package (not of Mathlib) is deleted
              first, so nothing rests on old artifacts and every module is timed. The package root runs the guards of PERFECT-MODEL §6 (`#check_core`: imports and
              reachability, tier-1 size, pins, forbidden tokens and axioms of every declaration, fast proofs), so a
              green build includes them; they are not repeated here.
  2. budget:  `core/lakefile.toml` carries exactly the elaboration budget (PERFECT-MODEL §6.8), which no guard inside
              the build can see.
  3. times:   every module stays below the time limit (PERFECT-MODEL §6.8); slower than the target is listed as a
              finding.
  4. goal:    every theorem of GOALS has exactly the type named here and depends on exactly the three standard axioms;
              the stage also says whether the whole goal `GabbroGoal` is among them.
  5. recheck: the export of `core/` is checked again by con-leche in its verified mode, the external checker proved
              in Lean never to accept a theorem of type `False`.

Exit 0 green, 1 red, 2 not measured (something could not run). `--no-build` skips the stages 1 and 3."""
import os, pathlib, re, shutil, subprocess, sys, time, tomllib

CORE = pathlib.Path(__file__).resolve().parent.parent / "core"
ENV = {**os.environ, "LC_ALL": "C", "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "8")}
ENV.pop("ELAN_TOOLCHAIN", None)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# The goal theorems with their types. `GabbroLegs` is every leg of the goal without `NonVacuous`.
GOALS = {"Gabbro.Core.Lang.M0a.stage_legs": "Gabbro.Core.Goal.GabbroLegs Gabbro.Core.Lang.M0a.stage"}
TARGET, LIMIT = 30, 120  # seconds per module; the package root runs the guards and has its own limit
ROOT_LIMIT = 300
GREEN, RED, UNMEASURED = 0, 1, 2


def run(cmd, limit):
    try:
        p = subprocess.run(cmd, cwd=CORE, env=ENV, capture_output=True, text=True, timeout=limit)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, f"time limit of {limit} s exceeded"
    except OSError as e:
        return 127, str(e)


def say(name, verdict, text, details=()):
    print(f"  {name + ':':<9} {('ok', 'RED', 'NOT MEASURED')[verdict]} ({text})", flush=True)
    for d in list(details)[:20]: print("     ", d)
    return verdict


def seconds(t):
    return sum(float(n) * {"ms": .001, "s": 1, "m": 60, "h": 3600}[u] for n, u in re.findall(r"([\d.]+)(ms|s|m|h)", t))


def build(log):
    shutil.rmtree(CORE / ".lake" / "build", ignore_errors=True)
    start = time.time()
    rc, out = run(["lake", "build"], 5400)
    log.append(out)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", out)
    if rc in (124, 127): return say("build", UNMEASURED, out.strip()[-200:])
    if rc or not jobs:
        return say("build", RED, f"lake build rc={rc}", [l[:300] for l in out.splitlines() if l.startswith("error")])
    return say("build", GREEN, f"{jobs[-1]} jobs from the sources in {time.time() - start:.0f} s, guards included")


def budget():
    data = tomllib.loads((CORE / "lakefile.toml").read_text(encoding="utf-8"))
    libs = {l.get("name"): l.get("weakLeanArgs") for l in data.get("lean_lib", [])}
    ok = (data.get("weakLeanArgs") == ["-M4096", "-DElab.async=true", "-DmaxHeartbeats=100000"]
          and libs == {"Core": ["-j12", "-DmaxErrors=0", "-M8192"], "CoreModules": ["-j2"]})
    return say("budget", GREEN if ok else RED, f"package {data.get('weakLeanArgs')}, libraries {libs}")


def times(log):
    built = [(seconds(t), m) for m, t in re.findall(r"Built (Core[\w.]*)[^(\n]*\(([^)\n]+)\)", "".join(log))]
    over = [f"{m}: {s:.0f} s" for s, m in sorted(built, reverse=True) if s > (ROOT_LIMIT if m == "Core" else LIMIT)]
    slow = [f"finding: {m}: {s:.0f} s" for s, m in sorted(built, reverse=True) if s > TARGET and m != "Core"]
    modules = len(list(CORE.glob("Core/**/*.lean"))) + 1
    if len({m for _, m in built}) < modules:
        return say("times", UNMEASURED, f"only {len({m for _, m in built})} of {modules} modules have a time")
    return say("times", RED if over else GREEN, f"{modules} modules, {len(slow)} above {TARGET} s, "
               f"{len(over)} above the limit", over or slow)


def goal():
    probe = CORE / ".lake" / "acceptance" / "Goal.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("import Core\n" + "".join(f"example : {t} := @{g}\n#print axioms {g}\n" for g, t in GOALS.items()),
                     encoding="utf-8")
    rc, out = run(["lake", "env", "lean", str(probe)], 1800)
    if rc in (124, 127): return say("goal", UNMEASURED, out.strip()[-200:])
    found = {n: {x.strip() for x in a.split(",")} for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)}
    bad = [g for g in GOALS if found.get(g) != AXIOMS]
    whole = any(t.startswith("Gabbro.Core.Goal.GabbroGoal ") for t in GOALS.values())
    return say("goal", RED if rc or bad else GREEN, f"{len(GOALS) - len(bad)} of {len(GOALS)} theorems on the three standard "
               f"axioms; GabbroGoal is {'proved' if whole else 'NOT proved yet, NonVacuous is open'}",
               [f"{g} : {t}" for g, t in GOALS.items()] + [l[:300] for l in out.splitlines() if "error" in l])


def recheck():
    """The export streams through a FIFO, so no file of several gigabytes is written."""
    rc, pre = run(["lean", "--print-prefix"], 120)
    tools = pathlib.Path(pre.strip().splitlines()[-1]) / "bin" if rc == 0 and pre.strip() else None
    if tools is None or not (tools / "con-leche").exists() or not (tools / "leanexport").exists():
        return say("recheck", UNMEASURED, "con-leche or leanexport is missing from the toolchain")
    fifo = CORE / ".lake" / "acceptance" / "core.ndjson"
    fifo.parent.mkdir(parents=True, exist_ok=True)
    fifo.unlink(missing_ok=True)
    os.mkfifo(fifo)
    try:
        with open(fifo.with_name("export.err"), "w") as err:
            export = subprocess.Popen(["sh", "-c", f'exec lake env "{tools / "leanexport"}" Core > "{fifo}"'],
                                      cwd=CORE, env=ENV, stderr=err)
            rc, out = run([str(tools / "con-leche"), "--verified", "--jobs=4", str(fifo)], 3600)
            try: erc = export.wait(timeout=600)
            except subprocess.TimeoutExpired: export.kill(); erc = 124
    finally:
        fifo.unlink(missing_ok=True)
    n = re.findall(r"accepted (\d+) declarations \(--verified\)", out)
    if 124 in (rc, erc): return say("recheck", UNMEASURED, f"time limit, export rc={erc}, con-leche rc={rc}")
    ok = rc == 0 and erc == 0 and bool(n) and int(n[-1]) > 0
    return say("recheck", GREEN if ok else RED, f"{n[-1]} declarations accepted" if ok else
               f"export rc={erc}, con-leche rc={rc}: {out.strip()[-200:]}")


def main():
    start, log, skip = time.time(), [], "--no-build" in sys.argv
    print("== Acceptance of core/ ==", flush=True)
    if not (CORE / "lakefile.toml").is_file():
        print("== NOT MEASURED: core/ is missing =="); return UNMEASURED
    first = [] if skip else [build(log)]
    if first and first[0] != GREEN:
        print(f"== Acceptance: {('GREEN', 'RED', 'NOT MEASURED')[first[0]]}; the other stages were not measured =="); return first[0]
    results = first + [budget()] + ([] if skip else [times(log)]) + [goal(), recheck()]
    verdict = RED if RED in results else max(results)
    print(f"== Acceptance: {('GREEN', 'RED', 'NOT MEASURED')[verdict]} ({time.time() - start:.0f} s) ==")
    return verdict


if __name__ == "__main__":
    sys.exit(main())
