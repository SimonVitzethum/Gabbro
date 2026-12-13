#!/usr/bin/env python3
"""Guardian 1 of 2 -- the Lean model (`grammatik/`), the stage-0 compiler (`stage0/`) and the runner (`stage0/runner/`).

    ./instrumente/pruefe-lean.py [--ohne-bau]

Stages (each prints what it measured; a stage that cannot run is NOT a pass):
  1. `lake build` of `grammatik/nativefloat/` and `grammatik/` -- shared adapters and every model module build.
  2. `NachpruefungZiel.lean` -- `gabbro_ziel` (and its siblings) depend on exactly
     `propext`, `Classical.choice`, `Quot.sound`.
  3. No `sorry`, `admit`, `native_decide`, `bv_decide`, `ofReduceBool`, `sorryAx`, `unsafe` in Lean code (comments
     stripped) and no `axiom` outside `teile/kein-sorry-allowlist.txt`.
  4. Layout: no folder holds more than 20 entries (`teile/lean-layout.py --check`).
  4b. Module: every tracked Lean file except `lakefile.lean` starts with `module` (owner rule 2026-11-01).
  4d. Lakefile budget: `core/lakefile.toml` carries exactly the pinned elaboration budget
      arguments (`-DmaxHeartbeats=100000` and the memory bounds per library), so the
      heartbeat policy of PERFECT-MODEL §6.8 is checked, not only reviewed.
  4c. Roots: every tracked Lean file of grammatik/ and stage0/ (with the nested packages grammatik/nativefloat/ and stage0/runner/) is imported, directly or not, by a
     package root, an executable root or a `Nachpruefung` file; tool entry points with a `main` are counted apart.
  7. Stage 0 (`stage0/`, PLAN-SELF-HOSTING.md §2): `lake build` of the package (library and the executable
     `stage0`); stage 3 covers its Lean files too. Then every probe `stage0/proben/NAME.gab` runs through the
     compiler to IR, then through the assembly runner on `NAME.ein` (written after `NAME.warte` seconds when
     that file exists); the runner must print exactly `NAME.aus` with exit code 0.
     `stage0/Nachpruefung/Teil*.lean`: the lowering's theorems (`bild_ok_u`, `lowS_ok`, ...) depend on exactly the three
     standard axioms.
  8. The verified x86-64 runner (`stage0/runner/`, PLAN-SELF-HOSTING.md §2.2): `lake build` of the package;
     `Nachpruefung.lean` -- `runner_tso`, `runner_sc`, `runner_mt`, the memory models, the file facts, the witness and `decode_enc`
     depend on exactly the three standard axioms; then `teile/runner-cpu.py` on this processor: the runner binary runs the probe images with
     the IR semantics' output and exit code, the differential tests of the x86-64 model (every instruction form,
     every flag the model defines) show no difference, and every instruction the model says faults ends its
     program with the named signal. Stage 3 covers the package's Lean files too.
  6. Coverage of the register by the program generator (`Gen/Abdeckung/`): `lake build gen-abdeckung`, then the
     native driver generates every program of the family up to the reference bounds and fails (exit 1) on a
     register member that no valid and no single-fault program contains and that is not a declared known gap
     (`bekannteLuecken`), or on a declared gap that is covered (the list is exact).
  9. con-leche: the export of `core/` (module `Core` with its import closure) is rechecked by the external
     checker con-leche (shipped with the toolchain) in `--verified` mode, proved never to accept a theorem
     of type `False`; only its exit 0 with a positive count of accepted declarations passes.

Exit 0 green, 1 red, 2 nothing measured. `--ohne-bau` skips stage 1 (the other stages read
the existing build state)."""
import os, pathlib, re, subprocess, sys

W = pathlib.Path(__file__).resolve().parent.parent
G = W / "grammatik"
S0 = W / "stage0"
RN = S0 / "runner"
NF = G / "nativefloat"
ENV = {**os.environ, "LC_ALL": "C"}
ENV.pop("ELAN_TOOLCHAIN", None)
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
VERBOTEN = re.compile(r"\b(sorry|admit|native_decide|bv_decide|ofReduceBool|sorryAx|unsafe)\b")
AXIOM = re.compile(r"^\s*axiom\s+([A-Za-z0-9_.']+)", re.M)


def lauf(cmd, cwd, frist):
    try:
        p = subprocess.run(cmd, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=frist)
        return p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 124, f"Frist {frist} s ueberschritten"


def ohne_kommentare(t):
    out, i, tiefe = [], 0, 0
    while i < len(t):
        if t.startswith("/-", i): tiefe += 1; i += 2
        elif tiefe and t.startswith("-/", i): tiefe -= 1; i += 2
        elif tiefe: i += 1
        elif t.startswith("--", i):
            j = t.find("\n", i); i = len(t) if j < 0 else j
        else: out.append(t[i]); i += 1
    return "".join(out)


def stufe_bau():
    results = []
    for project in (NF, G):
        rc, out = lauf(["lake", "build"], project, 3600)
        jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", out)
        ok = rc == 0 and bool(jobs)
        print(f"  1 bau:     {'ok' if ok else 'ROT'} ({project.name}: "
              f"{jobs[-1] + ' Jobs' if jobs else out.strip().splitlines()[-1:]})")
        results.append(ok)
    return all(results)


def stufe_axiome():
    rc, out = lauf(["lake", "env", "lean", "NachpruefungZiel.lean"], G, 900)
    zeilen = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    ziel = [z for z in zeilen if z[0].endswith(".gabbro_ziel")]
    schlecht = [n for n, a in zeilen if not {x.strip() for x in a.split(",") if x.strip()} <= STANDARD]
    ok = rc == 0 and bool(ziel) and not schlecht
    print(f"  2 axiome:  {'ok' if ok else 'ROT'} ({len(zeilen)} Saetze, gabbro_ziel {'gefunden' if ziel else 'FEHLT'}, "
          f"{len(schlecht)} mit fremden Axiomen{': ' + ', '.join(schlecht) if schlecht else ''})")
    return ok


def stufe_sorry():
    erlaubt = {l.split()[1] for l in (W / "instrumente/teile/kein-sorry-allowlist.txt").read_text().splitlines()
               if l.strip() and not l.startswith("#")}
    n, befunde = 0, []
    # RN and NF lie inside S0 and G: the set keeps each nested file once.
    # core/ joins the scan except Core/Waechter: the guard modules mention the forbidden
    # names themselves (their forbidden-token lists), and the Lean guard audits them.
    core_files = {f for f in (W / "core").rglob("*.lean") if "Waechter" not in f.parts}
    for f in sorted(set(G.rglob("*.lean")) | set(S0.rglob("*.lean")) | core_files):
        if ".lake" in f.parts: continue
        code = ohne_kommentare(f.read_text(encoding="utf-8"))
        n += 1
        for m in VERBOTEN.finditer(code):
            befunde.append(f"{f.relative_to(W)}: {m.group(1)}")
        for m in AXIOM.finditer(code):
            if m.group(1) not in erlaubt: befunde.append(f"{f.relative_to(W)}: axiom {m.group(1)}")
    print(f"  3 sorry:   {'ok' if n and not befunde else 'ROT'} ({n} Dateien, {len(befunde)} Verstoesse)")
    for b in befunde[:10]: print("     ", b)
    return n > 0 and not befunde


def stufe_module():
    """Owner rule 2026-11-01: every Lean source file (not `lakefile.lean`) is a `module`."""
    names = subprocess.run(["git", "ls-files", "*.lean"], cwd=W, capture_output=True, text=True).stdout.split()
    files = [n for n in names if pathlib.Path(n).name != "lakefile.lean"]
    schlecht = [n for n in files if not re.match(r"\s*module\b", ohne_kommentare((W / n).read_text(encoding="utf-8")))]
    print(f"  4b module: {'ok' if files and not schlecht else 'ROT'} ({len(files) - len(schlecht)} of {len(files)} Lean files are modules)")
    for n in schlecht[:10]: print("     not a module:", n)
    return bool(files) and not schlecht


def stufe_lakefile(pfad=None):
    """Stage 4d: the elaboration budget of `core/` is pinned in its lakefile, which no Lean
    source audit can see: exactly `-M4096 -DElab.async=true -DmaxHeartbeats=100000` for the
    package and `-M8192` for the root library (PERFECT-MODEL §6.8)."""
    import tomllib
    path = pfad or (W / "core" / "lakefile.toml")
    try:
        data = tomllib.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    except Exception as e:
        print(f"  4d lakefile: ROT (unreadable: {e})")
        return False
    libs = {l.get("name"): l.get("weakLeanArgs") for l in data.get("lean_lib", [])}
    ok = (data.get("weakLeanArgs") == ["-M4096", "-DElab.async=true", "-DmaxHeartbeats=100000"]
          and libs.get("Core") == ["-j12", "-DmaxErrors=0", "-M8192"]
          and libs.get("CoreModules") == ["-j2"])
    print(f"  4d lakefile: {'ok' if ok else 'ROT'} (package {data.get('weakLeanArgs')}, "
          f"Core {libs.get('Core')}, CoreModules {libs.get('CoreModules')})")
    return ok


WURZELN = ["Grammatik", "Grammatik.Gen.Abdeckung.Lauf", "Nachpruefung", "NachpruefungZiel",
           "Stage0", "Stage0.Haupt", "Nachpruefung.Teil1", "Nachpruefung.Teil2",
           "Runner", "Runner.Haupt", "NativeFloat", "Core"]
PAKETE = ["grammatik", "stage0", "stage0/runner", "grammatik/nativefloat", "core"]
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.+)$", re.M)


def stufe_wurzeln():
    """Every tracked Lean file of the bundled packages (grammatik, stage0, core) is reached from a root that the package build or this guardian
    compiles (finding 2026-11-15: unreached modules are never built). A tool entry point with a `main` is listed,
    not failed: it is run, not imported."""
    def datei(m, paket=None):
        for p in ([paket] if paket else PAKETE):
            f = W / p / (m.replace(".", "/") + ".lean")
            if f.is_file(): return f
        return None
    # `Nachpruefung` exists in grammatik/, stage0/ and stage0/runner/: each package's copy is a root of its own
    start = [f for m in WURZELN for p in PAKETE if (f := datei(m, p))]
    gesehen, offen = set(start), list(start)
    while offen:
        f = offen.pop()
        for zeile in IMPORT.findall(ohne_kommentare(f.read_text(encoding="utf-8"))):
            for m in zeile.split():
                g = datei(m)
                if g and g not in gesehen: gesehen.add(g); offen.append(g)
    names = sorted(set(subprocess.run(["git", "ls-files", *[f"{p}/*.lean" for p in PAKETE]], cwd=W,
                                      capture_output=True, text=True).stdout.split()))
    files = [W / n for n in names if pathlib.Path(n).name != "lakefile.lean"]
    rest = [f for f in files if f not in gesehen]
    werkzeug = [f for f in rest if re.search(r"^def main\b", f.read_text(encoding="utf-8"), re.M)]
    waisen = [f for f in rest if f not in werkzeug]
    print(f"  4c roots:  {'ok' if files and not waisen else 'ROT'} ({len(files) - len(rest)} of {len(files)} Lean files "
          f"reached from a root, {len(werkzeug)} tool entry points, {len(waisen)} unreached)")
    for f in waisen[:10]: print("     unreached:", f.relative_to(W))
    return bool(files) and not waisen


def stufe_layout():
    rc, out = lauf([sys.executable, str(W / "instrumente/teile/lean-layout.py"), "--check"], W, 300)
    print(f"  4 layout:  {'ok' if rc == 0 else 'ROT'} ({out.strip().splitlines()[-1] if out.strip() else ''})")
    return rc == 0


ABDECKUNG_GRENZEN = ["7", "7", "5", "7:6:6:4"]   # bodies/skeletons up to 7, one change up to 5; member 7 (registers only): 6/6/4


def stufe_abdeckung():
    rc, out = lauf(["lake", "build", "gen-abdeckung"], G, 3600)
    exe = G / ".lake/build/bin/gen-abdeckung"
    if rc != 0 or not exe.exists():
        print("  6 abdeckung: ROT (the driver does not build)\n", out[-600:])
        return False
    rc, out = lauf([str(exe), str(W / "dokumente/llvm-modelldeckung.tsv"), *ABDECKUNG_GRENZEN], G, 3600)
    zeilen = [z for z in out.splitlines() if z.startswith(("register members", "valid programs", "cells"))]
    print(f"  6 abdeckung: {'ok' if rc == 0 else 'ROT'} ({'; '.join(zeilen)})")
    if rc != 0:
        for z in out.splitlines()[-3:]: print("     ", z[:400])
    return rc == 0


def stufe_stage0():
    if not S0.is_dir():
        print("  7 stage0:  ROT (stage0/ fehlt)")
        return False
    rc, out = lauf(["lake", "build"], S0, 3600)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", out)
    ok = rc == 0 and bool(jobs)
    print(f"  7 stage0:  {'ok' if ok else 'ROT'} ({jobs[-1] + ' Jobs' if jobs else out.strip().splitlines()[-1:]})")
    if not ok:
        return False
    exe = S0 / ".lake/build/bin/stage0"
    proben = sorted((S0 / "proben").glob("*.gab"))
    falsch = []
    # the axiom script is split into stand-alone parts (every Lean file below 500 lines)
    rc, out = 0, ""
    teile = sorted((S0 / "Nachpruefung").glob("Teil*.lean"), key=lambda f: int(f.stem[4:]))
    # the witnesses the script imports are not all in the default target: build them first
    ziele = sorted({m for f in teile for m in re.findall(r"^(?:public )?import (Stage0\S*)", f.read_text(), re.M)})
    if ziele:
        r, o = lauf(["lake", "build", *ziele], S0, 3600)
        rc, out = rc or r, out + o
    for teil in teile:
        r, o = lauf(["lake", "env", "lean", str(teil.relative_to(S0))], S0, 1800)
        rc, out = rc or r, out + o
    zeilen = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    schlecht = [n for n, a in zeilen if not {x.strip() for x in a.split(",") if x.strip()} <= STANDARD]
    satz = any(n.endswith(".bild_ok_u") for n, _ in zeilen)
    ok_ax = rc == 0 and satz and len(zeilen) >= 13 and not schlecht
    print(f"  7 senke:   {'ok' if ok_ax else 'ROT'} ({len(zeilen)} Saetze, bild_ok_u "
          f"{'gefunden' if satz else 'FEHLT'}, {len(schlecht)} mit fremden Axiomen)")
    kratz = S0 / ".lake" / "ir"
    kratz.mkdir(parents=True, exist_ok=True)
    rc, out = lauf(["lake", "exe", "runner", str(kratz)], RN, 3600)
    runner = kratz / "runner"
    if rc != 0 or not runner.exists():
        print(f"  7 proben:  ROT (runner binary not written: {out.strip()[-200:]})")
        return False
    else:
        runner.chmod(0o755)
        for gab in proben:
            img = kratz / ("io-" + gab.stem + ".img")
            q = subprocess.run([str(exe), "--ir", str(gab), str(img)], cwd=S0, env=ENV,
                               capture_output=True, timeout=600)
            if q.returncode != 0:
                falsch.append(f"{gab.name}: compilation failed: {(q.stdout + q.stderr)[:200]!r}")
                continue
            ein = gab.with_suffix(".ein").read_bytes()
            warte = gab.with_suffix(".warte")
            p = subprocess.Popen([str(runner), str(img)], cwd=kratz, env=ENV,
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            try:
                if warte.exists():
                    try:
                        p.wait(timeout=float(warte.read_text()))
                    except subprocess.TimeoutExpired:
                        pass
                aus, err = p.communicate(ein, timeout=600)
            except subprocess.TimeoutExpired:
                p.kill()
                aus, err = p.communicate()
            if p.returncode != 0 or aus != gab.with_suffix(".aus").read_bytes():
                falsch.append(f"{gab.name} (rc {p.returncode}: {(aus + err)[:200]!r})")
    print(f"  7 proben:  {'ok' if proben and not falsch else 'ROT'} ({len(proben) - len(falsch)} of {len(proben)})")
    for f in falsch: print("     ", f)
    return bool(proben) and not falsch and ok_ax


RUNNER_FAELLE = "20000"


def stufe_runner():
    if not RN.is_dir():
        print("  8 runner:  ROT (stage0/runner/ fehlt)")
        return False
    rc, out = lauf(["lake", "build"], RN, 3600)
    jobs = re.findall(r"Build completed successfully \((\d+) jobs\)", out)
    if rc != 0 or not jobs:
        print(f"  8 runner:  ROT (build: {out.strip().splitlines()[-1:]})")
        return False
    rc, out = lauf(["lake", "env", "lean", "Nachpruefung.lean"], RN, 1800)
    zeilen = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    schlecht = [n for n, a in zeilen if not {x.strip() for x in a.split(",") if x.strip()} <= STANDARD]
    satz = any(n.endswith(".runner_tso") for n, _ in zeilen)
    ok_ax = rc == 0 and satz and len(zeilen) >= 10 and not schlecht
    print(f"  8 runner:  {'ok' if ok_ax else 'ROT'} ({jobs[-1]} Jobs, {len(zeilen)} Saetze, runner_tso "
          f"{'gefunden' if satz else 'FEHLT'}, {len(schlecht)} mit fremden Axiomen)")
    kratz = RN / ".lake" / "cpu"
    rc, out = lauf([sys.executable, str(W / "instrumente/teile/runner-cpu.py"), str(RN / ".lake/build/bin/runner"),
                    str(kratz), RUNNER_FAELLE], RN, 3600)
    letzte = [z for z in out.splitlines() if z.startswith("runner-cpu:")]
    print(f"  8 cpu:     {'ok' if rc == 0 else 'ROT'} ({letzte[-1] if letzte else out.strip()[-200:]})")
    if rc != 0:
        for z in letzte[:10]: print("     ", z[:300])
    return ok_ax and rc == 0


KERN = W / "core"


def stufe_leche():
    """Stage 9: the export of `core/` (module `Core` and its whole import closure, Mathlib included) is
    rechecked by con-leche in its verified mode, the external checker proved in Lean never to accept a
    theorem of type `False`. The export streams through a FIFO, so no multi-GB file is written."""
    if not KERN.is_dir():
        print("  9 leche:   ROT (core/ fehlt)")
        return False
    rc, pre = lauf(["lean", "--print-prefix"], KERN, 120)
    bin_ = pathlib.Path(pre.strip().splitlines()[-1]) / "bin" if rc == 0 and pre.strip() else None
    if bin_ is None or not (bin_ / "con-leche").exists() or not (bin_ / "leanexport").exists():
        print(f"  9 leche:   ROT (con-leche/leanexport fehlen in der Toolchain: {pre.strip()[-200:]})")
        return False
    kratz = KERN / ".lake" / "leche"
    kratz.mkdir(parents=True, exist_ok=True)
    fifo = kratz / "core.ndjson"
    if fifo.exists() or fifo.is_fifo(): fifo.unlink()
    os.mkfifo(fifo)
    try:
        with open(kratz / "export.err", "w") as err:
            exp = subprocess.Popen(["sh", "-c", f'exec lake env "{bin_ / "leanexport"}" Core > "{fifo}"'],
                                   cwd=KERN, env=ENV, stderr=err)
            rc, out = lauf([str(bin_ / "con-leche"), "--verified", "--jobs=4", str(fifo)], KERN, 3600)
            try: erc = exp.wait(timeout=600)
            except subprocess.TimeoutExpired: exp.kill(); erc = 124
    finally:
        fifo.unlink(missing_ok=True)
    n = re.findall(r"accepted (\d+) declarations \(--verified\)", out)
    ok = rc == 0 and erc == 0 and bool(n) and int(n[-1]) > 0
    print(f"  9 leche:   {'ok' if ok else 'ROT'} (export rc={erc}, con-leche rc={rc}, "
          f"{n[-1] + ' Deklarationen' if n else out.strip()[-200:]})")
    return ok


def main():
    if not G.is_dir(): print("ABBRUCH: grammatik/ fehlt -- nichts gemessen"); return 2
    print("== Wächter 1: Lean-Modell ==")
    stufen = ([] if "--ohne-bau" in sys.argv else [stufe_bau]) + [stufe_axiome, stufe_sorry, stufe_layout, stufe_module, stufe_lakefile, stufe_wurzeln, stufe_abdeckung, stufe_stage0, stufe_runner, stufe_leche]
    erg = [s() for s in stufen]
    print("== LEAN:", "GRUEN" if all(erg) else "ROT", "==")
    return 0 if all(erg) else 1


if __name__ == "__main__":
    sys.exit(main())
