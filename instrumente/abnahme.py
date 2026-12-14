#!/usr/bin/env python3
"""Acceptance: the guardian of the Lean model `core/` (`pruefe-lean.py`).

    ./instrumente/abnahme.py

Exit 0 only when the guardian is green. A guardian that could not measure (exit 2) is not green, and
`abnahme` says so; what stands behind an abort was NOT measured."""
import pathlib, subprocess, sys, time

W = pathlib.Path(__file__).resolve().parent


def main():
    t = time.time()
    rc = subprocess.call([sys.executable, str(W / "pruefe-lean.py")])
    verdict = "GREEN" if rc == 0 else "RED" if rc == 1 else "NOT MEASURED"
    print(f"\n== Acceptance: {verdict} (pruefe-lean.py, {time.time() - t:.1f} s) ==")
    return 0 if rc == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
