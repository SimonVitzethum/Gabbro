# Tests of the model against hardware and attackers

These tests try to refute the model. They run on a real processor or in QEMU and ask machine S
(`core/Core/Trusted/Platform/S`) whether it can do what was observed. A disagreement is a finding about the model. An
agreement is no proof: no statement, proof or guard in `core/` rests on a test, and nothing here belongs to the trusted
base.

| Test | Runs on | Question |
|---|---|---|
| `hardware/litmus.py` | the processor | Does S allow every outcome that two or three racing threads show? |
| `hardware/isa.py` | the processor | Does one instruction change registers, flags and memory as S says? |
| `attacker/qemu.py` | QEMU | Can the attacker of S do what a host, a device or a power cut does to a running program? |

## The model side

`model/` turns S into a program. Every step it takes is proved to be a step of S (`stepExec_sound`, `stepDrain_sound`,
`attack_sound`, `finals_reach`), so it never reports an agreement that S does not have. What it fails to find shows as
an alarm. `gate` names the catalogue row that excludes a step of the environment and `image` its counterpart on the
machines A and B; both name every constructor, so a new step without a row or a counterpart does not compile.

Compile it against a built `core/`, from the folder `core`:

    O=.lake/tests; mkdir -p $O; export LEAN_PATH=$(lake env printenv LEAN_PATH):$PWD/$O
    for f in Machine Attacker Main; do lean -R ../tests/model -o $O/$f.olean -i $O/$f.ilean ../tests/model/$f.lean; done

It reads records from standard input and answers each with one line; `MODEL` below stands for

    lean -R ../tests/model --run ../tests/model/Main.lean

## Running

From the folder `core`:

    python3 ../tests/hardware/litmus.py run --random 300 > run; grep ^litmus run | MODEL > answers
    python3 ../tests/hardware/litmus.py judge run answers

    python3 ../tests/hardware/isa.py run --count 20000 > run; MODEL < run > answers
    python3 ../tests/hardware/isa.py judge run answers

    python3 ../tests/attacker/qemu.py run --rounds 20 > run; grep -v '^#' run | MODEL > answers
    python3 ../tests/attacker/qemu.py judge run answers

Exit `0`: nothing refuted. Exit `1`: a refutation, or nothing measured (the message says which).

## What each test cannot see

- **QEMU** interprets the program. It has no store buffers, caches, speculation or real timing, so memory order and leaks
  are measured on the processor only. It is right for what a host or a device does between two instructions.
- **Rare outcomes:** `litmus.py` counts the allowed outcomes it never saw. They are no finding: S may allow more than one
  processor shows.
- **Not tested:** traps, `clflush`, system calls and the `hash` and `mac` rows; leaks through time, caches and speculation; real persistent memory over a power loss; the machines A and
  B directly.

## What the attack table says

Each line names an attack, the steps of S that do the same and the row that excludes each step. `*` marks rows every
accepted text selects: against such an attack an accepted program is promised nothing, because the platform is assumed to
exclude it. `BEYOND S` marks what an attack changes that S has no step for, with the row that excludes it where one does.
These lines are for a reader to judge; they do not change the exit code.
