# PLAN-SEED — the seed chain that replaces Stage 0 and GabbroV

*Stage 0 (`stage0/`) and GabbroV (`programmlogik/`) stay on the frozen `grammatik/` package and are never moved
onto `core/`: once `core/` is complete they fall away, and the seed chain below takes their place. No code, no
proof and no package moves from `grammatik/` to `core/`; there is no `transport/` package. The model side is defined
only in [PERFECT-MODEL.md](PERFECT-MODEL.md) §8, which governs wherever this plan differs from it.*

## The chain

| Stage | What it is | Done when |
|---|---|---|
| **Z0** | the seed checker, written in Lean directly over `core/`: it decides `Local` on the reference AST exactly (`checker_correct`, PERFECT-MODEL §3.2), with every refusal explained (`checker_explains`) | every form of the finished model is decided, and the decision agrees with `Local` on every elaborated unit |
| **V0** | the seed program logic, written in Lean directly over `core/`: duty derivation from the one AST and the registry, with the initial proofs of the duties | every duty of every form is derived, and the bridge to the model is proved |
| **Z1** | the first compiler written in Gabbro, compiled by Z0: it emits images covered by the image theorem (PLAN-COMPILER-READY B6 under the image gate of PERFECT-MODEL §8) | an image run exists for every catalogue-conformant start and `Refines` holds on every image run |
| **End compiler** | the compiler written in Gabbro on GIR (MACHINE-IR-PLAN, PLAN-COMPILER-READY C7–C10): every pass proved once, compiling itself | the deployed compiler contains nothing but its compiled sources (C10), for every diversity seed (C13) |

## Rules

- The model comes first: Z0 starts only on the finished model (`core/`, PERFECT-MODEL M12); V0 starts only on Z0; Z1 starts only on V0; the end compiler starts only on Z1. Nothing of a later stage starts its trust-path work before the earlier stage is green.
- Each stage is built directly on `core/`: no stage reuses code or proofs of `stage0/`, `programmlogik/` or `grammatik/`, and no stage imports them.
- The chain carries the R1–R3 obligations of [PLAN-COMPILER-READY.md](PLAN-COMPILER-READY.md) §0 on `core/`: complete forms (Z0/Z1), duty derivation (V0), trusted output (Z1 under B6). R4 stays the low-level part of the model; R5 stays the kernel on the end compiler.
- `grammatik/` stays frozen with its green `gabbro_ziel` as the interim promise until the chain has taken over; then it is removed in one green cutover (PERFECT-MODEL M12) together with `stage0/` and `programmlogik/`.
