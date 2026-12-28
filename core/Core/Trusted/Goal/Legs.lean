module

public import Core.Trusted.Code
public import Core.Trusted.Platform.Start
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Reading
public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Ideal
public import Core.Trusted.Runs.Fair
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.Liveness
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Runs.Prob
public import Core.Trusted.Runs.ProbSecure
public import Core.Trusted.Runs.Compose
public import Core.Trusted.Runs.Shared
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Platform.S.Rules
public import Core.Trusted.Runs.OnS
public import Core.Trusted.Axiomatic.FlowB

/-
  The goal. Model = language: elaborated code and checker are computable functions of the text (guard
  refuses a goal theorem over an uncomputed model). Declarations, start domains, releases and selected
  rows are read from the text (`Decl.Text`); accepted programs declare only listed forms. The text fixes
  answer labels, the durable region (crash ends every cell/handle in A/B/S; a durable cell keeps its
  contents when first created and when recreated by its domain/kind with a label flowing from the old), S entry code,
  and allowed domain switches (a switch clears registers). A executes code operationally, B as event graphs without
  A; every leg is stated over A and B alike. For every accepted program and hardware choice the selected
  rows of `catalogue` admit: A runs satisfy all A guarantees and release only where declared; A runs read
  as B executions; B executions satisfy all B guarantees (memory limits, labels, clauses, clearance,
  confinement, hold limits, releases, typed memory); noninterference at every level and probabilistic NI
  over A/B (`Prob`/`ProbB`); ideal refinement (`IdealB`); progress on fair runs (A) and B extension to a
  synchronising step / fair-chain synchronise-wait-end; sequential consistency and clock-free portability;
  determinism up to allocation renaming (`InputAt`); ending/almost-sure/expected bounds, differential
  privacy and guessing bounds under policy-valid adversaries (fresh payloads only with row 17); shares
  within bounded-fair rounds; dual sessions kept where both ends select row 20, no endless cyclic waits
  (`Compose`/`ComposeB`); effects only from naming sites (`Forms`/`Sites`); masked-fault counts honoured.
  S keeps all S-only legs (`S.SGoal`) under contract-keeping OSs and runs as meant (`LegsS.SRealises`).
  `NonVacuous`: every breakable leg is broken by a refused program; every step/event kind occurs
  accepted (except the kinds rows 24–27, 29, 30 and 31 forbid, which accepted texts always select,
  and the kind row 28 forbids for the texts that select it, see below);
  conditional premises are satisfiable accepted. Assumptions are the selected rows plus the tier-3 named
  platform/host duties of PERFECT-MODEL §7 (NOT conjuncts of `GabbroGoal`), except rows 24–27
  (`noUndeclaredAccess`, `residentPrivate`, `noPhysicalObservation`, `noRestore`), which every accepted
  text selects: without a row the matching step occurs on A, B and S (B shows
  undRead/undWrite/undRegRead/copyOut/alias/physObs/physObsCF/restore as events only and undSet
  as a step; S splits undSet/undRip and adds undFlagsRead/undFlagsSet). Row 29 (`stableHw`)
  likewise holds for every accepted text: without it the speculation and fault fields and the duration
  scale may change mid-run (a fault, a register change and buffer sampling are steps then), so no
  selected row is silently switched off. Row 31 (`zeroesFresh`) likewise always: without it a fresh
  allocation's contents are the free memory contents, read at top label while unwritten. Row 28
  (`monotonicClock`) holds for every text that reads the clock: without it a `clockJump` step may move
  the clock backwards; idle passage is represented at act boundaries. Row 30 (`noPartialReset`) holds for every text:
  without it a `resetDev` step resets one started context, program or device, mid-run while the rest runs on, and a warm
  restart (`crashWarm`) leaves device translation caches and queued writes alive. The remaining S/host
  duties are as `LegsS` states the fields and PERFECT-MODEL §7 states the duties. Row 23 is the
  assumption (keyed hash/key store, never a `PlatformOk` premise; PERFECT-MODEL §7). Randomness is
  fresh only under row 17.
-/
@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- What the model of the language supplies: for every program text, the code it elaborates to, and the
    checker, both functions computed from the text. The declarations, the starting domains and the selected
    rows are not supplied by the model: the trusted base reads them from the text itself (`Decl.Text`). -/
structure CodeModel where
  /-- The code a program text elaborates to, before the declared devices are placed. -/
  elaborate : String → Code
  /-- The checker: it decides every program text. -/
  accepts : String → Bool
  /-- The site of the text that each code address performs, if any (`Forms`). -/
  siteOf : String → Nat → Option Nat
  /-- The program rules of the translation to machine S, over forms that are pieces of the text (`S.Rules`). -/
  srules : S.Rules
  /-- The loader of the model: from a code and a boot input to a start state with its entry
      controls, or failure. `GabbroGoal` judges this field (`LoaderOkFreeCtl`): the canonical
      loader delivers every declared start unchanged with the free entry controls. -/
  loadFree : Code → (Ctx → Domain) → Option (Nat × Nat) → (Loc → Nat) →
    Option (State × (Ctx → Ctl)) := Gabbro.Core.Ref.canonicalLoaderFreeCtl
  /-- The memory the image of a program keeps for itself, with base and size, which its file asks the loader for. -/
  ownMemory : String → Option (Nat × Nat) := fun _ => none
  /-- The part of it, counted in words, the image serves every `alloc` of the program from. -/
  pool : String → Option Pool := fun _ => none
  /-- The words of it the image keeps for each lock (`S.SDecl.locks`). -/
  lockMemory : String → List (Nat × Nat × Nat) := fun _ => []

/-- The memory faults of the run `es` stay within the envelope the text declares: at most `k` words fault, each as often
    as it likes. A text without an envelope selects row 3, so its runs have no fault. -/
def WithinEnvelope (d : Decl) (es : List (Option CEv)) : Prop :=
  ∀ k pt, d.faults = some (k, pt) → ∃ ls : List Nat, ls.length ≤ k ∧ ∀ l v, some (.env (.fault l v)) ∈ es → l ∈ ls
/-- `WithinEnvelope` for an execution of B. -/
def WithinEnvelopeB (d : Decl) (x : Execution) : Prop := ∀ k pt, d.faults = some (k, pt) → x.FaultsAtMost k
/-- The executions of `E` within the envelope `d` declares: what the legs over a set of executions of B range over. -/
def InEnvelopeB (d : Decl) (E : Execution → Prop) : Execution → Prop := fun x => E x ∧ WithinEnvelopeB d x
end Gabbro.Core.Goal
