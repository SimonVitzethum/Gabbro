module

public import Core.Trusted.Machine

/-
  Catalogue-conformant starts (PERFECT-MODEL §8 step M2): a start the hardware and the loader
  may hand to a program is the empty start — no cell allocated, no word written, no context
  ended, no event recorded, no nonce or key used, no lock held, no answer received or asked,
  every context running in the domain the start declares for it (`dom`, with `startDom` the
  same), context 0 started and every other context not, tickets and lock ranks at their
  initial values, and the durable region exactly the one declared — with the declared domains
  and the declared durable region themselves free. `AdmissibleStart` states this field by
  field over `State`; `admissibleStart_iff` proves it is exactly `State.empty s.dom
  s.durRegion`, and `admissibleStart_empty` that every declared start is admissible, so the
  predicate is neither vacuous nor stronger than the empty start. The model's own starts are
  admissible: `CodeModel.start` is `State.empty` of the text's declared domains and durable
  region by definition (`Goal.Legs2`). That the image a start runs is intact is not part of
  this predicate: it is the platform assumption the goal makes (`Hw.faults` in
  `Platform.Hardware`), listed with the named assumptions in `Goal.Legs`. The skeleton's
  `AdmissibleStart` takes no program or environment argument: a start is the empty start at
  its declared domains and durable region whatever runs from it; the `E`/`H` parameters of the
  goal statement's starts enter with the model `M₀`. It is defined independently of loader
  success, and the loader row of the catalogue states the other half: a loading function that
  drops no legal boot input — every declared start is delivered as the empty start at exactly
  its declared domains and durable region. A loader that drops one is caught by the row, and a
  loader failure at an admissible start stays in scope (`LoaderOk.delivers`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A catalogue-conformant start: the empty start at its declared domains and durable region. -/
def AdmissibleStart (s : State) : Prop :=
  s.cells = (fun _ => none) ∧ s.word = (fun _ => 0) ∧ s.held = (fun _ => []) ∧
  s.ended = (fun _ => false) ∧ s.events = [] ∧ s.elapsed = (fun _ => 0) ∧
  s.noncesSeen = [] ∧ s.keysUsed = [] ∧ s.keysOnce = [] ∧ s.locks = (fun _ => none) ∧
  s.asked = [] ∧ s.marked = [] ∧ s.durable = (fun _ => 0) ∧ s.dirty = [] ∧ s.received = [] ∧
  s.prompted = [] ∧ s.askedBy = [] ∧ s.lockRank = (fun _ => none) ∧ s.secretWrites = [] ∧
  s.written = [] ∧ s.started = (fun c => decide (c = 0)) ∧ s.acquiredAt = (fun _ => 0) ∧
  s.acquiredDom = (fun _ => 0) ∧ s.sharedCells = [] ∧ s.startDom = s.dom ∧
  s.nextTicket = (fun _ => 0) ∧ s.serving = (fun _ => 0) ∧ s.ticket = (fun _ _ => none) ∧
  s.bypass = [] ∧ s.sinceStart = [] ∧ s.revoked = [] ∧ s.creator = (fun _ _ => 0) ∧
  s.spawner = (fun _ => none) ∧ s.forced = [] ∧ s.shapeLab = 0 ∧ s.archElapsed = (fun _ => 0)

/-- The loader row of the catalogue: a loading function from a boot input (the declared
    domains and durable region) to a start, or failure, that drops no legal boot input —
    every declared start is delivered as the empty start at exactly its declared domains and
    durable region. The quantification is over all typed boot inputs; the text-declared ones
    (the `Decl.TextWords` readers) are among them. The skeleton's boot input is only
    (domains, durable region): start assignment and initial outside state (PERFECT-MODEL §2)
    enter with the `E`/`H` parameters. -/
def LoaderOk (load : (Ctx → Domain) → Option (Nat × Nat) → Option State) : Prop :=
  ∀ dom dur, load dom dur = some (State.empty dom dur)

/-- The loader that hands the declared start over unchanged. -/
def canonicalLoader (dom : Ctx → Domain) (dur : Option (Nat × Nat)) : Option State :=
  some (State.empty dom dur)

end Gabbro.Core.Ref
