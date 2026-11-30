module

public import Core.Ast.LowLevel.Exec.Timing.Meaning
public import Core.Beobachtung.SchrankenB8Zeit

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Beobachtung
open Gabbro.Core.Text
open Gabbro.Core.Katalog.Rows

/-- Every timing form prints to exactly its canonical token production. -/
def TimingPrintAussage : Prop :=
  ∀ (form : TimingForm) (tree : TimingTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a point, a body or an else handler: every
    elaborated instruction is exactly the name looked up in the arrival scope. -/
def TimingElaborateAussage : Prop :=
  ∀ (form : TimingForm) (tree : TimingTree form) (scope : TimingScope) (op : TimingInstruction),
    elaborateTiming scope tree = some op → TimingElaborationResult tree scope op

/-- A relative wait returns no earlier than its written duration. A clock that
    does not answer takes the explicit else channel with an unchanged clock. -/
def WaitAtLeastMeaningAussage : Prop :=
  ∀ s duration handler outcome,
    waitAtLeastFrame s duration handler = some outcome →
      (outcome.2 = .waitAtLeast duration ∧ duration ≤ outcome.1.cycle - s.cycle) ∨
        (outcome.2 = .waitAtLeastElse handler ∧ outcome.1 = s)

/-- An absolute wait returns no earlier than its named point. -/
def WaitUntilMeaningAussage : Prop :=
  ∀ s point handler outcome,
    waitUntilFrame s point handler = some outcome →
      (outcome.2 = .waitUntil point ∧ point ≤ outcome.1.cycle) ∨
        (outcome.2 = .waitUntilElse handler ∧ outcome.1 = s)

/-- The lower-bound forms have a reachable instance that reaches the bound. -/
def WaitAtLeastErfuellbarAussage : Prop :=
  ∃ s duration handler outcome,
    waitAtLeastFrame s duration handler = some outcome ∧
      outcome.2 = .waitAtLeast duration ∧ duration ≤ outcome.1.cycle - s.cycle

def WaitUntilErfuellbarAussage : Prop :=
  ∃ s point handler outcome,
    waitUntilFrame s point handler = some outcome ∧
      outcome.2 = .waitUntil point ∧ point ≤ outcome.1.cycle

/-- The checker decision is sound and complete: an admitted body is unblocked and
    bounded, and every blocked body is refused. -/
def TimedAdmissibleAussage : Prop :=
  ∀ deadline body,
    timedBodyAdmissible deadline body = true →
      timedBlocked body = false ∧ timedCost body ≤ deadline

def TimedRefusalAussage : Prop :=
  ∀ deadline body,
    timedBlocked body = true → timedBodyAdmissible deadline body = false

def TimedCostAppendAussage : Prop :=
  ∀ first second, timedCost (first ++ second) = timedCost first + timedCost second

/-- A decided in-time block stays within the deadline; a late block takes the
    else channel, either because the clock did not answer or because the
    end-of-block check found the deadline exceeded. -/
def TimedOnTimeAussage : Prop :=
  ∀ s deadline body handler outcome,
    timedCoreFrame s deadline body handler = some outcome →
      outcome.2 = .timedOnTime deadline →
      outcome.1.cycle = s.cycle + timedCost body ∧ timedCost body ≤ deadline

def TimedLateAussage : Prop :=
  ∀ s deadline body handler outcome,
    timedCoreFrame s deadline body handler = some outcome →
      outcome.2 = .timedLate deadline handler →
      outcome.2.channel = some handler ∧
        (outcome.1 = s ∨ deadline < outcome.1.cycle - s.cycle)

/-- The checker decision closes through the existing time-bound model: an admitted
    body opens a fresh mark that meets its declared bound, and the fallback mark of
    a missed deadline admits the late channel under a wider hardware row. -/
def TimedBoundsAussage : Prop :=
  ∀ deadline body,
    timedBodyAdmissible deadline body = true →
      timedCost body ≤ deadline ∧
        ZeitInSchranken (some (timedCost body)) (timedDeclaration deadline) .rumpf 0 0
          (fun i => i) (fun _ => 0)

/-- Admission supplies the body's cost bound: the declared cost meets the deadline,
    so the time consumed up to a cut at that cost lies inside the existing bound
    model. The late channel is taken exactly when the clock did not answer or the
    duration actually exceeded the deadline; both directions are decided. -/
def TimedLateBoundsAussage : Prop :=
  ∀ deadline body,
    timedBodyAdmissible deadline body = true →
      timedCost body ≤ deadline ∧
      ZeitInSchranken (some deadline) (timedDeclaration deadline)
        .rumpf 0 (timedCost body) (fun i => i) (fun _ => 0) ∧
      (∀ s handler,
        (∃ outcome, timedCoreFrame s deadline body handler = some outcome ∧
          outcome.2 = .timedLate deadline handler) ↔
          s.clockOk = false ∨ deadline < timedCost body)

/-- Non-degeneracy: an admitted body runs on time, a clock without an answer takes
    `else late`, and a blocked body is refused by the checker decision. -/
def TimedCoreErfuellbarAussage : Prop :=
  ∃ s deadline body handler outcome,
    timedBodyAdmissible deadline body = true ∧
      timedCoreFrame s deadline body handler = some outcome ∧
      outcome.2 = .timedOnTime deadline

def TimedLateErfuellbarAussage : Prop :=
  ∃ s deadline body handler outcome,
    timedCoreFrame s deadline body handler = some outcome ∧
      outcome.2 = .timedLate deadline handler ∧ outcome.2.channel = some handler

def TimedRefusalErfuellbarAussage : Prop :=
  ∃ deadline body,
    timedBlocked body = true ∧ timedBodyAdmissible deadline body = false ∧
      timedCoreFrame ⟨0, true, 0⟩ deadline body 0 = none

/-- Time protection (§4.21, B41): the late channel of a timed block depends only on
    the clock and body of the acting core. Two states that differ in sibling-core
    identity but agree on the clock therefore take the same channel. -/
def TimedIsolationAussage : Prop :=
  ∀ deadline body handler first second,
    first.cycle = second.cycle → first.clockOk = second.clockOk →
      ((TimingInstruction.timedCore deadline body handler).evaluate first).map Prod.snd =
        ((TimingInstruction.timedCore deadline body handler).evaluate second).map Prod.snd

def TimedIsolationErfuellbarAussage : Prop :=
  ∃ first second deadline body handler,
    first ≠ second ∧ first.cycle = second.cycle ∧ first.clockOk = second.clockOk ∧
      ((TimingInstruction.timedCore deadline body handler).evaluate first).map Prod.snd =
        ((TimingInstruction.timedCore deadline body handler).evaluate second).map Prod.snd

/-- The core-scheduling row of B41 and an admitted timed body hold jointly. -/
def TimedB41JointAussage : Prop :=
  ∃ (iso : Domain → Domain → Bool) (plan : CoreSchedulePlan),
    CoreSchedulePlanWohlgeformtAussage plan ∧ CoreScheduled iso plan.assign ∧
      ∃ body, timedBlocked body = false ∧ timedBodyAdmissible 4 body = true

def WaitAtLeastAussage : Prop :=
  TimingPrintAussage ∧ WaitAtLeastMeaningAussage ∧ WaitAtLeastErfuellbarAussage

def WaitUntilAussage : Prop :=
  TimingPrintAussage ∧ WaitUntilMeaningAussage ∧ WaitUntilErfuellbarAussage

def TimedCoreAussage : Prop :=
  TimingPrintAussage ∧ TimedAdmissibleAussage ∧ TimedRefusalAussage ∧ TimedCostAppendAussage ∧
    TimedOnTimeAussage ∧ TimedLateAussage ∧
    TimedBoundsAussage ∧ TimedLateBoundsAussage ∧
    TimedCoreErfuellbarAussage ∧ TimedLateErfuellbarAussage ∧
    TimedRefusalErfuellbarAussage ∧ TimedIsolationAussage ∧
    TimedIsolationErfuellbarAussage ∧ TimedB41JointAussage

def TimingAussage : Prop :=
  WaitAtLeastAussage ∧ WaitUntilAussage ∧ TimedCoreAussage ∧ TimingElaborateAussage

end Gabbro.Core.Ast.LowLevel.Timing
