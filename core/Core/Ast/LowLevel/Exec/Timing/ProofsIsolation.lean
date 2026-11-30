module

public import Core.Ast.LowLevel.Exec.Timing.ProofsTimed

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Beobachtung
open Gabbro.Core.Katalog.Rows

/-- The channel of a timed block reads only the cycle and clock availability of the
    acting core. Sibling identity and all other state are irrelevant. -/
private theorem timedCoreFrame_result_eq (deadline : Nat) (body : List TimedOp) (handler : Nat)
    (first second : TimingState) (hcycle : first.cycle = second.cycle)
    (hclock : first.clockOk = second.clockOk) :
    (timedCoreFrame first deadline body handler).map Prod.snd =
      (timedCoreFrame second deadline body handler).map Prod.snd := by
  simp only [timedCoreFrame, readClock]
  rw [hcycle, hclock]
  cases ha : timedBodyAdmissible deadline body with
  | false =>
      simp only [ha, reduceIte]
  | true =>
      cases hc : (if second.clockOk = true then some second.cycle else none) with
      | none =>
          simp only [ha, hc, Bool.true_eq_false, reduceIte, Option.map]
      | some start =>
          by_cases hle : start + timedCost body ≤ start + deadline
          · simp only [ha, hc, Bool.true_eq_false, hle, reduceIte, Option.map]
          · simp only [ha, hc, Bool.true_eq_false, hle, reduceIte, Option.map]

theorem timed_isolation : TimedIsolationAussage := by
  intro deadline body handler first second hcycle hclock
  simp only [TimingInstruction.evaluate]
  exact timedCoreFrame_result_eq deadline body handler first second hcycle hclock

theorem timed_isolation_erfuellbar : TimedIsolationErfuellbarAussage := by
  refine ⟨⟨5, false, 0⟩, ⟨5, false, 1⟩, 3, [.plain 2], 9, ?_, rfl, rfl, ?_⟩
  · intro h
    have hc : (0 : Nat) = 1 := congrArg TimingState.core h
    omega
  · simp only [TimingInstruction.evaluate]
    exact timedCoreFrame_result_eq 3 [.plain 2] 9 ⟨5, false, 0⟩ ⟨5, false, 1⟩ rfl rfl

theorem timed_b41_joint : TimedB41JointAussage := by
  obtain ⟨iso, plan, hwf, siblings, isolated, sched⟩ := coreScheduled_satisfiable
  refine ⟨iso, plan, hwf, sched, [.plain 2], ?_, ?_⟩
  · exact timedPlainUnblocked 2
  · exact timedPlainAdmissible 2 4 (by omega)

end Gabbro.Core.Ast.LowLevel.Timing
