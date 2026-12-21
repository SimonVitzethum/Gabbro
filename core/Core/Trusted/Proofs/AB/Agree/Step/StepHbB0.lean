module

public import Core.Trusted.Proofs.AB.Agree.Protocol
public import Core.Trusted.Proofs.AB.StepHbFree
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbA

/-
  A's happens-before on the steps of a run is part of B's happens-before on its reading. Program order is
  program order, since a faithful step is read as an event of its context, and every synchronisation edge of
  A is an edge of B: a free hands its memory to an allocation that overlaps the cell its last allocation at
  that base created, which is the cell of the freed handle in a memory-safe run, and an acquiring read sees a
  releasing write when no step between them can change what it sees, which is the update B finds visible.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- One step of the FIFO identical-entry count agrees on the step-event function and the reading. -/
theorem identStep_evOf_readX {dom : Ctx → Domain} {run : Run} (l0 : Nat) (h0 : Handle) (e0 : Event)
  (w0 k : Nat) (a : Nat × Bool) :
  identStep (fun k => (run[k]?).bind Step.evOf) l0 h0 e0 w0 a k =
  identStep (readX dom dR run).event l0 h0 e0 w0 a k := by
  unfold identStep
  cases hevK : (readX dom dR run).event k with
  | none =>
    simp only [hevK]
    cases hrun : run[k]? with
    | none => simp only [hrun, Option.bind_none]
    | some stp =>
      exfalso
      have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hrun).1
      have hnone : (readRun (State.empty dom dR) [] run)[k]? = none := hevK
      rw [List.getElem?_eq_none_iff, readRun_length] at hnone
      simp only [List.length_nil, Nat.zero_add] at hnone
      omega
  | some ev =>
    have hklen : k < run.length := by
      have h1 : (readRun (State.empty dom dR) [] run)[k]? = some ev := hevK
      have h2 := (List.getElem?_eq_some_iff.mp h1).1
      rw [readRun_length] at h2
      simp only [List.length_nil, Nat.zero_add] at h2
      exact h2
    cases hrun : run[k]? with
    | none =>
      exfalso
      have hnone : (readRun (State.empty dom dR) [] run)[k]? = none := by
        rw [List.getElem?_eq_none_iff, readRun_length]
        simpa only [List.length_nil, Nat.zero_add] using List.getElem?_eq_none_iff.mp hrun
      have hsome : (readRun (State.empty dom dR) [] run)[k]? = some ev := hevK
      rw [hnone] at hsome
      cases hsome
    | some stp =>
      have hkr : run[k]'hklen = stp := Option.some.inj ((List.getElem?_eq_getElem hklen).symm.trans hrun)
      have hkEv := readX_at (dom := dom) (dR := dR) (τ := k) (r := stp) hklen hkr
      cases stp with
      | devWrite c' v' e' =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hrun, Option.bind_some, Step.evOf, Gabbro.Core.AB.toHandle] <;> rfl
      | drainDevTo c' v' e' val' =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hrun, Option.bind_some, Step.evOf, Gabbro.Core.AB.toHandle] <;> rfl
      | drainDev l' =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hrun, Option.bind_some, Step.evOf] <;> rfl
      | crash =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hkEv, hrun, Option.bind_some, Step.evOf]
      | resetDev d' =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hrun, Option.bind_some, Step.evOf] <;> rfl
      | _ =>
        simp only [readStep] at hkEv
        injection hkEv.symm.trans hevK with hEvEq
        subst hEvEq
        simp only [hevK, hrun, Option.bind_some, Step.evOf]

/-- The FIFO identical-entry state over a run's steps agrees with the reading's, event by event. -/
theorem identState_evOf_readX {dom : Ctx → Domain} {run : Run} (l0 : Nat) (h0 : Handle) (e0 : Event)
  (w0 u : Nat) :
  identState (fun k => (run[k]?).bind Step.evOf) l0 h0 e0 w0 u =
  identState (readX dom dR run).event l0 h0 e0 w0 u := by
  unfold identState
  exact foldl_range_congr (fun k _ a => identStep_evOf_readX l0 h0 e0 w0 k a) (0, false)


end Gabbro.Core.AB
