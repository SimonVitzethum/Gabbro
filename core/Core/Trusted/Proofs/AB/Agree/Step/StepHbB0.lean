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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The event of B a step that posts or consumes a queued device write is read as; other steps give none. -/
def _root_.Gabbro.Core.Ref.Step.evOf : Step → Option Ev
  | .devWrite _ v e => some (Ev.devWrite ⟨v.loc, v.gen, v.write⟩ e)
  | .drainDevTo _ v e val => some (Ev.drainDevTo ⟨v.loc, v.gen, v.write⟩ e val)
  | .drainDev l => some (Ev.drainDev l)
  | .crash => some Ev.crash
  | .resetDev d => some (Ev.resetDev d)
  | _ => none

/-- A handle of A is the one of B with its components exactly when the two are equal. -/
theorem handle_eq_iff (v v' : Cap) :
    ((⟨v'.loc, v'.gen, v'.write⟩ : Handle) = ⟨v.loc, v.gen, v.write⟩) ↔ v' = v := by
  cases v
  cases v'
  simp only [Handle.mk.injEq, Cap.mk.injEq]

/-- A's queue count takes the step of B's count on the events of the steps. -/
theorem pendingStep_eq (run : Run) (l : Loc) (v : Cap) (e : Event) (w : Nat) (st : Nat × Bool) (k : Nat) :
    pendingStep run l v e w st k =
      identStep (fun k => (run[k]?).bind Step.evOf) l ⟨v.loc, v.gen, v.write⟩ e w st k := by
  unfold pendingStep identStep
  cases hr : run[k]? with
  | none => simp only [hr, Option.bind_none]
  | some r =>
    cases r with
    | devWrite c v' e' =>
      simp only [hr, Option.bind_some, Step.evOf, handle_eq_iff, Bool.and_eq_true, decide_eq_true_eq]
      by_cases hk : k < w
      · simp only [if_pos hk]
      · simp only [if_neg hk, Nat.add_zero]
    | drainDevTo c v' e' val =>
      simp only [hr, Option.bind_some, Step.evOf, handle_eq_iff, Bool.and_eq_true, decide_eq_true_eq]
      by_cases h0 : st.1 = 0
      · have h1 : ¬ 0 < st.1 := by omega
        simp only [if_pos h0, if_neg h1]
      · have h1 : 0 < st.1 := by omega
        simp only [if_neg h0, if_pos h1]
    | _ => simp only [hr, Option.bind_some, Step.evOf]

/-- A queued device write is still pending in A's count exactly when it is in B's. -/
theorem pendingAlive_eq (run : Run) (l : Loc) (v : Cap) (e : Event) (w u : Nat) :
    pendingAlive run l v e w u =
      identAlive (fun k => (run[k]?).bind Step.evOf) l ⟨v.loc, v.gen, v.write⟩ e w u := by
  unfold pendingAlive identAlive identState
  exact congrArg Prod.snd (foldl_range_congr (fun k _ a => pendingStep_eq run l v e w a k) (0, false))

/-- One step of the FIFO identical-entry count agrees on the step-event function and the reading. -/
theorem identStep_evOf_readX {dom : Ctx → Domain} {run : Run} (l0 : Nat) (h0 : Handle) (e0 : Event)
  (w0 k : Nat) (a : Nat × Bool) :
  identStep (fun k => (run[k]?).bind Step.evOf) l0 h0 e0 w0 a k =
  identStep (readX dom dR ua run).event l0 h0 e0 w0 a k := by
  unfold identStep
  cases hevK : (readX dom dR ua run).event k with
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
      have hkEv := readX_at (ua := ua) (dom := dom) (dR := dR) (τ := k) (r := stp) hklen hkr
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
  identState (readX dom dR ua run).event l0 h0 e0 w0 u := by
  unfold identState
  exact foldl_range_congr (fun k _ a => identStep_evOf_readX l0 h0 e0 w0 k a) (0, false)


end Gabbro.Core.AB
