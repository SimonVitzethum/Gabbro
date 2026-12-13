module

public import Core.Trusted.Proofs.Runs.SecureAIsolated
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

theorem enabledIso_aSState (j : Nat) (hj : j ≤ 7) (c : Ctx) :
    Enabled aCode declIso hwIso (aSState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepSTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepS7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepSFin⟩
/-- At every state of the aZState run, context `0` and no other can act: the next instruction is
    always there, and no other context is started. -/
theorem enabledIso_aZState (j : Nat) (hj : j ≤ 10) (c : Ctx) :
    Enabled aCode declIso hwIso (aZState j) c ↔ c = 0 := by
  interval_cases j
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZTake1⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ3⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ4⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ5⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ6⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ7⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ8⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ9⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZ10⟩
  · constructor
    · rintro ⟨r, v, d, cell, w, t, hstep⟩
      have hs := started_of_act_iso hstep
      cases c with
      | zero => rfl
      | succ n => cases hs
    · intro hc
      subst hc
      exact ⟨_, _, _, _, _, _, isoStepZFin⟩

/-- Every domain occurring in a timeline and flowing to level `0` is time-partitioned under `hwIso`:
    the flowing domains are exactly those other than `0`, and those are partitioned. -/
theorem obsTimeA_iso_cond (u : CSys) : ∀ p ∈ u.timeline, Flows (declIso.level p.2.1) 0 → hwIso.isolated p.2.1 = true := by
  intro p _ hd
  by_cases hd0 : p.2.1 = 0
  · rw [hd0] at hd
    exact absurd hd (show ¬ Flows (declIso.level 0) 0 from by decide)
  · show (if p.2.1 = 0 then false else true) = true
    rw [if_neg hd0]

/-- The observer time of every secret state is `0`: its ticks stand in domain `0`, at level `1`. -/
theorem obsTimeA_isoS (j : Nat) (hj : j ≤ 7) : obsTimeA declIso hwIso 0 (aSState j) = 0 := by
  unfold obsTimeA
  rw [if_pos (obsTimeA_iso_cond _)]
  interval_cases j <;> rfl

/-- The observer time of every zeroed state is `0`, as in the secret run. -/
theorem obsTimeA_isoZ (j : Nat) (hj : j ≤ 10) : obsTimeA declIso hwIso 0 (aZState j) = 0 := by
  unfold obsTimeA
  rw [if_pos (obsTimeA_iso_cond _)]
  interval_cases j <;> rfl

/-- The change list of the secret run under the observer clock: context `0` throughout, at time `0`. -/
theorem aEnabledChangesIsoS :
    enabledChanges aCode declIso hwIso aU0 0 aTrS = [((fun c => c = 0), 0)] := by
  have hmem : ∀ j, j ≤ 7 →
      ((fun c => Enabled aCode declIso hwIso (lastState aU0 (aTrS.take j)) c),
        obsTimeA declIso hwIso 0 (lastState aU0 (aTrS.take j))).1 = (fun c => c = 0) := by
    intro j hj
    funext c
    show Enabled aCode declIso hwIso (lastState aU0 (aTrS.take j)) c = (c = 0)
    rw [lastState_aTrS j hj]
    exact propext (enabledIso_aSState j hj c)
  unfold enabledChanges enabledSeen
  show changesOf ((List.range (7 + 1)).map
      fun j => ((fun c => Enabled aCode declIso hwIso (lastState aU0 (aTrS.take j)) c),
        obsTimeA declIso hwIso 0 (lastState aU0 (aTrS.take j)))) = [((fun c => c = 0), 0)]
  rw [changesOf_map_range_const_le _ hmem]
  show [((fun c => c = 0), obsTimeA declIso hwIso 0 (aSState 0))] = [((fun c => c = 0), 0)]
  rw [obsTimeA_isoS 0 (by omega)]

/-- The same change list for the zeroed run under the observer clock. -/
theorem aEnabledChangesIsoZ :
    enabledChanges aCode declIso hwIso aU0 0 aTrZ = [((fun c => c = 0), 0)] := by
  have hmem : ∀ j, j ≤ 10 →
      ((fun c => Enabled aCode declIso hwIso (lastState aU0 (aTrZ.take j)) c),
        obsTimeA declIso hwIso 0 (lastState aU0 (aTrZ.take j))).1 = (fun c => c = 0) := by
    intro j hj
    funext c
    show Enabled aCode declIso hwIso (lastState aU0 (aTrZ.take j)) c = (c = 0)
    rw [lastState_aTrZ j hj]
    exact propext (enabledIso_aZState j hj c)
  unfold enabledChanges enabledSeen
  show changesOf ((List.range (10 + 1)).map
      fun j => ((fun c => Enabled aCode declIso hwIso (lastState aU0 (aTrZ.take j)) c),
        obsTimeA declIso hwIso 0 (lastState aU0 (aTrZ.take j)))) = [((fun c => c = 0), 0)]
  rw [changesOf_map_range_const_le _ hmem]
  show [((fun c => c = 0), obsTimeA declIso hwIso 0 (aZState 0))] = [((fun c => c = 0), 0)]
  rw [obsTimeA_isoZ 0 (by omega)]

/-- The send of the secret run stands at sender wall time `101` (domain `0` is not partitioned). -/
theorem sendTimes_isoS : sendTimes hwIso aTrS = [101] := rfl

/-- The send of the zeroed run stands at the same time `101`. -/
theorem sendTimes_isoZ : sendTimes hwIso aTrZ = [101] := rfl

/-- Declarations whose level is the domain itself, for the switch witness below. -/
def declSwitch : Decl := { aDecl with level := fun d => d }

/-- Hardware isolating every domain, for the switch witness below. -/
def hwSwitch : Hw := { aHw with isolated := fun _ => true }

/-- A state whose context `0` stands in domain `1` at the end, after ticks charged to domains `0` and `1`. -/
def uSwitch : CSys := ⟨State.empty (fun _ => 1) none, fun _ => Ctl.init aCode 0, fun _ => 0, [(0, 0, 5), (0, 1, 7)]⟩

/-- The observer time of `uSwitch` at level `0` is `5`: the tick of duration `5` was charged in domain
    `0` at its tick time, although the context stands in domain `1` at the end, and the later tick of
    duration `7` was charged in domain `1`. -/
theorem obsTimeA_switch_erfuellbar :
    obsTimeA declSwitch hwSwitch 0 uSwitch = 5 ∧ uSwitch.ref.dom 0 = 1 := by
  refine ⟨?_, rfl⟩
  have hcond : ∀ p ∈ uSwitch.timeline, Flows (declSwitch.level p.2.1) 0 → hwSwitch.isolated p.2.1 = true :=
    fun p _ _ => rfl
  unfold obsTimeA
  rw [if_pos hcond]
  rfl

/-- Declarations levelling only the declared domains `3` and `4`, every other domain at the default `0`. -/
def declDeclared : Decl := { aDecl with level := fun d => if d = 3 then 0 else if d = 4 then 1 else 0 }

/-- Hardware isolating exactly the declared domains `3` and `4`. -/
def hwDeclared : Hw := { aHw with isolated := fun d => d == 3 || d == 4 }

/-- A state standing in domain `4` at the end, after ticks charged to the declared domains `3` and `4`. -/
def uDeclared : CSys := ⟨State.empty (fun _ => 4) none, fun _ => Ctl.init aCode 0, fun _ => 0, [(0, 3, 5), (0, 4, 7)]⟩

/-- The observer time of `uDeclared` at level `0` is `5` from the declared domains alone: domain `3`
    flows to `0` and is isolated, domain `4` does not flow, and the undeclared domain `99` keeps its
    default level `0` without defeating the branch, since it never occurs. -/
theorem obsTime_declared_erfuellbar :
    obsTimeA declDeclared hwDeclared 0 uDeclared = 5 ∧ declDeclared.level 99 = 0 ∧
      hwDeclared.isolated 99 = false := by
  refine ⟨?_, rfl, rfl⟩
  have hcond : ∀ p ∈ uDeclared.timeline, Flows (declDeclared.level p.2.1) 0 →
      hwDeclared.isolated p.2.1 = true := by
    intro p hp hfl
    change p ∈ [(0, 3, 5), (0, 4, 7)] at hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rfl
    · exact absurd hfl (by decide)
  unfold obsTimeA
  rw [if_pos hcond]
  rfl

end Gabbro.Core.Ref
