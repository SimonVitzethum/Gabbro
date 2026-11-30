module

public import Core.Ast.LowLevel.Exec.Timing.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Beobachtung

theorem timed_admissible : TimedAdmissibleAussage := by
  intro deadline body hadm
  exact (timedBodyAdmissible_iff deadline body).1 hadm

theorem timed_refusal : TimedRefusalAussage := by
  intro deadline body hblock
  cases h : timedBodyAdmissible deadline body with
  | false => rfl
  | true =>
      have hb := (timedBodyAdmissible_iff deadline body).1 h
      rw [hblock] at hb
      cases hb.1

theorem timed_cost_append : TimedCostAppendAussage := by
  intro first second
  exact timedCost_append first second

theorem timed_on_time : TimedOnTimeAussage := by
  intro s deadline body handler outcome heval hresult
  unfold timedCoreFrame at heval
  cases hadm : timedBodyAdmissible deadline body with
  | false =>
      simp only [hadm] at heval
      cases heval
  | true =>
      have hne : ¬ timedBodyAdmissible deadline body = false := by
        rw [hadm]
        decide
      rw [if_neg hne] at heval
      unfold readClock at heval
      cases hok : s.clockOk with
      | false =>
          simp only [hok, if_false] at heval
          cases heval
          cases hresult
      | true =>
          simp only [hok, if_true] at heval
          split at heval
          · rename_i hle
            cases heval
            exact ⟨rfl, (timedBodyAdmissible_iff deadline body).1 hadm |>.2⟩
          · rename_i hgt
            cases heval
            cases hresult

theorem timed_late : TimedLateAussage := by
  intro s deadline body handler outcome heval hresult
  unfold timedCoreFrame at heval
  cases hadm : timedBodyAdmissible deadline body with
  | false =>
      simp only [hadm] at heval
      cases heval
  | true =>
      have hne : ¬ timedBodyAdmissible deadline body = false := by
        rw [hadm]
        decide
      rw [if_neg hne] at heval
      unfold readClock at heval
      cases hok : s.clockOk with
      | false =>
          simp only [hok, if_false] at heval
          cases heval
          exact ⟨rfl, Or.inl rfl⟩
      | true =>
          simp only [hok, if_true] at heval
          split at heval
          · rename_i hle
            cases heval
            cases hresult
          · rename_i hgt
            cases heval
            constructor
            · rfl
            · right
              change deadline < (s.cycle + timedCost body) - s.cycle
              omega

theorem timed_bounds : TimedBoundsAussage := by
  intro deadline body hadm
  have hb := (timedBodyAdmissible_iff deadline body).1 hadm
  refine ⟨hb.2, ?_⟩
  exact zeitRumpfNeu (max := some (timedCost body)) (d := timedDeclaration deadline)
    (anfang := 0) (cut := 0) (clock := fun i => i) (kosten := fun _ => 0) rfl

theorem timed_late_bounds : TimedLateBoundsAussage := by
  intro deadline body hadm
  have hcost : timedCost body ≤ deadline :=
    (timedBodyAdmissible_iff deadline body).1 hadm |>.2
  refine ⟨hcost, ?_, ?_⟩
  · unfold ZeitInSchranken
    simp only [timedDeclaration]
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    intro n hn hnle
    cases hn
    change timedCost body - 0 ≤ deadline
    omega
  · intro s handler
    constructor
    · rintro ⟨outcome, heval, hlate⟩
      unfold timedCoreFrame at heval
      simp only [hadm, Bool.true_eq_false, if_false] at heval
      cases hok : s.clockOk with
      | false =>
          simp only [readClock, hok, Bool.false_eq_true, if_false] at heval
          cases heval
          exact Or.inl rfl
      | true =>
          simp only [readClock, hok, if_true] at heval
          by_cases hle : s.cycle + timedCost body ≤ s.cycle + deadline
          · simp only [hle, if_true] at heval
            cases heval
            cases hlate
          · simp only [hle, if_false] at heval
            cases heval
            exact Or.inr (by omega)
    · intro h
      rcases h with hnok | hover
      · refine ⟨(s, .timedLate deadline handler), ?_, rfl⟩
        unfold timedCoreFrame
        simp only [hadm, Bool.true_eq_false, if_false, readClock, hnok, Bool.false_eq_true, if_false]
      · cases hok : s.clockOk with
        | false =>
            refine ⟨(s, .timedLate deadline handler), ?_, rfl⟩
            unfold timedCoreFrame
            simp only [hadm, Bool.true_eq_false, if_false, readClock, hok, Bool.false_eq_true, if_false]
        | true =>
            refine ⟨({ s with cycle := s.cycle + timedCost body },
              .timedLate deadline handler), ?_, rfl⟩
            unfold timedCoreFrame
            have hnle : ¬ s.cycle + timedCost body ≤ s.cycle + deadline := by omega
            simp only [hadm, Bool.true_eq_false, if_false, readClock, hok, if_true,
              hnle, if_false]

theorem timed_core_erfuellbar : TimedCoreErfuellbarAussage := by
  let s : TimingState := ⟨0, true, 0⟩
  let body : List TimedOp := [.plain 2]
  have hadm : timedBodyAdmissible 3 body = true := by
    simpa only [body] using timedPlainAdmissible 2 3 (by omega)
  let outcome : TimingState × TimingResult := ({ s with cycle := s.cycle + timedCost body }, .timedOnTime 3)
  refine ⟨s, 3, body, 9, outcome, hadm, ?_, rfl⟩
  unfold timedCoreFrame
  have hne : ¬ timedBodyAdmissible 3 body = false := by
    rw [hadm]
    decide
  rw [if_neg hne]
  simp only [readClock, s, if_true]
  split
  · rename_i hle
    rfl
  · rename_i hgt
    exfalso
    simp only [body, timedCost, TimedOp.cost] at hgt
    omega

theorem timed_late_erfuellbar : TimedLateErfuellbarAussage := by
  let s : TimingState := ⟨5, false, 0⟩
  let body : List TimedOp := [.plain 2]
  have hadm : timedBodyAdmissible 3 body = true := by
    simpa only [body] using timedPlainAdmissible 2 3 (by omega)
  refine ⟨s, 3, body, 9, (s, .timedLate 3 9), ?_, rfl, rfl⟩
  unfold timedCoreFrame
  rw [if_neg (by rw [hadm]; decide)]
  simp only [readClock, s, Bool.false_eq_true, if_false]

theorem timed_refusal_erfuellbar : TimedRefusalErfuellbarAussage := by
  refine ⟨3, [.rerandomize], ?_, ?_, ?_⟩
  · exact timedRerandomizeBlocked
  · exact timedRerandomizeRefused 3
  · unfold timedCoreFrame
    rw [if_pos (timedRerandomizeRefused 3)]

end Gabbro.Core.Ast.LowLevel.Timing
