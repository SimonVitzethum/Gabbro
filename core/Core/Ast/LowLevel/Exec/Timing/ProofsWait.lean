module

public import Core.Ast.LowLevel.Exec.Timing.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Beobachtung

theorem timing_print : TimingPrintAussage := by
  intro form tree
  cases tree <;> rfl

theorem waitAtLeast_meaning : WaitAtLeastMeaningAussage := by
  intro s duration handler outcome heval
  unfold waitAtLeastFrame at heval
  unfold readClock at heval
  cases hok : s.clockOk
  · simp only [hok, if_false] at heval
    cases heval
    exact Or.inr ⟨rfl, rfl⟩
  · simp only [hok, if_true] at heval
    cases heval
    left
    constructor
    · rfl
    · change duration ≤ (s.cycle + duration) - s.cycle
      omega

theorem waitUntil_meaning : WaitUntilMeaningAussage := by
  intro s point handler outcome heval
  unfold waitUntilFrame at heval
  unfold readClock at heval
  cases hok : s.clockOk
  · simp only [hok, if_false] at heval
    cases heval
    exact Or.inr ⟨rfl, rfl⟩
  · simp only [hok, if_true] at heval
    cases heval
    left
    constructor
    · rfl
    · exact le_max_right s.cycle point

theorem waitAtLeast_erfuellbar : WaitAtLeastErfuellbarAussage := by
  let s : TimingState := ⟨0, true, 0⟩
  let outcome : TimingState × TimingResult := ({ s with cycle := s.cycle + 3 }, .waitAtLeast 3)
  refine ⟨s, 3, 7, outcome, ?_, rfl, ?_⟩
  · simp only [waitAtLeastFrame, readClock, s, outcome, if_true]
  · simp only [outcome, s]
    omega

theorem waitUntil_erfuellbar : WaitUntilErfuellbarAussage := by
  let s : TimingState := ⟨0, true, 0⟩
  let outcome : TimingState × TimingResult := ({ s with cycle := max s.cycle 5 }, .waitUntil 5)
  refine ⟨s, 5, 7, outcome, ?_, rfl, ?_⟩
  · simp only [waitUntilFrame, readClock, s, outcome, if_true]
  · simp only [outcome, s]
    omega

theorem timing_elaborate : TimingElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | waitAtLeast duration late =>
      cases h : scope.slotHandler late with
      | none =>
          simp only [elaborateTiming, h] at helab
          cases helab
      | some handler =>
          simp only [elaborateTiming, h] at helab
          cases helab
          exact ⟨handler, h, rfl⟩
  | waitUntil point late =>
      cases hp : scope.point point with
      | none =>
          simp only [elaborateTiming, hp] at helab
          cases helab
      | some value =>
          cases h : scope.slotHandler late with
          | none =>
              simp only [elaborateTiming, hp, h] at helab
              cases helab
          | some handler =>
              simp only [elaborateTiming, hp, h] at helab
              cases helab
              exact ⟨value, handler, hp, h, rfl⟩
  | timedCore deadline body late =>
      cases hb : scope.body body with
      | none =>
          simp only [elaborateTiming, hb] at helab
          cases helab
      | some ops =>
          cases h : scope.slotHandler late with
          | none =>
              simp only [elaborateTiming, hb, h] at helab
              cases helab
          | some handler =>
              simp only [elaborateTiming, hb, h] at helab
              cases helab
              exact ⟨ops, handler, hb, h, rfl⟩

end Gabbro.Core.Ast.LowLevel.Timing
