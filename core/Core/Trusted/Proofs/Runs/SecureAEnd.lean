module

public import Core.Trusted.Proofs.Runs.SecureAEndEnabled
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The events of the ending secret run, read as B reads them. -/
theorem aReadEndS_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrEndS.map Prod.fst)) =
      [.ask 0 0, .tick 0 1, .touch 0 0 0, .recv 0 ⟨0, 1, 1⟩, .tick 0 1, .touch 0 0 0, .tick 0 1,
        .touch 0 0 0, .tick 0 1, .touch 0 0 0, .tick 0 96, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none,
        .tick 0 1, .touch 0 0 0, .endCtx 0, .tick 0 1, .touch 0 0 0] := rfl

/-- The events of the ending zeroed run. -/
theorem aReadEndZ_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrEndZ.map Prod.fst)) =
      [.ask 0 0, .tick 0 1, .touch 0 0 0, .recv 0 ⟨0, 1, 0⟩, .tick 0 1, .touch 0 0 0, .tick 0 1,
        .touch 0 0 0, .tick 0 1, .touch 0 0 0, .tick 0 40, .touch 0 0 0, .tick 0 30, .touch 0 0 0,
        .tick 0 26, .touch 0 0 0, .tick 0 0, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 1,
        .touch 0 0 0, .endCtx 0, .tick 0 1, .touch 0 0 0] := rfl

/-- No timed input at level `0` in the ending secret run. -/
theorem aReadEndS_lowInputs :
    (aReadOf aTrEndS).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 = [] := by
  unfold aReadOf
  rw [aReadEndS_events]
  rfl

/-- No timed input at level `0` in the ending zeroed run. -/
theorem aReadEndZ_lowInputs :
    (aReadOf aTrEndZ).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 = [] := by
  unfold aReadOf
  rw [aReadEndZ_events]
  rfl

/-- The timed observations of the ending secret run at level `0`: the question at `1`, the send at `101`
    and the end at `102`, all at wall times. -/
theorem aReadEndS_lowOutputs :
    (aReadOf aTrEndS).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
        declIso.level hwEnd.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101),
        (Gabbro.Core.Axiomatic.Obs.ctxEnded 0, 102)] := by
  unfold aReadOf
  rw [aReadEndS_events]
  rfl

/-- The same timed observations of the ending zeroed run. -/
theorem aReadEndZ_lowOutputs :
    (aReadOf aTrEndZ).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
        declIso.level hwEnd.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101),
        (Gabbro.Core.Axiomatic.Obs.ctxEnded 0, 102)] := by
  unfold aReadOf
  rw [aReadEndZ_events]
  rfl

/-- The zeroed ending run has zero secrets at level `0`. -/
theorem aReadEndZ_secretsZero : (aReadOf aTrEndZ).SecretsZero declIso.outside 0 := by
  refine ⟨?_, ?_⟩
  · intro i c m hi _
    change [.ask 0 0, .tick 0 1, .touch 0 0 0, .recv 0 ⟨0, 1, 0⟩, .tick 0 1, .touch 0 0 0, .tick 0 1,
        .touch 0 0 0, .tick 0 1, .touch 0 0 0, .tick 0 40, .touch 0 0 0, .tick 0 30, .touch 0 0 0,
        .tick 0 26, .touch 0 0 0, .tick 0 0, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 1,
        .touch 0 0 0, .endCtx 0, .tick 0 1, .touch 0 0 0][i]? = some (Ev.recv c m) at hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt24 : i < 24 := hlt
    interval_cases i <;> cases hi <;> rfl
  · intro i h e a d _ hout
    exact (Bool.false_ne_true hout).elim

/-- No transient start or register fault in the ending secret run. -/
theorem aTrEndS_noise : noiseOf aTrEndS = [] := rfl

/-- No transient start or register fault in the ending zeroed run. -/
theorem aTrEndZ_noise : noiseOf aTrEndZ = [] := rfl

/-- The shared timing cells never change in the ending secret run. -/
theorem aSharedSeenEndS : sharedSeen hwEnd aTrEndS = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView hwEnd aSU1, hwEnd.wall aSU1.wallTimeline),
    (sharedView hwEnd aSU2, hwEnd.wall aSU2.wallTimeline), (sharedView hwEnd aSU3, hwEnd.wall aSU3.wallTimeline),
    (sharedView hwEnd aSU4, hwEnd.wall aSU4.wallTimeline), (sharedView hwEnd aSU5, hwEnd.wall aSU5.wallTimeline),
    (sharedView hwEnd aSU6, hwEnd.wall aSU6.wallTimeline), (sharedView hwEnd aSU7, hwEnd.wall aSU7.wallTimeline),
    (sharedView hwEnd aEndS, hwEnd.wall aEndS.wallTimeline)] = [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The same in the ending zeroed run. -/
theorem aSharedSeenEndZ : sharedSeen hwEnd aTrEndZ = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView hwEnd aZU1, hwEnd.wall aZU1.wallTimeline),
    (sharedView hwEnd aZU2, hwEnd.wall aZU2.wallTimeline), (sharedView hwEnd aZU3, hwEnd.wall aZU3.wallTimeline),
    (sharedView hwEnd aZU4, hwEnd.wall aZU4.wallTimeline), (sharedView hwEnd aZU5, hwEnd.wall aZU5.wallTimeline),
    (sharedView hwEnd aZU6, hwEnd.wall aZU6.wallTimeline), (sharedView hwEnd aZU7, hwEnd.wall aZU7.wallTimeline),
    (sharedView hwEnd aZU8, hwEnd.wall aZU8.wallTimeline), (sharedView hwEnd aZU9, hwEnd.wall aZU9.wallTimeline),
    (sharedView hwEnd aZU10, hwEnd.wall aZU10.wallTimeline), (sharedView hwEnd aEndZ, hwEnd.wall aEndZ.wallTimeline)] =
      [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The ending secret run is final. -/
theorem codeFinal_endS : CodeFinal declIso aEndS := by
  intro c hstart _
  cases c with
  | zero => rfl
  | succ n => cases hstart

/-- The ending zeroed run is final. -/
theorem codeFinal_endZ : CodeFinal declIso aEndZ := by
  intro c hstart _
  cases c with
  | zero => rfl
  | succ n => cases hstart

/-- The suffix of a trace after an initial segment: the remaining steps from its last state. -/
theorem trace_append_suffix {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u : Sys} :
    ∀ {tr suf : List (Option Ev × Sys)}, Trace step u tr → Trace step u (tr ++ suf) →
      Trace step ((tr.getLast?.map Prod.snd).getD u) suf := by
  intro tr suf
  induction tr generalizing u with
  | nil =>
    intro _ hsuf
    exact hsuf
  | cons x tr ih =>
    intro htr hsuf
    have hcons : ((x :: tr).getLast?.map Prod.snd).getD u = (tr.getLast?.map Prod.snd).getD x.2 := by
      cases tr with
      | nil => rfl
      | cons y tr => rfl
    cases htr with
    | cons hstep htr =>
      cases hsuf with
      | cons hstep' hsuf' =>
        rw [hcons]
        exact ih htr hsuf'

/-- From a final state of `aEndCode` under `hwEnd` no step is possible: acting and transient contexts
    are ended, noise needs a non-final run, a fault or a crash the hardware does not have, and every
    other outside step is by a party the declarations do not have or to a context that is not started. -/
theorem trace_final_nil {u : CSys} (hfin : CodeFinal declIso u) :
    ∀ suf, Trace (CStep aEndCode declIso hwEnd) u suf → suf = [] := by
  intro suf htr
  cases htr with
  | nil => rfl
  | cons hstep _ =>
    exfalso
    cases hstep with
    | act _ hout hstart hend _ _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
    | env hcond ho =>
      rcases hcond with h | h
      · exact h hfin
      · subst h
        simp only [hwEnd, hwIso, aHw, hwZero] at ho
        cases ho
    | spec _ hout hstart hend _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
    | noise hfin' _ => exact hfin' hfin
    | glitch _ _ hout hstart hend =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'

/-- The last state of the ending secret run is its stopped state. -/
theorem lastState_aTrEndS_end : (aTrEndS.getLast?.map Prod.snd).getD aU0 = aEndS := by
  have h := lastState_aTrEndS 8 (by omega)
  rwa [List.take_of_length_le (Nat.le_refl 8)] at h

/-- The last state of the ending zeroed run is its stopped state. -/
theorem lastState_aTrEndZ_end : (aTrEndZ.getLast?.map Prod.snd).getD aU0 = aEndZ := by
  have h := lastState_aTrEndZ 11 (by omega)
  rwa [List.take_of_length_le (Nat.le_refl 11)] at h

/-- The premises of `SecureA` hold of the ending pair, with both extension clauses: every extension of
    either run is the run itself, since its last state is final and the hardware has no crashes. -/
theorem secureAEnd_extension_erfuellbar :
    ∃ tr tr', Trace (CStep aEndCode declIso hwEnd) aU0 tr ∧ Trace (CStep aEndCode declIso hwEnd) aU0 tr' ∧
      (aReadOf tr').SecretsZero declIso.outside 0 ∧
      (aReadOf tr').lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 =
        (aReadOf tr).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 ∧
      noiseOf tr' = noiseOf tr ∧
      (aReadOf tr').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
          declIso.level hwEnd.isolated 0 =
        (aReadOf tr).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
          declIso.level hwEnd.isolated 0 ∧
      sharedSeen hwEnd tr' = sharedSeen hwEnd tr ∧
      enabledChanges aEndCode declIso hwEnd aU0 0 tr' = enabledChanges aEndCode declIso hwEnd aU0 0 tr ∧
      (∀ z, Trace (CStep aEndCode declIso hwEnd) aU0 z → (∃ suf, tr ++ suf = z) →
        ∃ z', Trace (CStep aEndCode declIso hwEnd) aU0 z' ∧ (∃ suf', tr' ++ suf' = z') ∧
          (aReadOf z').SecretsZero declIso.outside 0 ∧
          (aReadOf z').lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 =
            (aReadOf z).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 ∧
          noiseOf z' = noiseOf z ∧
          (aReadOf z').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
              declIso.level hwEnd.isolated 0 =
            (aReadOf z).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
              declIso.level hwEnd.isolated 0 ∧
          sharedSeen hwEnd z' = sharedSeen hwEnd z ∧
          enabledChanges aEndCode declIso hwEnd aU0 0 z' = enabledChanges aEndCode declIso hwEnd aU0 0 z) ∧
      (∀ z', Trace (CStep aEndCode declIso hwEnd) aU0 z' → (∃ suf', tr' ++ suf' = z') →
        ∃ z, Trace (CStep aEndCode declIso hwEnd) aU0 z ∧ (∃ suf, tr ++ suf = z) ∧
          (aReadOf z').lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 =
            (aReadOf z).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 ∧
          noiseOf z' = noiseOf z ∧
          (aReadOf z').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
              declIso.level hwEnd.isolated 0 =
            (aReadOf z).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release
              declIso.level hwEnd.isolated 0 ∧
          sharedSeen hwEnd z' = sharedSeen hwEnd z ∧
          enabledChanges aEndCode declIso hwEnd aU0 0 z' = enabledChanges aEndCode declIso hwEnd aU0 0 z) := by
  refine ⟨aTrEndS, aTrEndZ, endTraceS, endTraceZ, aReadEndZ_secretsZero,
    by rw [aReadEndZ_lowInputs, aReadEndS_lowInputs], by rw [aTrEndZ_noise, aTrEndS_noise],
    by rw [aReadEndZ_lowOutputs, aReadEndS_lowOutputs], by rw [aSharedSeenEndZ, aSharedSeenEndS],
    by rw [aEnabledChangesEndZ, aEnabledChangesEndS], ?_, ?_⟩
  · intro z hztr hpre
    obtain ⟨suf, rfl⟩ := hpre
    have hsuf : Trace (CStep aEndCode declIso hwEnd) aEndS suf := by
      have h := trace_append_suffix endTraceS hztr
      rwa [lastState_aTrEndS_end] at h
    have hsufnil : suf = [] := trace_final_nil codeFinal_endS suf hsuf
    subst hsufnil
    refine ⟨aTrEndZ, endTraceZ, ⟨[], rfl⟩, aReadEndZ_secretsZero,
      by rw [List.append_nil, aReadEndZ_lowInputs, aReadEndS_lowInputs],
      by rw [List.append_nil, aTrEndZ_noise, aTrEndS_noise],
      by rw [List.append_nil, aReadEndZ_lowOutputs, aReadEndS_lowOutputs],
      by rw [List.append_nil, aSharedSeenEndZ, aSharedSeenEndS],
      by rw [List.append_nil, aEnabledChangesEndZ, aEnabledChangesEndS]⟩
  · intro z' hztr hpre
    obtain ⟨suf, rfl⟩ := hpre
    have hsuf : Trace (CStep aEndCode declIso hwEnd) aEndZ suf := by
      have h := trace_append_suffix endTraceZ hztr
      rwa [lastState_aTrEndZ_end] at h
    have hsufnil : suf = [] := trace_final_nil codeFinal_endZ suf hsuf
    subst hsufnil
    refine ⟨aTrEndS, endTraceS, ⟨[], rfl⟩,
      by rw [List.append_nil, aReadEndZ_lowInputs, aReadEndS_lowInputs],
      by rw [List.append_nil, aTrEndZ_noise, aTrEndS_noise],
      by rw [List.append_nil, aReadEndZ_lowOutputs, aReadEndS_lowOutputs],
      by rw [List.append_nil, aSharedSeenEndZ, aSharedSeenEndS],
      by rw [List.append_nil, aEnabledChangesEndZ, aEnabledChangesEndS]⟩

end Gabbro.Core.Ref
