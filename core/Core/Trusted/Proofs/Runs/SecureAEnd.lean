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
        .tick 0 1, .touch 0 0 0, .endCtx 0, .tick 0 1, .touch 0 0 0] := by
  have h6 : ((aSU6.ctl 0).atJoin aCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd89, hd99]
  unfold aTrEndS aTrS
  rw [h6]
  rfl

/-- The events of the ending zeroed run. -/
theorem aReadEndZ_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrEndZ.map Prod.fst)) =
      [.ask 0 0, .tick 0 1, .touch 0 0 0, .recv 0 ⟨0, 1, 0⟩, .tick 0 1, .touch 0 0 0, .tick 0 1,
        .touch 0 0 0, .tick 0 1, .touch 0 0 0, .tick 0 40, .touch 0 0 0, .tick 0 30, .touch 0 0 0,
        .tick 0 26, .touch 0 0 0, .tick 0 0, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 1,
        .touch 0 0 0, .endCtx 0, .tick 0 1, .touch 0 0 0] := by
  have h9 : ((aZU9.ctl 0).atJoin aCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd49 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd59 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd69 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd79 : ((some 9 : Option Nat) != some 7) = true := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aZU9, aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset,
      Ctl.init, Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd49, hd59, hd69, hd79, hd89, hd99]
  unfold aTrEndZ aTrZ
  rw [h9]
  rfl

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
    unfold aReadOf at hi
    rw [aReadEndZ_events] at hi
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
    | act _ hout hstart hend _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
    | env hcond ho =>
      rcases hcond with h | h
      · exact h hfin
      · subst h
        simp only [hwEnd, hwIso, aHw, hwZero] at ho
        cases ho
    | spec _ hout hstart hend _ _ _ =>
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

/-- Satisfiable, with a real extension: the clauses of `SecureA` hold between the ending secret run and
    its zeroed counter-run already at their proper non-final prefixes (the secret prefix of seven steps,
    whose context has not ended, and the zeroed prefix of ten steps), matched by their canonical nonempty
    extensions to the full runs, with the same timed inputs, noise, timed observations, shared cells and
    enabled changes, and the full zeroed run secret-free. This exhibits the extension clauses at a
    non-final prefix with a genuine extension; that every extension of the prefix is matched is the
    `SecureA` theorem for this code, as over B (there witnessed over the ten prefixes). -/
theorem secureAEnd_realExtension_erfuellbar :
    ∃ suf suf', suf ≠ [] ∧ suf' ≠ [] ∧
      aTrEndS.take 7 ++ suf = aTrEndS ∧ aTrEndZ.take 10 ++ suf' = aTrEndZ ∧
      (lastState aU0 (aTrEndS.take 7)).ref.ended 0 = false ∧
      (lastState aU0 (aTrEndZ.take 10)).ref.ended 0 = false ∧
      Trace (CStep aEndCode declIso hwEnd) aU0 (aTrEndS.take 7 ++ suf) ∧
      Trace (CStep aEndCode declIso hwEnd) aU0 (aTrEndZ.take 10 ++ suf') ∧
      (aReadOf (aTrEndS.take 7 ++ suf)).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 =
        (aReadOf (aTrEndZ.take 10 ++ suf')).lowInputs declIso.outside hwEnd.wall hwEnd.isolated 0 ∧
      noiseOf (aTrEndS.take 7 ++ suf) = noiseOf (aTrEndZ.take 10 ++ suf') ∧
      (aReadOf (aTrEndS.take 7 ++ suf)).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.level hwEnd.isolated 0 =
        (aReadOf (aTrEndZ.take 10 ++ suf')).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.level hwEnd.isolated 0 ∧
      sharedSeen hwEnd (aTrEndS.take 7 ++ suf) = sharedSeen hwEnd (aTrEndZ.take 10 ++ suf') ∧
      enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndS.take 7 ++ suf) =
        enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndZ.take 10 ++ suf') ∧
      (aReadOf (aTrEndZ.take 10 ++ suf')).SecretsZero declIso.outside 0 := by
  have hlenS : aTrEndS.length = 8 := rfl
  have hlenZ : aTrEndZ.length = 11 := rfl
  have hdS : aTrEndS.drop 7 ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    rw [List.length_drop, hlenS] at h2
    simp only [List.length_nil] at h2
    omega
  have hdZ : aTrEndZ.drop 10 ≠ [] := by
    intro h
    have h2 := congrArg List.length h
    rw [List.length_drop, hlenZ] at h2
    simp only [List.length_nil] at h2
    omega
  refine ⟨aTrEndS.drop 7, aTrEndZ.drop 10, hdS, hdZ, List.take_append_drop 7 aTrEndS,
    List.take_append_drop 10 aTrEndZ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lastState_aTrEndS 7 (by omega)]
    rfl
  · rw [lastState_aTrEndZ 10 (by omega)]
    rfl
  · rw [List.take_append_drop]
    exact endTraceS
  · rw [List.take_append_drop]
    exact endTraceZ
  · rw [List.take_append_drop, List.take_append_drop, aReadEndS_lowInputs, aReadEndZ_lowInputs]
  · rw [List.take_append_drop, List.take_append_drop, aTrEndS_noise, aTrEndZ_noise]
  · rw [List.take_append_drop, List.take_append_drop, aReadEndS_lowOutputs, aReadEndZ_lowOutputs]
  · rw [List.take_append_drop, List.take_append_drop, aSharedSeenEndS, aSharedSeenEndZ]
  · rw [List.take_append_drop, List.take_append_drop, aEnabledChangesEndS, aEnabledChangesEndZ]
  · rw [List.take_append_drop]
    exact aReadEndZ_secretsZero

/-- Satisfiable: two transient runs of the same script length at different addresses (different `pc`)
    have the same `noiseOf`: the address is hidden, the length and the script are kept, as in B's
    `Ev.noiseOf`. -/
theorem noiseOf_spec_pc_erfuellbar :
    ∃ (pc₁ pc₂ n : Nat), pc₁ ≠ pc₂ ∧
      noiseOf [(some (.spec 0 pc₁ n 0 0 [] 0), aU0)] = noiseOf [(some (.spec 0 pc₂ n 0 0 [] 0), aU0)] :=
  ⟨0, 1, 2, by decide, rfl⟩

end Gabbro.Core.Ref
