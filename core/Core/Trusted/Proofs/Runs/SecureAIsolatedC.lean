module

public import Core.Trusted.Proofs.Runs.SecureAIsolatedB
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Gabbro.Core.Ref

/-- No timed input at level `0` in the secret run under the isolated declarations. -/
theorem aReadIsoS_lowInputs :
    (aReadOf aTrS).lowInputs declIso.outside declIso.clearance hwIso.wall hwIso.isolated 0 = [] := rfl

/-- No timed input at level `0` in the zeroed run under the isolated declarations. -/
theorem aReadIsoZ_lowInputs :
    (aReadOf aTrZ).lowInputs declIso.outside declIso.clearance hwIso.wall hwIso.isolated 0 = [] := rfl

/-- The timed observations at level `0` agree under the isolated declarations: the question and the
    send of `0`, domain `0` keeping the wall clock in both runs. -/
theorem aReadIso_lowOutputs_eq :
    (aReadOf aTrZ).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwIso.isolated 0 =
      (aReadOf aTrS).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwIso.isolated 0 := by
  unfold aReadOf
  rw [aReadZ_events, aReadS_events]
  rfl

/-- The timed observations of the secret run at level `0`, with their wall times: the question at `1` and
    the send at `101`, although the secret branch's ticks stand in the sender's domain `0`. -/
theorem aReadS_lowOutputs_iso :
    (aReadOf aTrS).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwIso.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101)] := by
  unfold aReadOf
  rw [aReadS_events]
  rfl

/-- The same timed observations of the zeroed run. -/
theorem aReadZ_lowOutputs_iso :
    (aReadOf aTrZ).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwIso.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101)] := by
  unfold aReadOf
  rw [aReadZ_events]
  rfl

/-- Outside observations are timed by the wall clock of the observer, not by the sender's domain: the send
    of both runs stands at wall time `101` although their tick counts and their domain-`0` elapsed times
    along the branches differ in the steps taken, and the observations agree. -/
theorem noninterferentAt_wallObs_erfuellbar :
    (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101) ∈ (aReadOf aTrS).lowOutputs hwIso declIso.outside hwIso.confined
        declIso.clearance declIso.release declIso.channelLevel declIso.level hwIso.isolated 0 ∧
      (aReadOf aTrZ).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwIso.isolated 0 =
        (aReadOf aTrS).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwIso.isolated 0 :=
  ⟨by rw [aReadS_lowOutputs_iso]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _),
    aReadIso_lowOutputs_eq⟩

/-- The zeroed run has zero secrets at level `0` under the isolated declarations. -/
theorem aReadIsoZ_secretsZero : (aReadOf aTrZ).SecretsZero declIso.outside declIso.clearance 0 :=
  aReadZ_secretsZero

/-- The shared timing cells never change in the secret run under the isolated hardware. -/
theorem aSharedSeenIsoS : sharedSeen hwIso aTrS = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView hwIso aSU1, hwIso.wall aSU1.wallTimeline), (sharedView hwIso aSU2, hwIso.wall aSU2.wallTimeline), (sharedView hwIso aSU3, hwIso.wall aSU3.wallTimeline), (sharedView hwIso aSU4, hwIso.wall aSU4.wallTimeline), (sharedView hwIso aSU5, hwIso.wall aSU5.wallTimeline), (sharedView hwIso aSU6, hwIso.wall aSU6.wallTimeline), (sharedView hwIso aSU7, hwIso.wall aSU7.wallTimeline)] = [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The same in the zeroed run under the isolated hardware. -/
theorem aSharedSeenIsoZ : sharedSeen hwIso aTrZ = [(fun _ => none, 1)] := by
  unfold sharedSeen
  show changesOf [(sharedView hwIso aZU1, hwIso.wall aZU1.wallTimeline), (sharedView hwIso aZU2, hwIso.wall aZU2.wallTimeline), (sharedView hwIso aZU3, hwIso.wall aZU3.wallTimeline), (sharedView hwIso aZU4, hwIso.wall aZU4.wallTimeline), (sharedView hwIso aZU5, hwIso.wall aZU5.wallTimeline), (sharedView hwIso aZU6, hwIso.wall aZU6.wallTimeline), (sharedView hwIso aZU7, hwIso.wall aZU7.wallTimeline), (sharedView hwIso aZU8, hwIso.wall aZU8.wallTimeline), (sharedView hwIso aZU9, hwIso.wall aZU9.wallTimeline), (sharedView hwIso aZU10, hwIso.wall aZU10.wallTimeline)] = [(fun _ => none, 1)]
  rw [changesOf_const_head _ _ (fun x hx => by fin_cases hx <;> rfl)]
  rfl

/-- The per-step enabledness lists under the isolated declarations differ in length. -/
theorem aNotEnabledSeenIso :
    ¬ enabledSeen aCode declIso hwIso aU0 0 aTrZ = enabledSeen aCode declIso hwIso aU0 0 aTrS := by
  intro h
  have hlen := congrArg List.length h
  change (11 : Nat) = 8 at hlen
  omega

/-- The premises of the matching clause of `CodeModel.SecureA` hold of the secret run with its zeroed
    match under isolated hardware: the same timed inputs, transient starts, timed observations, shared
    timing cells, observer-time enabled changes and send times, while the wall time at the sixth choice
    differs (`100` against `44`) and the run lengths and per-step enabledness lists differ. -/
theorem secureA_isolatedSteps_erfuellbar :
    ∃ tr tr', Trace (CStep aCode declIso hwIso) aU0 tr ∧ Trace (CStep aCode declIso hwIso) aU0 tr' ∧
      (aReadOf tr').SecretsZero declIso.outside declIso.clearance 0 ∧
      (aReadOf tr').lowInputs declIso.outside declIso.clearance hwIso.wall hwIso.isolated 0 =
        (aReadOf tr).lowInputs declIso.outside declIso.clearance hwIso.wall hwIso.isolated 0 ∧
      noiseOf tr' = noiseOf tr ∧
      (aReadOf tr').lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwIso.isolated 0 =
        (aReadOf tr).lowOutputs hwIso declIso.outside hwIso.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwIso.isolated 0 ∧
      sharedSeen hwIso tr' = sharedSeen hwIso tr ∧
      enabledChanges aCode declIso hwIso aU0 0 tr' = enabledChanges aCode declIso hwIso aU0 0 tr ∧
      ¬ enabledSeen aCode declIso hwIso aU0 0 tr' = enabledSeen aCode declIso hwIso aU0 0 tr ∧
      tr'.length ≠ tr.length ∧
      sendTimes hwIso tr' = sendTimes hwIso tr ∧
      hwIso.wall (lastState aU0 (tr.take 6)).wallTimeline ≠ hwIso.wall (lastState aU0 (tr'.take 6)).wallTimeline :=
  ⟨aTrS, aTrZ, isoTraceS, isoTraceZ, aReadIsoZ_secretsZero,
    by rw [aReadIsoZ_lowInputs, aReadIsoS_lowInputs], by rw [aTrZ_noise, aTrS_noise], aReadIso_lowOutputs_eq,
    by rw [aSharedSeenIsoZ, aSharedSeenIsoS], by rw [aEnabledChangesIsoZ, aEnabledChangesIsoS], aNotEnabledSeenIso,
    by show (10 : Nat) ≠ 7; omega, by rw [sendTimes_isoZ, sendTimes_isoS],
    by rw [lastState_aTrS 6 (by omega), lastState_aTrZ 6 (by omega)]; show (100 : Nat) ≠ 44; omega⟩

end Gabbro.Core.Ref
