module

public import Core.Trusted.Proofs.Runs.SecureAEndEnabled
public import Core.Trusted.Proofs.Runs.SecureAEndEvents
public import Core.Trusted.Proofs.Runs.SecureAEndTail
public import Core.Trusted.Proofs.Runs.SecureAEndObs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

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

/-- The last state of the ending secret run is its stopped state. -/
theorem lastState_aTrEndS_end : (aTrEndS.getLast?.map Prod.snd).getD aU0 = aEndS := by
  have h := lastState_aTrEndS 8 (by omega)
  rwa [List.take_of_length_le (Nat.le_refl 8)] at h

/-- The last state of the ending zeroed run is its stopped state. -/
theorem lastState_aTrEndZ_end : (aTrEndZ.getLast?.map Prod.snd).getD aU0 = aEndZ := by
  have h := lastState_aTrEndZ 11 (by omega)
  rwa [List.take_of_length_le (Nat.le_refl 11)] at h

/-- The premises of `SecureA` hold of the ending pair, with both extension clauses: every extension of
    either run past its end consists of answers arriving (payloads matched at `0`, which level `0`
    cannot see), since its last state is final and the hardware has no crashes. -/
theorem secureAEnd_extension_erfuellbar :
    ∃ tr tr', Trace (CStep aEndCode declIso hwEnd) aU0 tr ∧ Trace (CStep aEndCode declIso hwEnd) aU0 tr' ∧
      (aReadOf tr').SecretsZero declIso.outside declIso.clearance 0 ∧
      (aReadOf tr').lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 =
        (aReadOf tr).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 ∧
      noiseOf tr' = noiseOf tr ∧
      (aReadOf tr').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwEnd.isolated 0 =
        (aReadOf tr).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
          declIso.level hwEnd.isolated 0 ∧
      sharedSeen hwEnd tr' = sharedSeen hwEnd tr ∧
      enabledChanges aEndCode declIso hwEnd aU0 0 tr' = enabledChanges aEndCode declIso hwEnd aU0 0 tr ∧
      (∀ z, Trace (CStep aEndCode declIso hwEnd) aU0 z → (∃ suf, tr ++ suf = z) →
        ∃ z', Trace (CStep aEndCode declIso hwEnd) aU0 z' ∧ (∃ suf', tr' ++ suf' = z') ∧
          (aReadOf z').SecretsZero declIso.outside declIso.clearance 0 ∧
          (aReadOf z').lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 =
            (aReadOf z).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 ∧
          noiseOf z' = noiseOf z ∧
          (aReadOf z').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
              declIso.level hwEnd.isolated 0 =
            (aReadOf z).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
              declIso.level hwEnd.isolated 0 ∧
          sharedSeen hwEnd z' = sharedSeen hwEnd z ∧
          enabledChanges aEndCode declIso hwEnd aU0 0 z' = enabledChanges aEndCode declIso hwEnd aU0 0 z) ∧
      (∀ z', Trace (CStep aEndCode declIso hwEnd) aU0 z' → (∃ suf', tr' ++ suf' = z') →
        ∃ z, Trace (CStep aEndCode declIso hwEnd) aU0 z ∧ (∃ suf, tr ++ suf = z) ∧
          (aReadOf z').lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 =
            (aReadOf z).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 ∧
          noiseOf z' = noiseOf z ∧
          (aReadOf z').lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
              declIso.level hwEnd.isolated 0 =
            (aReadOf z).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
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
    have hpendS : aEndS.ref.devPending = [] := rfl
    have hpendZ : aEndZ.ref.devPending = [] := rfl
    have hclass := trace_final_classify hsuf codeFinal_endS hpendS
    have hstartSZ : aEndZ.ref.started = aEndS.ref.started := by
      funext c
      cases c with
      | zero => rfl
      | succ n => rfl
    obtain ⟨suf', hsuf'tr, hsuf'prop, -⟩ :=
      trace_final_replay hsuf codeFinal_endS hpendS codeFinal_endZ hstartSZ hpendZ
    have hsec : (aReadOf (aTrEndZ ++ suf')).SecretsZero declIso.outside declIso.clearance 0 := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndZ) (suf := suf')
        (P := fun m => m.label = 1 ∧ m.payload = 0) (fun p hp => by
          obtain ⟨c, m, h1, h2, h3, -⟩ := hsuf'prop p hp
          exact ⟨c, m, h1, h2, h3⟩)
      rw [hEv, aReadEndZ_events]
      apply secretsZero_ofList_append_recv
      · intro e he
        fin_cases he <;> first | exact True.intro | exact ⟨rfl, rfl⟩
      · intro e he
        obtain ⟨c, m, rfl, hlabel, hpayload⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel, hpayload⟩
    have hlowZ : (aReadOf (aTrEndZ ++ suf')).lowInputs declIso.outside declIso.clearance hwEnd.wall
        hwEnd.isolated 0 = [] := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndZ) (suf := suf')
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hsuf'prop p hp
          exact ⟨c, m, h1, h2⟩)
      rw [hEv, aReadEndZ_events]
      apply lowInputs_ofList_append_recv
      · intro e he
        fin_cases he <;> first | exact True.intro | rfl
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have hlowS : (aReadOf (aTrEndS ++ suf)).lowInputs declIso.outside declIso.clearance hwEnd.wall
        hwEnd.isolated 0 = [] := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndS) (suf := suf)
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hclass p hp
          exact ⟨c, m, h1, h2⟩)
      rw [hEv, aReadEndS_events]
      apply lowInputs_ofList_append_recv
      · intro e he
        fin_cases he <;> first | exact True.intro | rfl
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have houtZ : (aReadOf (aTrEndZ ++ suf')).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 =
        (aReadOf aTrEndZ).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndZ) (suf := suf')
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hsuf'prop p hp
          exact ⟨c, m, h1, h2⟩)
      have hpre : aReadOf aTrEndZ =
          Execution.ofList [Ev.ask 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 1, 0⟩,
            Ev.tick 0 1 true, Ev.touch 0 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.tick 0 1 false,
            Ev.touch 0 0 0, Ev.tick 0 40 false, Ev.touch 0 0 0, Ev.tick 0 30 false, Ev.touch 0 0 0,
            Ev.tick 0 26 false, Ev.touch 0 0 0, Ev.tick 0 0 false, Ev.touch 0 0 0,
            Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.endCtx 0 ((aZU9.ctl 0).atJoin aCode).ctlLab,
            Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) none := by
        unfold aReadOf
        rw [aReadEndZ_events]
      rw [hEv, aReadEndZ_events, hpre]
      apply lowOutputs_ofList_append_recv
      · intro e he
        fin_cases he <;> exact True.intro
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have houtS : (aReadOf (aTrEndS ++ suf)).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 =
        (aReadOf aTrEndS).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndS) (suf := suf)
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hclass p hp
          exact ⟨c, m, h1, h2⟩)
      have hpre : aReadOf aTrEndS =
          Execution.ofList [Ev.ask 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 1, 1⟩,
            Ev.tick 0 1 true, Ev.touch 0 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.tick 0 1 false,
            Ev.touch 0 0 0, Ev.tick 0 96 false, Ev.touch 0 0 0,
            Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.endCtx 0 ((aSU6.ctl 0).atJoin aCode).ctlLab,
            Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) none := by
        unfold aReadOf
        rw [aReadEndS_events]
      rw [hEv, aReadEndS_events, hpre]
      apply lowOutputs_ofList_append_recv
      · intro e he
        fin_cases he <;> exact True.intro
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have hshS : sharedSeen hwEnd (aTrEndS ++ suf) = [(fun _ => none, 1)] :=
      sharedSeen_append_recv rfl
    have hshZ : sharedSeen hwEnd (aTrEndZ ++ suf') = [(fun _ => none, 1)] :=
      sharedSeen_append_recv rfl
    have henS : enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndS ++ suf) =
        enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndS :=
      enabledChanges_append_final obsTimeA_endS codeFinal_endS lastState_aTrEndS_end
        (fun p hp => by
          obtain ⟨-, -, -, -, hfin, htl, -, -, -⟩ := hclass p hp
          exact ⟨hfin, htl⟩)
    have henZ : enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndZ ++ suf') =
        enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndZ :=
      enabledChanges_append_final obsTimeA_endZ codeFinal_endZ lastState_aTrEndZ_end
        (fun p hp => by
          obtain ⟨-, -, -, -, -, hfin, htl, -, -, -⟩ := hsuf'prop p hp
          exact ⟨hfin, htl⟩)
    refine ⟨aTrEndZ ++ suf', ?_, ⟨suf', rfl⟩, hsec, by rw [hlowZ, hlowS], ?_,
      by rw [houtZ, houtS, aReadEndZ_lowOutputs, aReadEndS_lowOutputs],
      by rw [hshZ, hshS], by rw [henZ, henS, aEnabledChangesEndZ, aEnabledChangesEndS]⟩
    · exact trace_append_last endTraceZ (by
        rw [lastState_aTrEndZ_end]
        exact hsuf'tr)
    · rw [noiseOf_append_recv (fun p hp => by
          obtain ⟨c, m, h1, -⟩ := hsuf'prop p hp
          exact ⟨c, m, h1⟩),
        noiseOf_append_recv (fun p hp => by
          obtain ⟨c, m, h1, -⟩ := hclass p hp
          exact ⟨c, m, h1⟩),
        aTrEndZ_noise, aTrEndS_noise]
  · intro z' hztr hpre
    obtain ⟨suf', rfl⟩ := hpre
    have hsuf' : Trace (CStep aEndCode declIso hwEnd) aEndZ suf' := by
      have h := trace_append_suffix endTraceZ hztr
      rwa [lastState_aTrEndZ_end] at h
    have hpendS : aEndS.ref.devPending = [] := rfl
    have hpendZ : aEndZ.ref.devPending = [] := rfl
    have hclass' := trace_final_classify hsuf' codeFinal_endZ hpendZ
    have hstartSZ : aEndZ.ref.started = aEndS.ref.started := by
      funext c
      cases c with
      | zero => rfl
      | succ n => rfl
    obtain ⟨suf, hsuftr, hsufprop, -⟩ :=
      trace_final_replay hsuf' codeFinal_endZ hpendZ codeFinal_endS hstartSZ.symm hpendS
    have hlowZ : (aReadOf (aTrEndZ ++ suf')).lowInputs declIso.outside declIso.clearance hwEnd.wall
        hwEnd.isolated 0 = [] := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndZ) (suf := suf')
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hclass' p hp
          exact ⟨c, m, h1, h2⟩)
      rw [hEv, aReadEndZ_events]
      apply lowInputs_ofList_append_recv
      · intro e he
        fin_cases he <;> first | exact True.intro | rfl
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have hlowS : (aReadOf (aTrEndS ++ suf)).lowInputs declIso.outside declIso.clearance hwEnd.wall
        hwEnd.isolated 0 = [] := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndS) (suf := suf)
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hsufprop p hp
          exact ⟨c, m, h1, h2⟩)
      rw [hEv, aReadEndS_events]
      apply lowInputs_ofList_append_recv
      · intro e he
        fin_cases he <;> first | exact True.intro | rfl
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have houtZ : (aReadOf (aTrEndZ ++ suf')).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 =
        (aReadOf aTrEndZ).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndZ) (suf := suf')
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hclass' p hp
          exact ⟨c, m, h1, h2⟩)
      have hpre : aReadOf aTrEndZ =
          Execution.ofList [Ev.ask 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 1, 0⟩,
            Ev.tick 0 1 true, Ev.touch 0 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.tick 0 1 false,
            Ev.touch 0 0 0, Ev.tick 0 40 false, Ev.touch 0 0 0, Ev.tick 0 30 false, Ev.touch 0 0 0,
            Ev.tick 0 26 false, Ev.touch 0 0 0, Ev.tick 0 0 false, Ev.touch 0 0 0,
            Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.endCtx 0 ((aZU9.ctl 0).atJoin aCode).ctlLab,
            Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) none := by
        unfold aReadOf
        rw [aReadEndZ_events]
      rw [hEv, aReadEndZ_events, hpre]
      apply lowOutputs_ofList_append_recv
      · intro e he
        fin_cases he <;> exact True.intro
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have houtS : (aReadOf (aTrEndS ++ suf)).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 =
        (aReadOf aTrEndS).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 := by
      obtain ⟨E', hEv, hE'⟩ := aReadOf_append (tr := aTrEndS) (suf := suf)
        (P := fun m => m.label = 1) (fun p hp => by
          obtain ⟨c, m, h1, h2, -⟩ := hsufprop p hp
          exact ⟨c, m, h1, h2⟩)
      have hpre : aReadOf aTrEndS =
          Execution.ofList [Ev.ask 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 1, 1⟩,
            Ev.tick 0 1 true, Ev.touch 0 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.tick 0 1 false,
            Ev.touch 0 0 0, Ev.tick 0 96 false, Ev.touch 0 0 0,
            Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.endCtx 0 ((aSU6.ctl 0).atJoin aCode).ctlLab,
            Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) none := by
        unfold aReadOf
        rw [aReadEndS_events]
      rw [hEv, aReadEndS_events, hpre]
      apply lowOutputs_ofList_append_recv
      · intro e he
        fin_cases he <;> exact True.intro
      · intro e he
        obtain ⟨c, m, rfl, hlabel⟩ := hE' e he
        exact ⟨c, AB.toMessage m, rfl, hlabel⟩
    have hshS : sharedSeen hwEnd (aTrEndS ++ suf) = [(fun _ => none, 1)] :=
      sharedSeen_append_recv rfl
    have hshZ : sharedSeen hwEnd (aTrEndZ ++ suf') = [(fun _ => none, 1)] :=
      sharedSeen_append_recv rfl
    have henS : enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndS ++ suf) =
        enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndS :=
      enabledChanges_append_final obsTimeA_endS codeFinal_endS lastState_aTrEndS_end
        (fun p hp => by
          obtain ⟨-, -, -, -, -, hfin, htl, -, -, -⟩ := hsufprop p hp
          exact ⟨hfin, htl⟩)
    have henZ : enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndZ ++ suf') =
        enabledChanges aEndCode declIso hwEnd aU0 0 aTrEndZ :=
      enabledChanges_append_final obsTimeA_endZ codeFinal_endZ lastState_aTrEndZ_end
        (fun p hp => by
          obtain ⟨-, -, -, -, hfin, htl, -, -, -⟩ := hclass' p hp
          exact ⟨hfin, htl⟩)
    refine ⟨aTrEndS ++ suf, ?_, ⟨suf, rfl⟩, by rw [hlowZ, hlowS], ?_,
      by rw [houtZ, houtS, aReadEndZ_lowOutputs, aReadEndS_lowOutputs],
      by rw [hshZ, hshS], by rw [henZ, henS, aEnabledChangesEndZ, aEnabledChangesEndS]⟩
    · exact trace_append_last endTraceS (by
        rw [lastState_aTrEndS_end]
        exact hsuftr)
    · rw [noiseOf_append_recv (fun p hp => by
          obtain ⟨c, m, h1, -⟩ := hclass' p hp
          exact ⟨c, m, h1⟩),
        noiseOf_append_recv (fun p hp => by
          obtain ⟨c, m, h1, -⟩ := hsufprop p hp
          exact ⟨c, m, h1⟩),
        aTrEndZ_noise, aTrEndS_noise]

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
      (aReadOf (aTrEndS.take 7 ++ suf)).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 =
        (aReadOf (aTrEndZ.take 10 ++ suf')).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 ∧
      noiseOf (aTrEndS.take 7 ++ suf) = noiseOf (aTrEndZ.take 10 ++ suf') ∧
      (aReadOf (aTrEndS.take 7 ++ suf)).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 =
        (aReadOf (aTrEndZ.take 10 ++ suf')).lowOutputs hwEnd declIso.outside hwEnd.confined
          declIso.clearance declIso.release declIso.channelLevel declIso.level hwEnd.isolated 0 ∧
      sharedSeen hwEnd (aTrEndS.take 7 ++ suf) = sharedSeen hwEnd (aTrEndZ.take 10 ++ suf') ∧
      enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndS.take 7 ++ suf) =
        enabledChanges aEndCode declIso hwEnd aU0 0 (aTrEndZ.take 10 ++ suf') ∧
      (aReadOf (aTrEndZ.take 10 ++ suf')).SecretsZero declIso.outside declIso.clearance 0 := by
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
