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
      [.ask 0 0, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨0, 1, 1⟩, .tick 0 1 true, .touch 0 0 0, .tick 0 1 false,
        .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .tick 0 96 false, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none,
        .tick 0 1 false, .touch 0 0 0, .endCtx 0 ((aSU6.ctl 0).atJoin aCode).ctlLab, .tick 0 1 false, .touch 0 0 0] := by
  have h6 : ((aSU6.ctl 0).atJoin aCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd89, hd99]
  have h7 : ((aSU7.ctl 0).atJoin aEndCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aSU7, aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd89, hd99]
  unfold aTrEndS aTrS
  rw [h6, h7]
  rfl

/-- The events of the ending zeroed run. -/
theorem aReadEndZ_events :
    AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit (aTrEndZ.map Prod.fst)) =
      [.ask 0 0, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨0, 1, 0⟩, .tick 0 1 true, .touch 0 0 0, .tick 0 1 false,
        .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .tick 0 40 false, .touch 0 0 0, .tick 0 30 false, .touch 0 0 0,
        .tick 0 26 false, .touch 0 0 0, .tick 0 0 false, .touch 0 0 0, .send 0 ⟨0, 0, 0⟩ 0 false none, .tick 0 1 false,
        .touch 0 0 0, .endCtx 0 ((aZU9.ctl 0).atJoin aCode).ctlLab, .tick 0 1 false, .touch 0 0 0] := by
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
  have h10 : ((aZU10.ctl 0).atJoin aEndCode).ctlLab = 0 := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd49 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd59 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd69 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd79 : ((some 9 : Option Nat) != some 7) = true := rfl
    have hd89 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd99 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aZU10, aZU9, aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset,
      Ctl.init, Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false, Ctl.ctlLab, List.foldl_cons, List.foldl_nil,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd49, hd59, hd69, hd79, hd89, hd99]
  unfold aTrEndZ aTrZ
  rw [h9, h10]
  rfl

/-- No timed input at level `0` in the ending secret run. -/
theorem aReadEndS_lowInputs :
    (aReadOf aTrEndS).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 = [] := by
  unfold aReadOf
  rw [aReadEndS_events]
  rfl

/-- No timed input at level `0` in the ending zeroed run. -/
theorem aReadEndZ_lowInputs :
    (aReadOf aTrEndZ).lowInputs declIso.outside declIso.clearance hwEnd.wall hwEnd.isolated 0 = [] := by
  unfold aReadOf
  rw [aReadEndZ_events]
  rfl

/-- The timed observations of the ending secret run at level `0`: the question at `1`, the send at `101`
    and the end at `102`, all at wall times. -/
theorem aReadEndS_lowOutputs :
    (aReadOf aTrEndS).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwEnd.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101),
        (Gabbro.Core.Axiomatic.Obs.ctxEnded 0, 102)] := by
  unfold aReadOf
  rw [aReadEndS_events]
  rfl

/-- The same timed observations of the ending zeroed run. -/
theorem aReadEndZ_lowOutputs :
    (aReadOf aTrEndZ).lowOutputs hwEnd declIso.outside hwEnd.confined declIso.clearance declIso.release declIso.channelLevel
        declIso.level hwEnd.isolated 0 =
      [(Gabbro.Core.Axiomatic.Obs.asked 0 0, 1), (Gabbro.Core.Axiomatic.Obs.sent 0 0 0 0, 101),
        (Gabbro.Core.Axiomatic.Obs.ctxEnded 0, 102)] := by
  unfold aReadOf
  rw [aReadEndZ_events]
  rfl

/-- The zeroed ending run has zero secrets at level `0`. -/
theorem aReadEndZ_secretsZero : (aReadOf aTrEndZ).SecretsZero declIso.outside declIso.clearance 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i c m hi _
    unfold aReadOf at hi
    rw [aReadEndZ_events] at hi
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hlt24 : i < 24 := hlt
    interval_cases i <;> cases hi <;> rfl
  · intro i h e a d _ hout
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c b sz g o l k pu du ly shp cv hev hout _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh a shp hev hout _ _
    exact (Bool.false_ne_true hout).elim
  · intro i c d hh shp hev hout _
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

end Gabbro.Core.Ref
