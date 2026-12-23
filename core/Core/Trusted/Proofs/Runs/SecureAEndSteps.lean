module

public import Core.Trusted.Proofs.Runs.SecureAIsolatedC
public import Core.Trusted.Proofs.Runs.SecureAEndReach
import Mathlib.Tactic.IntervalCases

/-
  The secrecy leg over A at a finishing run, with its extension clauses: the program of `SecureAStates`
  ending with a stop instead of looping, under the isolated declarations and hardware without crashes.
  From its final states no step is possible, so every extension of the two runs is the run itself, and
  the extension clauses of `CodeModel.SecureA` hold of this pair with the same observations as the
  matching clause; the restarted runs after a crash are not classified here.
-/

@[expose] public section

namespace Gabbro.Core.Ref


/-- The isolated hardware, without crashes: from a final run no step is possible. -/
def hwEnd : Hw := hwIso

/-- The duration `CStep.act` charges under `hwEnd`. -/
def aDurEnd (i : Instr) (u : CSys) : Nat :=
  hwEnd.dur i (u.uarch (hwEnd.timingCell (u.ref.dom 0))) (ctlView u.ref (u.ctl 0) i)


/-- The state after the secret run stops. -/
noncomputable def aEndS : CSys := ⟨Step.apply (applyOpt aSU7.ref (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab))) (.tick 0 (aDurEnd .stop aSU7) false),
  upd aSU7.ctl 0 (((aSU7.ctl 0).atJoin aEndCode).cleared),
  upd aSU7.uarch (hwEnd.timingCell (aSU7.ref.dom 0))
    (hwEnd.touch (aSU7.uarch (hwEnd.timingCell (aSU7.ref.dom 0))) .stop (touchOf aSU7.ref (aSU7.ctl 0) (((aSU7.ctl 0).atJoin aEndCode).cleared) .stop)),
  aSU7.timeline ++ [(0, (applyOpt aSU7.ref (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab))).dom 0, aDurEnd .stop aSU7)]⟩

/-- The state after the zeroed run stops. -/
noncomputable def aEndZ : CSys := ⟨Step.apply (applyOpt aZU10.ref (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab))) (.tick 0 (aDurEnd .stop aZU10) false),
  upd aZU10.ctl 0 (((aZU10.ctl 0).atJoin aEndCode).cleared),
  upd aZU10.uarch (hwEnd.timingCell (aZU10.ref.dom 0))
    (hwEnd.touch (aZU10.uarch (hwEnd.timingCell (aZU10.ref.dom 0))) .stop (touchOf aZU10.ref (aZU10.ctl 0) (((aZU10.ctl 0).atJoin aEndCode).cleared) .stop)),
  aZU10.timeline ++ [(0, (applyOpt aZU10.ref (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab))).dom 0, aDurEnd .stop aZU10)]⟩

theorem endStepSTake1 : CStep aEndCode declIso hwEnd aSU1 (some (.act 0 none (visibleTo aSU1.ref none) (aDurEnd (.take 0 0) aSU1) (hwEnd.timingCell (aSU1.ref.dom 0)) (hwEnd.touch (aSU1.uarch (hwEnd.timingCell (aSU1.ref.dom 0))) (.take 0 0) (touchOf aSU1.ref (aSU1.ctl 0) { ((aSU1.ctl 0).atJoin aCode) with msg := upd ((aSU1.ctl 0).atJoin aCode).msg 0 (newestReceived aSU1.ref 0 (((aSU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU1.ctl 0).atJoin aCode).lab 0) ((aSU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU1.ctl 0).atJoin aCode).taken 0 aSU1.ref.received.length, pc := ((aSU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSTake1 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)

theorem endStepZTake1 : CStep aEndCode declIso hwEnd aZU1 (some (.act 0 none (visibleTo aZU1.ref none) (aDurEnd (.take 0 0) aZU1) (hwEnd.timingCell (aZU1.ref.dom 0)) (hwEnd.touch (aZU1.uarch (hwEnd.timingCell (aZU1.ref.dom 0))) (.take 0 0) (touchOf aZU1.ref (aZU1.ctl 0) { ((aZU1.ctl 0).atJoin aCode) with msg := upd ((aZU1.ctl 0).atJoin aCode).msg 0 (newestReceived aZU1.ref 0 (((aZU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU1.ctl 0).atJoin aCode).lab 0) ((aZU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU1.ctl 0).atJoin aCode).taken 0 aZU1.ref.received.length, pc := ((aZU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZTake1 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)

theorem endStepS1 : CStep aEndCode declIso hwEnd aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDurEnd (.ask 0) aU0) (hwEnd.timingCell (aU0.ref.dom 0)) (hwEnd.touch (aU0.uarch (hwEnd.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf aU0.ref (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aSU1 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem endStepS2 : CStep aEndCode declIso hwEnd aSU1 (some (.env (.recv 0 ⟨0, 1, 1⟩))) aSU2 := by
  refine CStep.env ⟨rfl, rfl, ?_⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩
  · refine ⟨?_, fun hr _ => (hr rfl).elim⟩
    show (1 : Nat) < 2 ^ 64
    omega

theorem endStepS3 : CStep aEndCode declIso hwEnd aSU2 (some (.act 0 none (visibleTo aSU2.ref none) (aDurEnd (.take 0 0) aSU2) (hwEnd.timingCell (aSU2.ref.dom 0)) (hwEnd.touch (aSU2.uarch (hwEnd.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf aSU2.ref (aSU2.ctl 0) { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSU3 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_closed (Nat.lt_irrefl 1))

theorem endStepS4 : CStep aEndCode declIso hwEnd aSU3 (some (.act 0 none (visibleTo aSU3.ref none) (aDurEnd (.msgPayload 1 0) aSU3) (hwEnd.timingCell (aSU3.ref.dom 0)) (hwEnd.touch (aSU3.uarch (hwEnd.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf aSU3.ref (aSU3.ctl 0) ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aSU4 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem endStepS5 : CStep aEndCode declIso hwEnd aSU4 (some (.act 0 none (visibleTo aSU4.ref none) (aDurEnd (.branch 1 8) aSU4) (hwEnd.timingCell (aSU4.ref.dom 0)) (hwEnd.touch (aSU4.uarch (hwEnd.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf aSU4.ref (aSU4.ctl 0) (((aSU4.ctl 0).atJoin aCode).branched 1 8) (.branch 1 8))) false)) aSU5 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchTaken 1 8 (by show (1 : Nat) ≠ 0; omega)

theorem endStepS6 : CStep aEndCode declIso hwEnd aSU5 (some (.act 0 none (visibleTo aSU5.ref none) (aDurEnd (.arith .add 5 6 6) aSU5) (hwEnd.timingCell (aSU5.ref.dom 0)) (hwEnd.touch (aSU5.uarch (hwEnd.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf aSU5.ref (aSU5.ctl 0) ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 5 6 6))) false)) aSU6 := by
  have hEq : ((aSU5.ctl 0).atJoin aEndCode) = ((aSU5.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd8 : ((some 9 : Option Nat) != some 8) = true := rfl
    simp only [aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd8]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.arith .add 5 6 6

theorem endStepS7 : CStep aEndCode declIso hwEnd aSU6 (some (.act 0 (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q)))) (visibleTo aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (aDurEnd (.send 0 7 0 0 false none) aSU6) (hwEnd.timingCell (aSU6.ref.dom 0)) (hwEnd.touch (aSU6.uarch (hwEnd.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf aSU6.ref (aSU6.ctl 0) (((aSU6.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aSU7 := by
  have hEq : ((aSU6.ctl 0).atJoin aEndCode) = ((aSU6.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd8 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd9 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd8, hd9]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.send 0 7 0 0 false none

theorem endStepZ1 : CStep aEndCode declIso hwEnd aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDurEnd (.ask 0) aU0) (hwEnd.timingCell (aU0.ref.dom 0)) (hwEnd.touch (aU0.uarch (hwEnd.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf aU0.ref (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aZU1 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem endStepZ2 : CStep aEndCode declIso hwEnd aZU1 (some (.env (.recv 0 ⟨0, 1, 0⟩))) aZU2 := by
  refine CStep.env ⟨rfl, rfl, ?_⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩
  · refine ⟨?_, fun hr _ => (hr rfl).elim⟩
    show (0 : Nat) < 2 ^ 64
    omega

theorem endStepZ3 : CStep aEndCode declIso hwEnd aZU2 (some (.act 0 none (visibleTo aZU2.ref none) (aDurEnd (.take 0 0) aZU2) (hwEnd.timingCell (aZU2.ref.dom 0)) (hwEnd.touch (aZU2.uarch (hwEnd.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf aZU2.ref (aZU2.ctl 0) { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZU3 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_closed (Nat.lt_irrefl 1))

theorem endStepZ4 : CStep aEndCode declIso hwEnd aZU3 (some (.act 0 none (visibleTo aZU3.ref none) (aDurEnd (.msgPayload 1 0) aZU3) (hwEnd.timingCell (aZU3.ref.dom 0)) (hwEnd.touch (aZU3.uarch (hwEnd.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf aZU3.ref (aZU3.ctl 0) ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aZU4 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem endStepZ5 : CStep aEndCode declIso hwEnd aZU4 (some (.act 0 none (visibleTo aZU4.ref none) (aDurEnd (.branch 1 8) aZU4) (hwEnd.timingCell (aZU4.ref.dom 0)) (hwEnd.touch (aZU4.uarch (hwEnd.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf aZU4.ref (aZU4.ctl 0) (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)) (.branch 1 8))) false)) aZU5 := by
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchNext 1 8 (by show (0 : Nat) = 0; rfl)

theorem endStepZ6 : CStep aEndCode declIso hwEnd aZU5 (some (.act 0 none (visibleTo aZU5.ref none) (aDurEnd (.arith .add 2 6 6) aZU5) (hwEnd.timingCell (aZU5.ref.dom 0)) (hwEnd.touch (aZU5.uarch (hwEnd.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf aZU5.ref (aZU5.ctl 0) ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 2 6 6))) false)) aZU6 := by
  have hEq : ((aZU5.ctl 0).atJoin aEndCode) = ((aZU5.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    simp only [aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.arith .add 2 6 6

theorem endStepZ7 : CStep aEndCode declIso hwEnd aZU6 (some (.act 0 none (visibleTo aZU6.ref none) (aDurEnd (.arith .add 3 6 6) aZU6) (hwEnd.timingCell (aZU6.ref.dom 0)) (hwEnd.touch (aZU6.uarch (hwEnd.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf aZU6.ref (aZU6.ctl 0) ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 3 6 6))) false)) aZU7 := by
  have hEq : ((aZU6.ctl 0).atJoin aEndCode) = ((aZU6.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd5 : ((some 9 : Option Nat) != some 5) = true := rfl
    simp only [aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4, hd5]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.arith .add 3 6 6

theorem endStepZ8 : CStep aEndCode declIso hwEnd aZU7 (some (.act 0 none (visibleTo aZU7.ref none) (aDurEnd (.arith .add 4 6 6) aZU7) (hwEnd.timingCell (aZU7.ref.dom 0)) (hwEnd.touch (aZU7.uarch (hwEnd.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf aZU7.ref (aZU7.ctl 0) ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 4 6 6))) false)) aZU8 := by
  have hEq : ((aZU7.ctl 0).atJoin aEndCode) = ((aZU7.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd5 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd6 : ((some 9 : Option Nat) != some 6) = true := rfl
    simp only [aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4, hd5, hd6]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.arith .add 4 6 6

theorem endStepZ9 : CStep aEndCode declIso hwEnd aZU8 (some (.act 0 none (visibleTo aZU8.ref none) (aDurEnd (.jump 9) aZU8) (hwEnd.timingCell (aZU8.ref.dom 0)) (hwEnd.touch (aZU8.uarch (hwEnd.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf aZU8.ref (aZU8.ctl 0) { ((aZU8.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aZU9 := by
  have hEq : ((aZU8.ctl 0).atJoin aEndCode) = ((aZU8.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd5 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd6 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd7 : ((some 9 : Option Nat) != some 7) = true := rfl
    simp only [aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4, hd5, hd6, hd7]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.jump 9

theorem endStepZ10 : CStep aEndCode declIso hwEnd aZU9 (some (.act 0 (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q)))) (visibleTo aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (aDurEnd (.send 0 7 0 0 false none) aZU9) (hwEnd.timingCell (aZU9.ref.dom 0)) (hwEnd.touch (aZU9.uarch (hwEnd.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf aZU9.ref (aZU9.ctl 0) (((aZU9.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aZU10 := by
  have hEq : ((aZU9.ctl 0).atJoin aEndCode) = ((aZU9.ctl 0).atJoin aCode) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd5 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd6 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd7 : ((some 9 : Option Nat) != some 7) = true := rfl
    have hd9 : ((some 9 : Option Nat) != some 9) = false := rfl
    simp only [aZU9, aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF, aPreset,
      Ctl.init, Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4, hd5, hd6, hd7, hd9]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.send 0 7 0 0 false none

/-- The stop step of the secret run. -/
theorem endStepS : CStep aEndCode declIso hwEnd aSU7 (some (.act 0 (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab))
    (visibleTo aSU7.ref (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab))) (aDurEnd .stop aSU7) (hwEnd.timingCell (aSU7.ref.dom 0))
    (hwEnd.touch (aSU7.uarch (hwEnd.timingCell (aSU7.ref.dom 0))) .stop
      (touchOf aSU7.ref (aSU7.ctl 0) (((aSU7.ctl 0).atJoin aEndCode).cleared) .stop)) false)) aEndS := by
  have hEq : ((aSU7.ctl 0).atJoin aEndCode) = (aSU7.ctl 0) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd8 : ((some 9 : Option Nat) != some 8) = true := rfl
    have hd9 : ((some 9 : Option Nat) != some 9) = false := rfl
    have hd10 : ((some 9 : Option Nat) != some 10) = true := rfl
    simp only [aSU7, aSU6, aSU5, aSU4, aSU3, aSU2, aSU1, aU0, aCtlFun, aCtlF, aPreset, Ctl.init,
      Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons, List.filter_nil,
      joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true, if_false,
      eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd8, hd9, hd10]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.stop

/-- The stop step of the zeroed run. -/
theorem endStepZ : CStep aEndCode declIso hwEnd aZU10 (some (.act 0 (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab))
    (visibleTo aZU10.ref (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab))) (aDurEnd .stop aZU10) (hwEnd.timingCell (aZU10.ref.dom 0))
    (hwEnd.touch (aZU10.uarch (hwEnd.timingCell (aZU10.ref.dom 0))) .stop
      (touchOf aZU10.ref (aZU10.ctl 0) (((aZU10.ctl 0).atJoin aEndCode).cleared) .stop)) false)) aEndZ := by
  have hEq : ((aZU10.ctl 0).atJoin aEndCode) = (aZU10.ctl 0) := by
    have he0 : aCode.entry 0 = 0 := rfl
    have hd4 : ((some 9 : Option Nat) != some 4) = true := rfl
    have hd5 : ((some 9 : Option Nat) != some 5) = true := rfl
    have hd6 : ((some 9 : Option Nat) != some 6) = true := rfl
    have hd7 : ((some 9 : Option Nat) != some 7) = true := rfl
    have hd9 : ((some 9 : Option Nat) != some 9) = false := rfl
    have hd10 : ((some 9 : Option Nat) != some 10) = true := rfl
    simp only [aZU10, aZU9, aZU8, aZU7, aZU6, aZU5, aZU4, aZU3, aZU2, aZU1, aU0, aCtlFun, aCtlF,
      aPreset, Ctl.init, Ctl.atJoin, Ctl.branched, Ctl.set, Ctl.next, upd, List.filter_cons,
      List.filter_nil, joinAt_aCode_3, joinAt_aEndCode_3, bne_self_eq_false, Bool.false_eq_true,
      if_false, eq_self_iff_true, if_true, he0, Nat.reduceAdd, hd4, hd5, hd6, hd7, hd9, hd10]
  refine @CStep.act aEndCode declIso hwEnd _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hEq]
    exact Exec.stop

/-- The ending secret run: the seven choices of `aTrS`, events as under `hwEnd`, then the stop. -/
noncomputable def aTrEndS : List (Option CEv × CSys) := aTrS ++
  [(some (.act 0 (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab)) (visibleTo aSU7.ref (some (.endCtx 0 ((aSU7.ctl 0).atJoin aEndCode).ctlLab))) (aDurEnd .stop aSU7)
    (hwEnd.timingCell (aSU7.ref.dom 0))
    (hwEnd.touch (aSU7.uarch (hwEnd.timingCell (aSU7.ref.dom 0))) .stop
      (touchOf aSU7.ref (aSU7.ctl 0) (((aSU7.ctl 0).atJoin aEndCode).cleared) .stop)) false), aEndS)]

/-- The ending zeroed run. -/
noncomputable def aTrEndZ : List (Option CEv × CSys) := aTrZ ++
  [(some (.act 0 (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab)) (visibleTo aZU10.ref (some (.endCtx 0 ((aZU10.ctl 0).atJoin aEndCode).ctlLab))) (aDurEnd .stop aZU10)
    (hwEnd.timingCell (aZU10.ref.dom 0))
    (hwEnd.touch (aZU10.uarch (hwEnd.timingCell (aZU10.ref.dom 0))) .stop
      (touchOf aZU10.ref (aZU10.ctl 0) (((aZU10.ctl 0).atJoin aEndCode).cleared) .stop)) false), aEndZ)]

theorem endTraceS : Trace (CStep aEndCode declIso hwEnd) aU0 aTrEndS :=
  Trace.cons endStepS1 (Trace.cons endStepS2 (Trace.cons endStepS3 (Trace.cons endStepS4
    (Trace.cons endStepS5 (Trace.cons endStepS6 (Trace.cons endStepS7 (Trace.cons endStepS
      (Trace.nil _))))))))

theorem endTraceZ : Trace (CStep aEndCode declIso hwEnd) aU0 aTrEndZ :=
  Trace.cons endStepZ1 (Trace.cons endStepZ2 (Trace.cons endStepZ3 (Trace.cons endStepZ4
    (Trace.cons endStepZ5 (Trace.cons endStepZ6 (Trace.cons endStepZ7 (Trace.cons endStepZ8
      (Trace.cons endStepZ9 (Trace.cons endStepZ10 (Trace.cons endStepZ (Trace.nil _)))))))))))

/-- The state of the ending secret run after `j` choices. -/
noncomputable def aEndSState (j : Nat) : CSys := if j = 8 then aEndS else aSState j

/-- The state of the ending zeroed run after `j` choices. -/
noncomputable def aEndZState (j : Nat) : CSys := if j = 11 then aEndZ else aZState j

/-- The state after `j` choices of the ending secret run is the `j`-th named state. -/
theorem lastState_aTrEndS (j : Nat) (hj : j ≤ 8) : lastState aU0 (aTrEndS.take j) = aEndSState j := by
  interval_cases j <;> rfl

/-- The state after `j` choices of the ending zeroed run is the `j`-th named state. -/
theorem lastState_aTrEndZ (j : Nat) (hj : j ≤ 11) : lastState aU0 (aTrEndZ.take j) = aEndZState j := by
  interval_cases j <;> rfl

/-- A step labelled by an action of `c` starts from a state in which `c` is started. -/
theorem started_of_act_end {u : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool} {t : CSys}
    (h : CStep aEndCode declIso hwEnd u (some (.act c r v d cell w rd)) t) : u.ref.started c = true := by
  cases h with
  | act hfin hout hstarted hend hinstr hex => exact hstarted

