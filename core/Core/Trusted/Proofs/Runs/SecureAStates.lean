module

public import Core.Trusted.Runs.Prob
public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Reading

/-
  The secrecy leg over A is satisfiable with a secret that changes the number of private steps: a program
  asks question `0`, takes its answer (of label `1`), and branches on its payload: `1` takes one tick of
  length `96`, `0` takes ticks of lengths `40`, `30`, `26` and a jump of length `0`, then both send `0`.
  The wall time of the send is `101` either way, the timed inputs at level `0` are empty either way (the
  answer is above `0`), the shared timing cells never change, no transient run or fault occurs, and the
  contexts that can act are context `0` at every prefix of both runs, so the change lists agree while the
  run lengths (`7` and `10` choices) and the per-step enabledness lists differ.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The program: ask, take, read the payload, branch on it to one tick of `96` or three ticks totalling
    `96`, then send `0` at channel `0` and loop. -/
def aCode : Code where
  instr := fun pc => match pc with
    | 0 => some (.ask 0)
    | 1 => some (.take 0 0)
    | 2 => some (.msgPayload 1 0)
    | 3 => some (.branch 1 8)
    | 4 => some (.arith .add 2 6 6)
    | 5 => some (.arith .add 3 6 6)
    | 6 => some (.arith .add 4 6 6)
    | 7 => some (.jump 9)
    | 8 => some (.arith .add 5 6 6)
    | 9 => some (.send 0 7 0 0 false none)
    | 10 => some (.jump 9)
    | _ => none
  entry := fun _ => 0

/-- Its declarations: no outside party, answers to every question of label `1`. -/
def aDecl : Decl where
  constDuration := none
  budget := fun _ => none
  memLimit := fun _ => none
  holdLimit := fun _ => none
  recover := fun _ => true
  outside := fun _ => false
  clearance := fun _ => 0
  release := fun _ _ => false
  level := fun _ => 0
  deterministic := false
  random := fun _ => []
  ends := []
  terminates := fun _ => false
  expected := fun _ => none
  privacy := fun _ => none
  guess := fun _ => none
  protocol := fun _ => none
  share := fun _ => none
  session := fun _ => none
  reach := fun _ => none
  faults := none
  qlabel := fun _ => 1

/-- Its hardware: an arithmetic instruction takes the value its target register preset holds, a jump takes
    nothing, every other instruction `1`; the wall clock is the total duration, touches change nothing, and
    no timing cell is shared with the outside. -/
def aHw : Hw := { hwZero with
  dur := fun i _ v => match i with
    | .arith _ r _ _ => v.reg r
    | .jump _ => 0
    | _ => 1
  wall := fun tl => (tl.map Prod.snd).sum, outsideTouches := fun _ => false }

/-- The preset registers: the durations of the arithmetic instructions, everything else `0`. -/
def aPreset : Reg → Nat := fun r => match r with
  | 2 => 40
  | 3 => 30
  | 4 => 26
  | 5 => 96
  | _ => 0

/-- The initial control of context `0`. -/
def aCtlF : Ctl := { Ctl.init aCode 0 with reg := aPreset }

/-- The initial controls: context `0` at its preset control, every other at its entry. -/
def aCtlFun : Ctx → Ctl := fun c => if c = 0 then aCtlF else Ctl.init aCode c

/-- The initial reference state: context `0` started, every other not. -/
def aRef0 : State := State.empty (fun _ => 0) none

/-- The initial system state. -/
def aU0 : CSys := ⟨aRef0, aCtlFun, fun _ => 0, []⟩

/-- The duration `CStep.act` charges for instruction `i` in state `u`, at context `0`. -/
def aDur (i : Instr) (u : CSys) : Nat :=
  aHw.dur i (u.uarch (aHw.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i)

/-- The state after the secret step at `aU0`. -/
def aSU1 : CSys := ⟨Step.apply (applyOpt aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (.tick 0 (aDur (.ask 0) aU0) false), upd aU0.ctl 0 ((aU0.ctl 0).next), upd aU0.uarch (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))), aU0.timeline ++ [(0, 0, aDur (.ask 0) aU0)]⟩

/-- The state after the secret answer arrives. -/
def aSU2 : CSys := ⟨(Step.recv 0 ⟨0, 1, 1⟩).apply aSU1.ref, aSU1.ctl, aSU1.uarch, aSU1.timeline⟩
/-- The state after the secret step at `aSU2`. -/
noncomputable def aSU3 : CSys := ⟨Step.apply (applyOpt aSU2.ref none) (.tick 0 (aDur (.take 0 0) aSU2) true), upd aSU2.ctl 0 { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 }, upd aSU2.uarch (aHw.timingCell (aSU2.ref.dom 0)) (aHw.touch (aSU2.uarch (aHw.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf (aSU2.ctl 0) { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))), aSU2.timeline ++ [(0, 0, aDur (.take 0 0) aSU2)]⟩

/-- The state after the secret step at `aSU3`. -/
noncomputable def aSU4 : CSys := ⟨Step.apply (applyOpt aSU3.ref none) (.tick 0 (aDur (.msgPayload 1 0) aSU3) false), upd aSU3.ctl 0 ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next), upd aSU3.uarch (aHw.timingCell (aSU3.ref.dom 0)) (aHw.touch (aSU3.uarch (aHw.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aSU3.ctl 0) ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))), aSU3.timeline ++ [(0, 0, aDur (.msgPayload 1 0) aSU3)]⟩

/-- The state after the secret step at `aSU4`. -/
noncomputable def aSU5 : CSys := ⟨Step.apply (applyOpt aSU4.ref none) (.tick 0 (aDur (.branch 1 8) aSU4) false), upd aSU4.ctl 0 (((aSU4.ctl 0).atJoin aCode).branched 1 8), upd aSU4.uarch (aHw.timingCell (aSU4.ref.dom 0)) (aHw.touch (aSU4.uarch (aHw.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf (aSU4.ctl 0) (((aSU4.ctl 0).atJoin aCode).branched 1 8) (.branch 1 8))), aSU4.timeline ++ [(0, 0, aDur (.branch 1 8) aSU4)]⟩

/-- The state after the secret step at `aSU5`. -/
noncomputable def aSU6 : CSys := ⟨Step.apply (applyOpt aSU5.ref none) (.tick 0 (aDur (.arith .add 5 6 6) aSU5) false), upd aSU5.ctl 0 ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next), upd aSU5.uarch (aHw.timingCell (aSU5.ref.dom 0)) (aHw.touch (aSU5.uarch (aHw.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf (aSU5.ctl 0) ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 5 6 6))), aSU5.timeline ++ [(0, 0, aDur (.arith .add 5 6 6) aSU5)]⟩

/-- The state after the secret step at `aSU6`. -/
noncomputable def aSU7 : CSys := ⟨Step.apply (applyOpt aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (.tick 0 (aDur (.send 0 7 0 0 false none) aSU6) false), upd aSU6.ctl 0 (((aSU6.ctl 0).atJoin aCode).next), upd aSU6.uarch (aHw.timingCell (aSU6.ref.dom 0)) (aHw.touch (aSU6.uarch (aHw.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aSU6.ctl 0) (((aSU6.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))), aSU6.timeline ++ [(0, 0, aDur (.send 0 7 0 0 false none) aSU6)]⟩

/-- The state after the secret step at `aSU7`. -/
noncomputable def aSU8 : CSys := ⟨Step.apply (applyOpt aSU7.ref none) (.tick 0 (aDur (.jump 9) aSU7) false), upd aSU7.ctl 0 { ((aSU7.ctl 0).atJoin aCode) with pc := 9 }, upd aSU7.uarch (aHw.timingCell (aSU7.ref.dom 0)) (aHw.touch (aSU7.uarch (aHw.timingCell (aSU7.ref.dom 0))) (.jump 9) (touchOf (aSU7.ctl 0) { ((aSU7.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))), aSU7.timeline ++ [(0, 0, aDur (.jump 9) aSU7)]⟩


/-- The state after the zeroed step at `aU0`. -/
def aZU1 : CSys := ⟨Step.apply (applyOpt aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (.tick 0 (aDur (.ask 0) aU0) false), upd aU0.ctl 0 ((aU0.ctl 0).next), upd aU0.uarch (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))), aU0.timeline ++ [(0, 0, aDur (.ask 0) aU0)]⟩

/-- The state after the zeroed answer arrives. -/
def aZU2 : CSys := ⟨(Step.recv 0 ⟨0, 1, 0⟩).apply aZU1.ref, aZU1.ctl, aZU1.uarch, aZU1.timeline⟩
/-- The state after the zeroed step at `aZU2`. -/
noncomputable def aZU3 : CSys := ⟨Step.apply (applyOpt aZU2.ref none) (.tick 0 (aDur (.take 0 0) aZU2) true), upd aZU2.ctl 0 { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 }, upd aZU2.uarch (aHw.timingCell (aZU2.ref.dom 0)) (aHw.touch (aZU2.uarch (aHw.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf (aZU2.ctl 0) { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))), aZU2.timeline ++ [(0, 0, aDur (.take 0 0) aZU2)]⟩

/-- The state after the zeroed step at `aZU3`. -/
noncomputable def aZU4 : CSys := ⟨Step.apply (applyOpt aZU3.ref none) (.tick 0 (aDur (.msgPayload 1 0) aZU3) false), upd aZU3.ctl 0 ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next), upd aZU3.uarch (aHw.timingCell (aZU3.ref.dom 0)) (aHw.touch (aZU3.uarch (aHw.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aZU3.ctl 0) ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))), aZU3.timeline ++ [(0, 0, aDur (.msgPayload 1 0) aZU3)]⟩

/-- The state after the zeroed step at `aZU4`. -/
noncomputable def aZU5 : CSys := ⟨Step.apply (applyOpt aZU4.ref none) (.tick 0 (aDur (.branch 1 8) aZU4) false), upd aZU4.ctl 0 (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)), upd aZU4.uarch (aHw.timingCell (aZU4.ref.dom 0)) (aHw.touch (aZU4.uarch (aHw.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf (aZU4.ctl 0) (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)) (.branch 1 8))), aZU4.timeline ++ [(0, 0, aDur (.branch 1 8) aZU4)]⟩

/-- The state after the zeroed step at `aZU5`. -/
noncomputable def aZU6 : CSys := ⟨Step.apply (applyOpt aZU5.ref none) (.tick 0 (aDur (.arith .add 2 6 6) aZU5) false), upd aZU5.ctl 0 ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next), upd aZU5.uarch (aHw.timingCell (aZU5.ref.dom 0)) (aHw.touch (aZU5.uarch (aHw.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf (aZU5.ctl 0) ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 2 6 6))), aZU5.timeline ++ [(0, 0, aDur (.arith .add 2 6 6) aZU5)]⟩

/-- The state after the zeroed step at `aZU6`. -/
noncomputable def aZU7 : CSys := ⟨Step.apply (applyOpt aZU6.ref none) (.tick 0 (aDur (.arith .add 3 6 6) aZU6) false), upd aZU6.ctl 0 ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next), upd aZU6.uarch (aHw.timingCell (aZU6.ref.dom 0)) (aHw.touch (aZU6.uarch (aHw.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf (aZU6.ctl 0) ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 3 6 6))), aZU6.timeline ++ [(0, 0, aDur (.arith .add 3 6 6) aZU6)]⟩

/-- The state after the zeroed step at `aZU7`. -/
noncomputable def aZU8 : CSys := ⟨Step.apply (applyOpt aZU7.ref none) (.tick 0 (aDur (.arith .add 4 6 6) aZU7) false), upd aZU7.ctl 0 ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next), upd aZU7.uarch (aHw.timingCell (aZU7.ref.dom 0)) (aHw.touch (aZU7.uarch (aHw.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf (aZU7.ctl 0) ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 4 6 6))), aZU7.timeline ++ [(0, 0, aDur (.arith .add 4 6 6) aZU7)]⟩

/-- The state after the zeroed step at `aZU8`. -/
noncomputable def aZU9 : CSys := ⟨Step.apply (applyOpt aZU8.ref none) (.tick 0 (aDur (.jump 9) aZU8) false), upd aZU8.ctl 0 { ((aZU8.ctl 0).atJoin aCode) with pc := 9 }, upd aZU8.uarch (aHw.timingCell (aZU8.ref.dom 0)) (aHw.touch (aZU8.uarch (aHw.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf (aZU8.ctl 0) { ((aZU8.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))), aZU8.timeline ++ [(0, 0, aDur (.jump 9) aZU8)]⟩

/-- The state after the zeroed step at `aZU9`. -/
noncomputable def aZU10 : CSys := ⟨Step.apply (applyOpt aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (.tick 0 (aDur (.send 0 7 0 0 false none) aZU9) false), upd aZU9.ctl 0 (((aZU9.ctl 0).atJoin aCode).next), upd aZU9.uarch (aHw.timingCell (aZU9.ref.dom 0)) (aHw.touch (aZU9.uarch (aHw.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aZU9.ctl 0) (((aZU9.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))), aZU9.timeline ++ [(0, 0, aDur (.send 0 7 0 0 false none) aZU9)]⟩

/-- The state after the zeroed step at `aZU10`. -/
noncomputable def aZU11 : CSys := ⟨Step.apply (applyOpt aZU10.ref none) (.tick 0 (aDur (.jump 9) aZU10) false), upd aZU10.ctl 0 { ((aZU10.ctl 0).atJoin aCode) with pc := 9 }, upd aZU10.uarch (aHw.timingCell (aZU10.ref.dom 0)) (aHw.touch (aZU10.uarch (aHw.timingCell (aZU10.ref.dom 0))) (.jump 9) (touchOf (aZU10.ctl 0) { ((aZU10.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))), aZU10.timeline ++ [(0, 0, aDur (.jump 9) aZU10)]⟩

open Classical in
/-- `CStep.act` premises that are the same at every state of the two runs are discharged inline
    in each step lemma below: context `0` is started and not ended, no context is outside, the initial
    clock premise is vacuous for these steps. -/

theorem aStepS1 : CStep aCode aDecl aHw aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aSU1 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem aStepS3 : CStep aCode aDecl aHw aSU2 (some (.act 0 none (visibleTo aSU2.ref none) (aDur (.take 0 0) aSU2) (aHw.timingCell (aSU2.ref.dom 0)) (aHw.touch (aSU2.uarch (aHw.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf (aSU2.ctl 0) { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSU3 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.take 0 0

theorem aStepS4 : CStep aCode aDecl aHw aSU3 (some (.act 0 none (visibleTo aSU3.ref none) (aDur (.msgPayload 1 0) aSU3) (aHw.timingCell (aSU3.ref.dom 0)) (aHw.touch (aSU3.uarch (aHw.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aSU3.ctl 0) ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aSU4 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem aStepS5 : CStep aCode aDecl aHw aSU4 (some (.act 0 none (visibleTo aSU4.ref none) (aDur (.branch 1 8) aSU4) (aHw.timingCell (aSU4.ref.dom 0)) (aHw.touch (aSU4.uarch (aHw.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf (aSU4.ctl 0) (((aSU4.ctl 0).atJoin aCode).branched 1 8) (.branch 1 8))) false)) aSU5 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchTaken 1 8 (by show (1 : Nat) ≠ 0; omega)

theorem aStepS6 : CStep aCode aDecl aHw aSU5 (some (.act 0 none (visibleTo aSU5.ref none) (aDur (.arith .add 5 6 6) aSU5) (aHw.timingCell (aSU5.ref.dom 0)) (aHw.touch (aSU5.uarch (aHw.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf (aSU5.ctl 0) ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 5 6 6))) false)) aSU6 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 5 6 6

theorem aStepS7 : CStep aCode aDecl aHw aSU6 (some (.act 0 (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q)))) (visibleTo aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aSU6) (aHw.timingCell (aSU6.ref.dom 0)) (aHw.touch (aSU6.uarch (aHw.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aSU6.ctl 0) (((aSU6.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aSU7 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.send 0 7 0 0 false none

theorem aStepSFin : CStep aCode aDecl aHw aSU7 (some (.act 0 none (visibleTo aSU7.ref none) (aDur (.jump 9) aSU7) (aHw.timingCell (aSU7.ref.dom 0)) (aHw.touch (aSU7.uarch (aHw.timingCell (aSU7.ref.dom 0))) (.jump 9) (touchOf (aSU7.ctl 0) { ((aSU7.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aSU8 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem aStepZ1 : CStep aCode aDecl aHw aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aZU1 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem aStepZ3 : CStep aCode aDecl aHw aZU2 (some (.act 0 none (visibleTo aZU2.ref none) (aDur (.take 0 0) aZU2) (aHw.timingCell (aZU2.ref.dom 0)) (aHw.touch (aZU2.uarch (aHw.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf (aZU2.ctl 0) { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZU3 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.take 0 0

theorem aStepZ4 : CStep aCode aDecl aHw aZU3 (some (.act 0 none (visibleTo aZU3.ref none) (aDur (.msgPayload 1 0) aZU3) (aHw.timingCell (aZU3.ref.dom 0)) (aHw.touch (aZU3.uarch (aHw.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aZU3.ctl 0) ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aZU4 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem aStepZ5 : CStep aCode aDecl aHw aZU4 (some (.act 0 none (visibleTo aZU4.ref none) (aDur (.branch 1 8) aZU4) (aHw.timingCell (aZU4.ref.dom 0)) (aHw.touch (aZU4.uarch (aHw.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf (aZU4.ctl 0) (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)) (.branch 1 8))) false)) aZU5 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchNext 1 8 (by show (0 : Nat) = 0; rfl)

theorem aStepZ6 : CStep aCode aDecl aHw aZU5 (some (.act 0 none (visibleTo aZU5.ref none) (aDur (.arith .add 2 6 6) aZU5) (aHw.timingCell (aZU5.ref.dom 0)) (aHw.touch (aZU5.uarch (aHw.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf (aZU5.ctl 0) ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 2 6 6))) false)) aZU6 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 2 6 6

theorem aStepZ7 : CStep aCode aDecl aHw aZU6 (some (.act 0 none (visibleTo aZU6.ref none) (aDur (.arith .add 3 6 6) aZU6) (aHw.timingCell (aZU6.ref.dom 0)) (aHw.touch (aZU6.uarch (aHw.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf (aZU6.ctl 0) ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 3 6 6))) false)) aZU7 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 3 6 6

theorem aStepZ8 : CStep aCode aDecl aHw aZU7 (some (.act 0 none (visibleTo aZU7.ref none) (aDur (.arith .add 4 6 6) aZU7) (aHw.timingCell (aZU7.ref.dom 0)) (aHw.touch (aZU7.uarch (aHw.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf (aZU7.ctl 0) ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 4 6 6))) false)) aZU8 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 4 6 6

theorem aStepZ9 : CStep aCode aDecl aHw aZU8 (some (.act 0 none (visibleTo aZU8.ref none) (aDur (.jump 9) aZU8) (aHw.timingCell (aZU8.ref.dom 0)) (aHw.touch (aZU8.uarch (aHw.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf (aZU8.ctl 0) { ((aZU8.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aZU9 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem aStepZ10 : CStep aCode aDecl aHw aZU9 (some (.act 0 (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q)))) (visibleTo aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aZU9) (aHw.timingCell (aZU9.ref.dom 0)) (aHw.touch (aZU9.uarch (aHw.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aZU9.ctl 0) (((aZU9.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aZU10 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.send 0 7 0 0 false none

theorem aStepZFin : CStep aCode aDecl aHw aZU10 (some (.act 0 none (visibleTo aZU10.ref none) (aDur (.jump 9) aZU10) (aHw.timingCell (aZU10.ref.dom 0)) (aHw.touch (aZU10.uarch (aHw.timingCell (aZU10.ref.dom 0))) (.jump 9) (touchOf (aZU10.ctl 0) { ((aZU10.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aZU11 := by
  refine CStep.act ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem aStepS2 : CStep aCode aDecl aHw aSU1 (some (.env (.recv 0 ⟨0, 1, 1⟩))) aSU2 := by
  refine CStep.env (Or.inl ?_) ⟨rfl, rfl, ?_⟩
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · show (1 : Nat) < 2 ^ 64
    omega

theorem aStepZ2 : CStep aCode aDecl aHw aZU1 (some (.env (.recv 0 ⟨0, 1, 0⟩))) aZU2 := by
  refine CStep.env (Or.inl ?_) ⟨rfl, rfl, ?_⟩
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · show (0 : Nat) < 2 ^ 64
    omega

/-- The secret run: seven choices, the send at wall time `101`. -/
noncomputable def aTrS : List (Option CEv × CSys) := [(some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false), aSU1), (some (.env (.recv 0 ⟨0, 1, 1⟩)), aSU2), (some (.act 0 none (visibleTo aSU2.ref none) (aDur (.take 0 0) aSU2) (aHw.timingCell (aSU2.ref.dom 0)) (aHw.touch (aSU2.uarch (aHw.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf (aSU2.ctl 0) { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true), aSU3), (some (.act 0 none (visibleTo aSU3.ref none) (aDur (.msgPayload 1 0) aSU3) (aHw.timingCell (aSU3.ref.dom 0)) (aHw.touch (aSU3.uarch (aHw.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aSU3.ctl 0) ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false), aSU4), (some (.act 0 none (visibleTo aSU4.ref none) (aDur (.branch 1 8) aSU4) (aHw.timingCell (aSU4.ref.dom 0)) (aHw.touch (aSU4.uarch (aHw.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf (aSU4.ctl 0) (((aSU4.ctl 0).atJoin aCode).branched 1 8) (.branch 1 8))) false), aSU5), (some (.act 0 none (visibleTo aSU5.ref none) (aDur (.arith .add 5 6 6) aSU5) (aHw.timingCell (aSU5.ref.dom 0)) (aHw.touch (aSU5.uarch (aHw.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf (aSU5.ctl 0) ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 5 6 6))) false), aSU6), (some (.act 0 (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q)))) (visibleTo aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aSU6) (aHw.timingCell (aSU6.ref.dom 0)) (aHw.touch (aSU6.uarch (aHw.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aSU6.ctl 0) (((aSU6.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false), aSU7)]

/-- The zeroed run: ten choices, the send at the same wall time `101`. -/
noncomputable def aTrZ : List (Option CEv × CSys) := [(some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false), aZU1), (some (.env (.recv 0 ⟨0, 1, 0⟩)), aZU2), (some (.act 0 none (visibleTo aZU2.ref none) (aDur (.take 0 0) aZU2) (aHw.timingCell (aZU2.ref.dom 0)) (aHw.touch (aZU2.uarch (aHw.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf (aZU2.ctl 0) { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)).elim 0 Msg.label)) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true), aZU3), (some (.act 0 none (visibleTo aZU3.ref none) (aDur (.msgPayload 1 0) aZU3) (aHw.timingCell (aZU3.ref.dom 0)) (aHw.touch (aZU3.uarch (aHw.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aZU3.ctl 0) ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false), aZU4), (some (.act 0 none (visibleTo aZU4.ref none) (aDur (.branch 1 8) aZU4) (aHw.timingCell (aZU4.ref.dom 0)) (aHw.touch (aZU4.uarch (aHw.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf (aZU4.ctl 0) (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)) (.branch 1 8))) false), aZU5), (some (.act 0 none (visibleTo aZU5.ref none) (aDur (.arith .add 2 6 6) aZU5) (aHw.timingCell (aZU5.ref.dom 0)) (aHw.touch (aZU5.uarch (aHw.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf (aZU5.ctl 0) ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 2 6 6))) false), aZU6), (some (.act 0 none (visibleTo aZU6.ref none) (aDur (.arith .add 3 6 6) aZU6) (aHw.timingCell (aZU6.ref.dom 0)) (aHw.touch (aZU6.uarch (aHw.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf (aZU6.ctl 0) ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 3 6 6))) false), aZU7), (some (.act 0 none (visibleTo aZU7.ref none) (aDur (.arith .add 4 6 6) aZU7) (aHw.timingCell (aZU7.ref.dom 0)) (aHw.touch (aZU7.uarch (aHw.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf (aZU7.ctl 0) ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 4 6 6))) false), aZU8), (some (.act 0 none (visibleTo aZU8.ref none) (aDur (.jump 9) aZU8) (aHw.timingCell (aZU8.ref.dom 0)) (aHw.touch (aZU8.uarch (aHw.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf (aZU8.ctl 0) { ((aZU8.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false), aZU9), (some (.act 0 (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q)))) (visibleTo aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aZU9) (aHw.timingCell (aZU9.ref.dom 0)) (aHw.touch (aZU9.uarch (aHw.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aZU9.ctl 0) (((aZU9.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false), aZU10)]

theorem aTraceS : Trace (CStep aCode aDecl aHw) aU0 aTrS :=
  Trace.cons aStepS1 (Trace.cons aStepS2 (Trace.cons aStepS3 (Trace.cons aStepS4
    (Trace.cons aStepS5 (Trace.cons aStepS6 (Trace.cons aStepS7 (Trace.nil _)))))))

theorem aTraceZ : Trace (CStep aCode aDecl aHw) aU0 aTrZ :=
  Trace.cons aStepZ1 (Trace.cons aStepZ2 (Trace.cons aStepZ3 (Trace.cons aStepZ4
    (Trace.cons aStepZ5 (Trace.cons aStepZ6 (Trace.cons aStepZ7 (Trace.cons aStepZ8
      (Trace.cons aStepZ9 (Trace.cons aStepZ10 (Trace.nil _))))))))))
