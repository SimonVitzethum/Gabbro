module

public import Core.Trusted.Proofs.Runs.SecureARead
import Mathlib.Tactic.IntervalCases

/-
  The secrecy leg over A with isolated domains: the secret run and its zeroed match of `SecureAStates`
  and `SecureARead`, read under declarations whose secret domain `0` stands at level `1` while every
  other domain stands at level `0`, and hardware that time-partitions every domain except `0`. The
  observer at level `0` therefore spent no time in either run: its enabled changes are at time `0` in
  both, and the sends stand at the same sender wall time, although the wall time at the sixth choice
  differs (`100` against `44`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The declarations with domain `0` at level `1` and every other domain at level `0`, every other field as in `aDecl`. -/
@[reducible] def declIso : Decl where
  constDuration := aDecl.constDuration
  budget := aDecl.budget
  memLimit := aDecl.memLimit
  holdLimit := aDecl.holdLimit
  recover := aDecl.recover
  outside := aDecl.outside
  clearance := aDecl.clearance
  release := aDecl.release
  level := fun d => if d = 0 then 1 else 0
  deterministic := aDecl.deterministic
  random := aDecl.random
  items := aDecl.items
  ends := aDecl.ends
  terminates := aDecl.terminates
  expected := aDecl.expected
  privacy := aDecl.privacy
  guess := aDecl.guess
  protocol := aDecl.protocol
  share := aDecl.share
  session := aDecl.session
  reach := aDecl.reach
  faults := aDecl.faults
  qlabel := aDecl.qlabel
  switches := aDecl.switches
  device := aDecl.device

/-- The hardware with every domain except `0` time-partitioned, every other field as in `aHw`. -/
@[reducible] def hwIso : Hw where
  dur := aHw.dur
  timingCell := aHw.timingCell
  touch := aHw.touch
  wall := aHw.wall
  clock := aHw.clock
  isolated := fun d => if d = 0 then false else true
  hash := aHw.hash
  confined := aHw.confined
  faults := aHw.faults
  cpuFaults := aHw.cpuFaults
  crashes := aHw.crashes
  mca := aHw.mca
  outsideTouches := aHw.outsideTouches
  specBarrier := aHw.specBarrier
  storeBypass := aHw.storeBypass
  bufferSampling := aHw.bufferSampling
  specFollowsCode := aHw.specFollowsCode
  mac := aHw.mac
  keyOf := aHw.keyOf
  blindHost := aHw.blindHost
  domLevel := aHw.domLevel
  reveals := aHw.reveals
  freeTold := aHw.freeTold
  pageWords := aHw.pageWords
  dmaCoherent := aHw.dmaCoherent
  iommuFlushOnRevoke := aHw.iommuFlushOnRevoke
  persistAtomic8 := aHw.persistAtomic8
  memPartitioned := fun _ => true
  corePartitioned := fun _ => true
  stableHw := true
  imageIntact := true
  noPartialReset := true
  deviceReadsQuiet := true
  rsbSafe := aHw.rsbSafe
  bhiSafe := aHw.bhiSafe
  divStaleSafe := aHw.divStaleSafe

/-- The duration `CStep.act` charges for instruction `i` in state `u` at context `0`, as `aDur`. -/
def aDurIso (i : Instr) (u : CSys) : Nat :=
  hwIso.dur i (u.uarch (hwIso.timingCell (u.ref.dom 0))) (ctlView u.ref (u.ctl 0) i)

/-- A step labelled by an action of `c` starts from a state in which `c` is started: only `CStep.act`
    produces such a label. -/
theorem started_of_act_iso {u : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {rd : Bool} {t : CSys}
    (h : CStep aCode declIso hwIso u (some (.act c r v d cell w rd)) t) : u.ref.started c = true := by
  cases h with
  | act hfin hout hstarted hend hinstr hex => exact hstarted
theorem isoStepSTake1 : CStep aCode declIso hwIso aSU1 (some (.act 0 none (visibleTo aSU1.ref none) (aDurIso (.take 0 0) aSU1) (hwIso.timingCell (aSU1.ref.dom 0)) (hwIso.touch (aSU1.uarch (hwIso.timingCell (aSU1.ref.dom 0))) (.take 0 0) (touchOf aSU1.ref (aSU1.ctl 0) { ((aSU1.ctl 0).atJoin aCode) with msg := upd ((aSU1.ctl 0).atJoin aCode).msg 0 (newestReceived aSU1.ref 0 (((aSU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU1.ctl 0).atJoin aCode).lab 0) ((aSU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU1.ctl 0).atJoin aCode).taken 0 aSU1.ref.received.length, pc := ((aSU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSTake1 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)
theorem isoStepZTake1 : CStep aCode declIso hwIso aZU1 (some (.act 0 none (visibleTo aZU1.ref none) (aDurIso (.take 0 0) aZU1) (hwIso.timingCell (aZU1.ref.dom 0)) (hwIso.touch (aZU1.uarch (hwIso.timingCell (aZU1.ref.dom 0))) (.take 0 0) (touchOf aZU1.ref (aZU1.ctl 0) { ((aZU1.ctl 0).atJoin aCode) with msg := upd ((aZU1.ctl 0).atJoin aCode).msg 0 (newestReceived aZU1.ref 0 (((aZU1.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU1.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU1.ctl 0).atJoin aCode).lab 0) ((aZU1.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU1.ctl 0).atJoin aCode).taken 0 aZU1.ref.received.length, pc := ((aZU1.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZTake1 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_missing rfl)
theorem isoStepS1 : CStep aCode declIso hwIso aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDurIso (.ask 0) aU0) (hwIso.timingCell (aU0.ref.dom 0)) (hwIso.touch (aU0.uarch (hwIso.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf aU0.ref (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aSU1 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem isoStepS3 : CStep aCode declIso hwIso aSU2 (some (.act 0 none (visibleTo aSU2.ref none) (aDurIso (.take 0 0) aSU2) (hwIso.timingCell (aSU2.ref.dom 0)) (hwIso.touch (aSU2.uarch (hwIso.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf aSU2.ref (aSU2.ctl 0) { ((aSU2.ctl 0).atJoin aCode) with msg := upd ((aSU2.ctl 0).atJoin aCode).msg 0 (newestReceived aSU2.ref 0 (((aSU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aSU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aSU2.ctl 0).atJoin aCode).lab 0) ((aSU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aSU2.ctl 0).atJoin aCode).taken 0 aSU2.ref.received.length, pc := ((aSU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aSU3 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_closed (Nat.lt_irrefl 1))

theorem isoStepS4 : CStep aCode declIso hwIso aSU3 (some (.act 0 none (visibleTo aSU3.ref none) (aDurIso (.msgPayload 1 0) aSU3) (hwIso.timingCell (aSU3.ref.dom 0)) (hwIso.touch (aSU3.uarch (hwIso.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf aSU3.ref (aSU3.ctl 0) ((((aSU3.ctl 0).atJoin aCode).set 1 ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aSU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aSU3.ctl 0).atJoin aCode).msgLab 0)) ((aSU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aSU4 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem isoStepS5 : CStep aCode declIso hwIso aSU4 (some (.act 0 none (visibleTo aSU4.ref none) (aDurIso (.branch 1 8) aSU4) (hwIso.timingCell (aSU4.ref.dom 0)) (hwIso.touch (aSU4.uarch (hwIso.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf aSU4.ref (aSU4.ctl 0) (((aSU4.ctl 0).atJoin aCode).branched 1 8) (.branch 1 8))) false)) aSU5 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchTaken 1 8 (by show (1 : Nat) ≠ 0; omega)

theorem isoStepS6 : CStep aCode declIso hwIso aSU5 (some (.act 0 none (visibleTo aSU5.ref none) (aDurIso (.arith .add 5 6 6) aSU5) (hwIso.timingCell (aSU5.ref.dom 0)) (hwIso.touch (aSU5.uarch (hwIso.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf aSU5.ref (aSU5.ctl 0) ((((aSU5.ctl 0).atJoin aCode).set 5 (ArithOp.eval .add (((aSU5.ctl 0).atJoin aCode).reg 6) (((aSU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aSU5.ctl 0).atJoin aCode).lab 6) (((aSU5.ctl 0).atJoin aCode).lab 6)) ((aSU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 5 6 6))) false)) aSU6 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 5 6 6

theorem isoStepS7 : CStep aCode declIso hwIso aSU6 (some (.act 0 (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q)))) (visibleTo aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aSU6.ctl 0).atJoin aCode).lab 0)) (if false && ((aSU6.ctl 0).atJoin aCode).rel 7 then 0 else ((aSU6.ctl 0).atJoin aCode).lab 7)) ((aSU6.ctl 0).atJoin aCode).ctlLab, (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (aDurIso (.send 0 7 0 0 false none) aSU6) (hwIso.timingCell (aSU6.ref.dom 0)) (hwIso.touch (aSU6.uarch (hwIso.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf aSU6.ref (aSU6.ctl 0) (((aSU6.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aSU7 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.send 0 7 0 0 false none

theorem isoStepSFin : CStep aCode declIso hwIso aSU7 (some (.act 0 none (visibleTo aSU7.ref none) (aDurIso (.jump 9) aSU7) (hwIso.timingCell (aSU7.ref.dom 0)) (hwIso.touch (aSU7.uarch (hwIso.timingCell (aSU7.ref.dom 0))) (.jump 9) (touchOf aSU7.ref (aSU7.ctl 0) { ((aSU7.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aSU8 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem isoStepZ1 : CStep aCode declIso hwIso aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDurIso (.ask 0) aU0) (hwIso.timingCell (aU0.ref.dom 0)) (hwIso.touch (aU0.uarch (hwIso.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf aU0.ref (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))) false)) aZU1 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.ask 0

theorem isoStepZ3 : CStep aCode declIso hwIso aZU2 (some (.act 0 none (visibleTo aZU2.ref none) (aDurIso (.take 0 0) aZU2) (hwIso.timingCell (aZU2.ref.dom 0)) (hwIso.touch (aZU2.uarch (hwIso.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf aZU2.ref (aZU2.ctl 0) { ((aZU2.ctl 0).atJoin aCode) with msg := upd ((aZU2.ctl 0).atJoin aCode).msg 0 (newestReceived aZU2.ref 0 (((aZU2.ctl 0).atJoin aCode).reg 0)), msgLab := upd ((aZU2.ctl 0).atJoin aCode).msgLab 0 (joinLabel (((aZU2.ctl 0).atJoin aCode).lab 0) ((aZU2.ctl 0).atJoin aCode).ctlLab), taken := upd ((aZU2.ctl 0).atJoin aCode).taken 0 aZU2.ref.received.length, pc := ((aZU2.ctl 0).atJoin aCode).pc + 1 } (.take 0 0))) true)) aZU3 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.takes 0 0 (shown_closed (Nat.lt_irrefl 1))

theorem isoStepZ4 : CStep aCode declIso hwIso aZU3 (some (.act 0 none (visibleTo aZU3.ref none) (aDurIso (.msgPayload 1 0) aZU3) (hwIso.timingCell (aZU3.ref.dom 0)) (hwIso.touch (aZU3.uarch (hwIso.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf aZU3.ref (aZU3.ctl 0) ((((aZU3.ctl 0).atJoin aCode).set 1 ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.payload) (joinLabel (joinLabel ((((aZU3.ctl 0).atJoin aCode).msg 0).elim 0 Msg.label) (((aZU3.ctl 0).atJoin aCode).msgLab 0)) ((aZU3.ctl 0).atJoin aCode).ctlLab)).next) (.msgPayload 1 0))) false)) aZU4 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.msgPayload 1 0

theorem isoStepZ5 : CStep aCode declIso hwIso aZU4 (some (.act 0 none (visibleTo aZU4.ref none) (aDurIso (.branch 1 8) aZU4) (hwIso.timingCell (aZU4.ref.dom 0)) (hwIso.touch (aZU4.uarch (hwIso.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf aZU4.ref (aZU4.ctl 0) (((aZU4.ctl 0).atJoin aCode).branched 1 (((aZU4.ctl 0).atJoin aCode).pc + 1)) (.branch 1 8))) false)) aZU5 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.branchNext 1 8 (by show (0 : Nat) = 0; rfl)

theorem isoStepZ6 : CStep aCode declIso hwIso aZU5 (some (.act 0 none (visibleTo aZU5.ref none) (aDurIso (.arith .add 2 6 6) aZU5) (hwIso.timingCell (aZU5.ref.dom 0)) (hwIso.touch (aZU5.uarch (hwIso.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf aZU5.ref (aZU5.ctl 0) ((((aZU5.ctl 0).atJoin aCode).set 2 (ArithOp.eval .add (((aZU5.ctl 0).atJoin aCode).reg 6) (((aZU5.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU5.ctl 0).atJoin aCode).lab 6) (((aZU5.ctl 0).atJoin aCode).lab 6)) ((aZU5.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 2 6 6))) false)) aZU6 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 2 6 6

theorem isoStepZ7 : CStep aCode declIso hwIso aZU6 (some (.act 0 none (visibleTo aZU6.ref none) (aDurIso (.arith .add 3 6 6) aZU6) (hwIso.timingCell (aZU6.ref.dom 0)) (hwIso.touch (aZU6.uarch (hwIso.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf aZU6.ref (aZU6.ctl 0) ((((aZU6.ctl 0).atJoin aCode).set 3 (ArithOp.eval .add (((aZU6.ctl 0).atJoin aCode).reg 6) (((aZU6.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU6.ctl 0).atJoin aCode).lab 6) (((aZU6.ctl 0).atJoin aCode).lab 6)) ((aZU6.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 3 6 6))) false)) aZU7 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 3 6 6

theorem isoStepZ8 : CStep aCode declIso hwIso aZU7 (some (.act 0 none (visibleTo aZU7.ref none) (aDurIso (.arith .add 4 6 6) aZU7) (hwIso.timingCell (aZU7.ref.dom 0)) (hwIso.touch (aZU7.uarch (hwIso.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf aZU7.ref (aZU7.ctl 0) ((((aZU7.ctl 0).atJoin aCode).set 4 (ArithOp.eval .add (((aZU7.ctl 0).atJoin aCode).reg 6) (((aZU7.ctl 0).atJoin aCode).reg 6)) (joinLabel (joinLabel (((aZU7.ctl 0).atJoin aCode).lab 6) (((aZU7.ctl 0).atJoin aCode).lab 6)) ((aZU7.ctl 0).atJoin aCode).ctlLab)).next) (.arith .add 4 6 6))) false)) aZU8 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.arith .add 4 6 6

theorem isoStepZ9 : CStep aCode declIso hwIso aZU8 (some (.act 0 none (visibleTo aZU8.ref none) (aDurIso (.jump 9) aZU8) (hwIso.timingCell (aZU8.ref.dom 0)) (hwIso.touch (aZU8.uarch (hwIso.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf aZU8.ref (aZU8.ctl 0) { ((aZU8.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aZU9 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem isoStepZ10 : CStep aCode declIso hwIso aZU9 (some (.act 0 (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q)))) (visibleTo aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel (joinLabel 0 (((aZU9.ctl 0).atJoin aCode).lab 0)) (if false && ((aZU9.ctl 0).atJoin aCode).rel 7 then 0 else ((aZU9.ctl 0).atJoin aCode).lab 7)) ((aZU9.ctl 0).atJoin aCode).ctlLab, (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (aDurIso (.send 0 7 0 0 false none) aZU9) (hwIso.timingCell (aZU9.ref.dom 0)) (hwIso.touch (aZU9.uarch (hwIso.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf aZU9.ref (aZU9.ctl 0) (((aZU9.ctl 0).atJoin aCode).next) (.send 0 7 0 0 false none))) false)) aZU10 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.send 0 7 0 0 false none

theorem isoStepZFin : CStep aCode declIso hwIso aZU10 (some (.act 0 none (visibleTo aZU10.ref none) (aDurIso (.jump 9) aZU10) (hwIso.timingCell (aZU10.ref.dom 0)) (hwIso.touch (aZU10.uarch (hwIso.timingCell (aZU10.ref.dom 0))) (.jump 9) (touchOf aZU10.ref (aZU10.ctl 0) { ((aZU10.ctl 0).atJoin aCode) with pc := 9 } (.jump 9))) false)) aZU11 := by
  refine @CStep.act aCode declIso hwIso _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hfin
    have hend := hfin 0 rfl rfl
    change false = true at hend
    cases hend
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Exec.jump 9

theorem isoStepS2 : CStep aCode declIso hwIso aSU1 (some (.env (.recv 0 ⟨0, 1, 1⟩))) aSU2 := by
  refine CStep.env ⟨rfl, rfl, ?_⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩
  · refine ⟨?_, fun hr _ => (hr rfl).elim⟩
    show (1 : Nat) < 2 ^ 64
    omega

theorem isoStepZ2 : CStep aCode declIso hwIso aZU1 (some (.env (.recv 0 ⟨0, 1, 0⟩))) aZU2 := by
  refine CStep.env ⟨rfl, rfl, ?_⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩
  · refine ⟨?_, fun hr _ => (hr rfl).elim⟩
    show (0 : Nat) < 2 ^ 64
    omega
theorem isoTraceS : Trace (CStep aCode declIso hwIso) aU0 aTrS :=
  Trace.cons isoStepS1 (Trace.cons isoStepS2 (Trace.cons isoStepS3 (Trace.cons isoStepS4
    (Trace.cons isoStepS5 (Trace.cons isoStepS6 (Trace.cons isoStepS7 (Trace.nil _)))))))

theorem isoTraceZ : Trace (CStep aCode declIso hwIso) aU0 aTrZ :=
  Trace.cons isoStepZ1 (Trace.cons isoStepZ2 (Trace.cons isoStepZ3 (Trace.cons isoStepZ4
    (Trace.cons isoStepZ5 (Trace.cons isoStepZ6 (Trace.cons isoStepZ7 (Trace.cons isoStepZ8
      (Trace.cons isoStepZ9 (Trace.cons isoStepZ10 (Trace.nil _))))))))))

end Gabbro.Core.Ref
