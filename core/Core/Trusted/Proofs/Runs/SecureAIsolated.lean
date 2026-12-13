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
  timingCell := hwIso.timingCell
  touch := hwIso.touch
  wall := aHw.wall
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
  pageWords := aHw.pageWords
  dmaCoherent := aHw.dmaCoherent
  iommuFlushOnRevoke := aHw.iommuFlushOnRevoke
  persistAtomic8 := aHw.persistAtomic8
  persistAtomic8 := aHw.persistAtomic8
theorem started_of_act_iso {u : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {t : CSys}
theorem started_of_act_iso {u : CSys} {c : Ctx} {r : Option Step} {v : Bool} {d cell w : Nat} {t : CSys}
    (h : CStep aCode declIso hwIso u (some (.act c r v d cell w)) t) : u.ref.started c = true := by
    (h : CStep aCode declIso hwIso u (some (.act c r v d cell w)) t) : u.ref.started c = true := by
  cases h with
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock => exact hstarted
  | act hfin hout hstarted hend hinstr hex hclock => exact hstarted


theorem isoStepSTake1 : CStep aCode declIso hwIso aSU1 (some (.act 0 none (visibleTo aSU1.ref none) (aDur (.take 0 0) aSU1) (aHw.timingCell (aSU1.ref.dom 0)) (aHw.touch (aSU1.uarch (aHw.timingCell (aSU1.ref.dom 0))) (.take 0 0) (touchOf (aSU1.ctl 0) { (aSU1.ctl 0) with msg := upd (aSU1.ctl 0).msg 0 (newestReceived aSU1.ref 0 ((aSU1.ctl 0).reg 0)), taken := upd (aSU1.ctl 0).taken 0 aSU1.ref.received.length, pc := (aSU1.ctl 0).pc + 1 } (.take 0 0))))) aSTake1 := by
  have h := aStepSTake1
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.take 0 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZTake1 : CStep aCode declIso hwIso aZU1 (some (.act 0 none (visibleTo aZU1.ref none) (aDur (.take 0 0) aZU1) (aHw.timingCell (aZU1.ref.dom 0)) (aHw.touch (aZU1.uarch (aHw.timingCell (aZU1.ref.dom 0))) (.take 0 0) (touchOf (aZU1.ctl 0) { (aZU1.ctl 0) with msg := upd (aZU1.ctl 0).msg 0 (newestReceived aZU1.ref 0 ((aZU1.ctl 0).reg 0)), taken := upd (aZU1.ctl 0).taken 0 aZU1.ref.received.length, pc := (aZU1.ctl 0).pc + 1 } (.take 0 0))))) aZTake1 := by
  have h := aStepZTake1
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.take 0 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS1 : CStep aCode declIso hwIso aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))))) aSU1 := by
  have h := aStepS1
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.ask 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS3 : CStep aCode declIso hwIso aSU2 (some (.act 0 none (visibleTo aSU2.ref none) (aDur (.take 0 0) aSU2) (aHw.timingCell (aSU2.ref.dom 0)) (aHw.touch (aSU2.uarch (aHw.timingCell (aSU2.ref.dom 0))) (.take 0 0) (touchOf (aSU2.ctl 0) { (aSU2.ctl 0) with msg := upd (aSU2.ctl 0).msg 0 (newestReceived aSU2.ref 0 ((aSU2.ctl 0).reg 0)), taken := upd (aSU2.ctl 0).taken 0 aSU2.ref.received.length, pc := (aSU2.ctl 0).pc + 1 } (.take 0 0))))) aSU3 := by
  have h := aStepS3
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.take 0 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS4 : CStep aCode declIso hwIso aSU3 (some (.act 0 none (visibleTo aSU3.ref none) (aDur (.msgPayload 1 0) aSU3) (aHw.timingCell (aSU3.ref.dom 0)) (aHw.touch (aSU3.uarch (aHw.timingCell (aSU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aSU3.ctl 0) (((aSU3.ctl 0).set 1 (((aSU3.ctl 0).msg 0).elim 0 Msg.payload) (((aSU3.ctl 0).msg 0).elim 0 Msg.label)).next) (.msgPayload 1 0))))) aSU4 := by
  have h := aStepS4
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.msgPayload 1 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS5 : CStep aCode declIso hwIso aSU4 (some (.act 0 none (visibleTo aSU4.ref none) (aDur (.branch 1 8) aSU4) (aHw.timingCell (aSU4.ref.dom 0)) (aHw.touch (aSU4.uarch (aHw.timingCell (aSU4.ref.dom 0))) (.branch 1 8) (touchOf (aSU4.ctl 0) { (aSU4.ctl 0) with pc := 8 } (.branch 1 8))))) aSU5 := by
  have h := aStepS5
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.branch 1 8) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS6 : CStep aCode declIso hwIso aSU5 (some (.act 0 none (visibleTo aSU5.ref none) (aDur (.arith .add 5 6 6) aSU5) (aHw.timingCell (aSU5.ref.dom 0)) (aHw.touch (aSU5.uarch (aHw.timingCell (aSU5.ref.dom 0))) (.arith .add 5 6 6) (touchOf (aSU5.ctl 0) (((aSU5.ctl 0).set 5 (ArithOp.eval .add ((aSU5.ctl 0).reg 6) ((aSU5.ctl 0).reg 6)) (joinLabel ((aSU5.ctl 0).lab 6) ((aSU5.ctl 0).lab 6))).next) (.arith .add 5 6 6))))) aSU6 := by
  have h := aStepS6
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.arith .add 5 6 6) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS7 : CStep aCode declIso hwIso aSU6 (some (.act 0 (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel 0 ((aSU6.ctl 0).lab 0)) (if false && (aSU6.ctl 0).rel 7 then 0 else (aSU6.ctl 0).lab 7), (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q)))) (visibleTo aSU6.ref (some (.send 0 ⟨(aSU6.ctl 0).reg 0, joinLabel (joinLabel 0 ((aSU6.ctl 0).lab 0)) (if false && (aSU6.ctl 0).rel 7 then 0 else (aSU6.ctl 0).lab 7), (aSU6.ctl 0).reg 7⟩ 0 (false && (aSU6.ctl 0).rel 7) (none.bind fun q => newestReceived aSU6.ref 0 ((aSU6.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aSU6) (aHw.timingCell (aSU6.ref.dom 0)) (aHw.touch (aSU6.uarch (aHw.timingCell (aSU6.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aSU6.ctl 0) ((aSU6.ctl 0).next) (.send 0 7 0 0 false none))))) aSU7 := by
  have h := aStepS7
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.send 0 7 0 0 false none) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepSFin : CStep aCode declIso hwIso aSU7 (some (.act 0 none (visibleTo aSU7.ref none) (aDur (.jump 9) aSU7) (aHw.timingCell (aSU7.ref.dom 0)) (aHw.touch (aSU7.uarch (aHw.timingCell (aSU7.ref.dom 0))) (.jump 9) (touchOf (aSU7.ctl 0) { (aSU7.ctl 0) with pc := 9 } (.jump 9))))) aSU8 := by
  have h := aStepSFin
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.jump 9) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ1 : CStep aCode declIso hwIso aU0 (some (.act 0 (some (.ask 0 ((aU0.ctl 0).reg 0))) (visibleTo aU0.ref (some (.ask 0 ((aU0.ctl 0).reg 0)))) (aDur (.ask 0) aU0) (aHw.timingCell (aU0.ref.dom 0)) (aHw.touch (aU0.uarch (aHw.timingCell (aU0.ref.dom 0))) (.ask 0) (touchOf (aU0.ctl 0) ((aU0.ctl 0).next) (.ask 0))))) aZU1 := by
  have h := aStepZ1
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.ask 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ3 : CStep aCode declIso hwIso aZU2 (some (.act 0 none (visibleTo aZU2.ref none) (aDur (.take 0 0) aZU2) (aHw.timingCell (aZU2.ref.dom 0)) (aHw.touch (aZU2.uarch (aHw.timingCell (aZU2.ref.dom 0))) (.take 0 0) (touchOf (aZU2.ctl 0) { (aZU2.ctl 0) with msg := upd (aZU2.ctl 0).msg 0 (newestReceived aZU2.ref 0 ((aZU2.ctl 0).reg 0)), taken := upd (aZU2.ctl 0).taken 0 aZU2.ref.received.length, pc := (aZU2.ctl 0).pc + 1 } (.take 0 0))))) aZU3 := by
  have h := aStepZ3
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.take 0 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ4 : CStep aCode declIso hwIso aZU3 (some (.act 0 none (visibleTo aZU3.ref none) (aDur (.msgPayload 1 0) aZU3) (aHw.timingCell (aZU3.ref.dom 0)) (aHw.touch (aZU3.uarch (aHw.timingCell (aZU3.ref.dom 0))) (.msgPayload 1 0) (touchOf (aZU3.ctl 0) (((aZU3.ctl 0).set 1 (((aZU3.ctl 0).msg 0).elim 0 Msg.payload) (((aZU3.ctl 0).msg 0).elim 0 Msg.label)).next) (.msgPayload 1 0))))) aZU4 := by
  have h := aStepZ4
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.msgPayload 1 0) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ5 : CStep aCode declIso hwIso aZU4 (some (.act 0 none (visibleTo aZU4.ref none) (aDur (.branch 1 8) aZU4) (aHw.timingCell (aZU4.ref.dom 0)) (aHw.touch (aZU4.uarch (aHw.timingCell (aZU4.ref.dom 0))) (.branch 1 8) (touchOf (aZU4.ctl 0) ((aZU4.ctl 0).next) (.branch 1 8))))) aZU5 := by
  have h := aStepZ5
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.branch 1 8) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ6 : CStep aCode declIso hwIso aZU5 (some (.act 0 none (visibleTo aZU5.ref none) (aDur (.arith .add 2 6 6) aZU5) (aHw.timingCell (aZU5.ref.dom 0)) (aHw.touch (aZU5.uarch (aHw.timingCell (aZU5.ref.dom 0))) (.arith .add 2 6 6) (touchOf (aZU5.ctl 0) (((aZU5.ctl 0).set 2 (ArithOp.eval .add ((aZU5.ctl 0).reg 6) ((aZU5.ctl 0).reg 6)) (joinLabel ((aZU5.ctl 0).lab 6) ((aZU5.ctl 0).lab 6))).next) (.arith .add 2 6 6))))) aZU6 := by
  have h := aStepZ6
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.arith .add 2 6 6) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ7 : CStep aCode declIso hwIso aZU6 (some (.act 0 none (visibleTo aZU6.ref none) (aDur (.arith .add 3 6 6) aZU6) (aHw.timingCell (aZU6.ref.dom 0)) (aHw.touch (aZU6.uarch (aHw.timingCell (aZU6.ref.dom 0))) (.arith .add 3 6 6) (touchOf (aZU6.ctl 0) (((aZU6.ctl 0).set 3 (ArithOp.eval .add ((aZU6.ctl 0).reg 6) ((aZU6.ctl 0).reg 6)) (joinLabel ((aZU6.ctl 0).lab 6) ((aZU6.ctl 0).lab 6))).next) (.arith .add 3 6 6))))) aZU7 := by
  have h := aStepZ7
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.arith .add 3 6 6) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ8 : CStep aCode declIso hwIso aZU7 (some (.act 0 none (visibleTo aZU7.ref none) (aDur (.arith .add 4 6 6) aZU7) (aHw.timingCell (aZU7.ref.dom 0)) (aHw.touch (aZU7.uarch (aHw.timingCell (aZU7.ref.dom 0))) (.arith .add 4 6 6) (touchOf (aZU7.ctl 0) (((aZU7.ctl 0).set 4 (ArithOp.eval .add ((aZU7.ctl 0).reg 6) ((aZU7.ctl 0).reg 6)) (joinLabel ((aZU7.ctl 0).lab 6) ((aZU7.ctl 0).lab 6))).next) (.arith .add 4 6 6))))) aZU8 := by
  have h := aStepZ8
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.arith .add 4 6 6) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ9 : CStep aCode declIso hwIso aZU8 (some (.act 0 none (visibleTo aZU8.ref none) (aDur (.jump 9) aZU8) (aHw.timingCell (aZU8.ref.dom 0)) (aHw.touch (aZU8.uarch (aHw.timingCell (aZU8.ref.dom 0))) (.jump 9) (touchOf (aZU8.ctl 0) { (aZU8.ctl 0) with pc := 9 } (.jump 9))))) aZU9 := by
  have h := aStepZ9
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.jump 9) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZ10 : CStep aCode declIso hwIso aZU9 (some (.act 0 (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel 0 ((aZU9.ctl 0).lab 0)) (if false && (aZU9.ctl 0).rel 7 then 0 else (aZU9.ctl 0).lab 7), (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q)))) (visibleTo aZU9.ref (some (.send 0 ⟨(aZU9.ctl 0).reg 0, joinLabel (joinLabel 0 ((aZU9.ctl 0).lab 0)) (if false && (aZU9.ctl 0).rel 7 then 0 else (aZU9.ctl 0).lab 7), (aZU9.ctl 0).reg 7⟩ 0 (false && (aZU9.ctl 0).rel 7) (none.bind fun q => newestReceived aZU9.ref 0 ((aZU9.ctl 0).reg q))))) (aDur (.send 0 7 0 0 false none) aZU9) (aHw.timingCell (aZU9.ref.dom 0)) (aHw.touch (aZU9.uarch (aHw.timingCell (aZU9.ref.dom 0))) (.send 0 7 0 0 false none) (touchOf (aZU9.ctl 0) ((aZU9.ctl 0).next) (.send 0 7 0 0 false none))))) aZU10 := by
  have h := aStepZ10
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.send 0 7 0 0 false none) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepZFin : CStep aCode declIso hwIso aZU10 (some (.act 0 none (visibleTo aZU10.ref none) (aDur (.jump 9) aZU10) (aHw.timingCell (aZU10.ref.dom 0)) (aHw.touch (aZU10.uarch (aHw.timingCell (aZU10.ref.dom 0))) (.jump 9) (touchOf (aZU10.ctl 0) { (aZU10.ctl 0) with pc := 9 } (.jump 9))))) aZU11 := by
  have h := aStepZFin
  cases h with
  | act hfin hout hstarted hend hinstr hex hclock =>
    refine CStep.act hfin hout hstarted hend hinstr ?_ ?_
    · have hi : (some (.jump 9) : Option Instr) = some i := hinstr
      injection hi with hi
      subst hi
      induction hex <;> constructor <;> first | assumption | (intro hcon; exact (Bool.false_ne_true hcon).elim)
    · intro v hv _
      exact hclock v hv rfl


theorem isoStepS2 : CStep aCode declIso hwIso aSU1 (some (.env (.recv 0 ⟨0, 1, 1⟩))) aSU2 := by
  have h := aStepS2
  cases h with
  | env h1 h2 => exact CStep.env h1 h2


theorem isoStepZ2 : CStep aCode declIso hwIso aZU1 (some (.env (.recv 0 ⟨0, 1, 0⟩))) aZU2 := by
  have h := aStepZ2
  cases h with
  | env h1 h2 => exact CStep.env h1 h2


theorem isoTraceS : Trace (CStep aCode declIso hwIso) aU0 aTrS :=
  Trace.cons isoStepS1 (Trace.cons isoStepS2 (Trace.cons isoStepS3 (Trace.cons isoStepS4
    (Trace.cons isoStepS5 (Trace.cons isoStepS6 (Trace.cons isoStepS7 (Trace.nil _)))))))

theorem isoTraceZ : Trace (CStep aCode declIso hwIso) aU0 aTrZ :=
  Trace.cons isoStepZ1 (Trace.cons isoStepZ2 (Trace.cons isoStepZ3 (Trace.cons isoStepZ4
    (Trace.cons isoStepZ5 (Trace.cons isoStepZ6 (Trace.cons isoStepZ7 (Trace.cons isoStepZ8
      (Trace.cons isoStepZ9 (Trace.cons isoStepZ10 (Trace.nil _))))))))))

end Gabbro.Core.Ref
