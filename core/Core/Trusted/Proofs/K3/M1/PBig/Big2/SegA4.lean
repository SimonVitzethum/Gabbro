module
public import Core.Trusted.Proofs.K3.M1.PBig.Big2.SegA2
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- The phase bundle at program counter `7` of `p_big` after its segment step. -/
theorem phase_branch6 {u : CSys} {d w : Nat} {rd : Bool} (hu : PBigInv u)
    (hpc : (u.ctl 0).pc = pBigBase + 3)
    (hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1) :
    PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
        (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
        0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next,
        upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
  refine pBigPhase_intro (q := pBigBase + 4) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hpcnew.trans (by omega)
  · exact ended_convert hu.ended (by omega) (by omega)
  · refine ⟨by omega, by omega, ?_⟩
    intro c' hc'
    change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
        0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
        (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next) c').pc = pBigBase
    rw [updAtOther _ _ hc']
    exact hu.pcRange.2.2 c' hc'
  · exact dom_convert hu.dom (by omega) (by omega)
  · exact ⟨fun _ => hu.reg0.1 (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · exact fun h => absurd h (by omega)
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · exact fun h => absurd h (by omega)
  · exact fun _ => hu.askedCount (by omega)
  · exact fun h => absurd h (by omega)
  · exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
  · exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
  · exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
  · exact ⟨fun _ => hu.ticketLocks.1 (by omega), fun _ => hu.ticketLocks.2.1 (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun _ => hu.ticketLocks.2.2.2.2.2 (by omega)⟩
end Gabbro.Core.Goal.M1
