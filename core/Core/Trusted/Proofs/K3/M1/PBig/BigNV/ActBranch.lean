module

public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ActOfExec

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The jump and branch cases of acting-step existence at `p_big` (assignment
  K3-NV): a jump lands at its target, and a branch lands at its target when
  its register is nonzero and at the next address when it is zero.
-/

/-- The acting step at a jump of `p_big`: the step exists, the invariant is
    kept, the counter lands at the jump target, and the reference state
    equation holds. -/
theorem pBig_act_jump {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hended0 : u.ref.ended 0 = false)
    {tg : Nat} (hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.jump tg)) :
    ∃ t r l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r) d cell w
        (Instr.jump tg).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.jump tg) r l' ∧ (t.ctl 0).pc = tg ∧
      t.ref = Step.apply (applyOpt u.ref r)
        (.tick 0 d (Instr.jump tg).readsArrival) := by
  have hexec := @Exec.jump h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
    (h.dur (.jump tg) (u.uarch (h.timingCell (u.ref.dom 0)))
      (ctlView (u.ctl 0) (.jump tg))) u.wallTimeline tg
  obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
    pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
  exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec, hpcv.trans rfl, hrefv⟩

/-- The acting step at a branch of `p_big`: the step exists with its execution
    (taken when the register is nonzero, falling through when it is zero),
    the invariant is kept, and the reference state equation holds. -/
theorem pBig_act_branch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hended0 : u.ref.ended 0 = false)
    {r : Reg} {tg : Nat}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some (.branch r tg)) :
    ∃ t r' l' d cell w, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r' (visibleTo u.ref r') d cell w
        (Instr.branch r tg).readsArrival)) t ∧
      PBigInv t ∧ (t.ctl 0).pc = l'.pc ∧
      Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big)) d u.wallTimeline
        (.branch r tg) r' l' ∧
      ((((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 → (t.ctl 0).pc = tg) ∧
      (((u.ctl 0).atJoin (M.code p_big)).reg r = 0 →
        (t.ctl 0).pc = (u.ctl 0).pc + 1)) ∧
      t.ref = Step.apply (applyOpt u.ref r')
        (.tick 0 d (Instr.branch r tg).readsArrival) := by
  by_cases hreg0 : ((u.ctl 0).atJoin (M.code p_big)).reg r = 0
  · have hexec := @Exec.branchNext h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.branch r tg) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch r tg))) u.wallTimeline r tg hreg0
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      ⟨fun hne => (hne hreg0).elim, fun _ => hpcv.trans rfl⟩, hrefv⟩
  · have hexec := @Exec.branchTaken h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur (.branch r tg) (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.branch r tg))) u.wallTimeline r tg hreg0
    obtain ⟨v, hstep, hinv, hpcv, hctlv, hrefv⟩ :=
      pBig_act_of_exec hM hpw hf hc hu hended0 hinstr hexec
    exact ⟨v, _, _, _, _, _, hstep, hinv, hpcv, hexec,
      ⟨fun _ => hpcv.trans rfl, fun hz => (hreg0 hz).elim⟩, hrefv⟩

end Gabbro.Core.Goal.M1
