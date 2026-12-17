module

public import Core.Trusted.Proofs.K3.M1.PBig.Big4.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The acting step at `p_big` from an execution (assignment K3-NV): the step of
  machine A exists, and the classification `cstep_pBig_class` keeps the invariant.
-/

/-- An acting step at `p_big` from an execution of the instruction at context `0`:
    the step exists, the invariant is kept, and the control after it is the
    execution's control. -/
theorem pBig_act_of_exec {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw}
    (hpw : h.pageWords = 512) (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u : CSys} (hu : PBigInv u) (hpc109 : (u.ctl 0).pc ≠ pBigBase + 109)
    {i : Instr} {r : Option Step} {l : Ctl}
    (hinstr : (M.code p_big).instr (u.ctl 0).pc = some i)
    (hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p_big))
      (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
      u.wallTimeline i r l) :
    ∃ v, CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
        i.readsArrival)) v ∧ PBigInv v ∧ (v.ctl 0).pc = l.pc := by
  have hstarted0 : u.ref.started 0 = true := by
    rw [hu.started 0]
    rfl
  have hended0 : u.ref.ended 0 = false := hu.ended.2.1 hpc109
  have hout0 : (M.decl p_big).outside 0 = false := pBig_declAt.1.2 0 (by decide)
  have hfin : ¬ CodeFinal (M.decl p_big) u := by
    intro hfin
    have hend := hfin 0 hstarted0 hout0
    rw [hended0] at hend
    cases hend
  have hstep : CStep (M.code p_big) (M.decl p_big) h u
      (some (.act 0 r (visibleTo u.ref r)
        (h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))
        (h.timingCell (u.ref.dom 0))
        (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i))
        i.readsArrival))
      ⟨Step.apply (applyOpt u.ref r)
          (.tick 0 (h.dur i (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) i)) i.readsArrival),
        upd u.ctl 0 l,
        upd u.uarch (h.timingCell (u.ref.dom 0))
          (h.touch (u.uarch (h.timingCell (u.ref.dom 0))) i (touchOf (u.ctl 0) l i)),
        u.timeline ++ [(0, (applyOpt u.ref r).dom 0,
          h.dur i (u.uarch (h.timingCell (u.ref.dom 0))) (ctlView (u.ctl 0) i))]⟩ :=
    CStep.act hfin hout0 hstarted0 hended0 hinstr hexec
  have hpw' : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512 :=
    ⟨⟨9, by omega⟩, by omega⟩
  refine ⟨_, hstep, ?_, rfl⟩
  rcases cstep_pBig_class hM hc hf hpw' hu hstep with (⟨hinv, -, -⟩ | h2 | h3)
  · exact hinv
  · obtain ⟨cap, ev, a, dur, heq, -⟩ := h2
    simp only [Option.some.injEq, reduceCtorEq] at heq
  · obtain ⟨base, size, labelS, kind, purpose, dur, layout, execb, heq, -⟩ := h3
    simp only [Option.some.injEq, reduceCtorEq] at heq


end Gabbro.Core.Goal.M1
