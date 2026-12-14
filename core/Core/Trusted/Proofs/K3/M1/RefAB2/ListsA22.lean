module

public import Core.Trusted.Proofs.K3.M1.RefAB2.ListsA21

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- NV:228 index `10` (`RaceFree`): the two non-atomic stores of the race
    refuter, by contexts `1` and `0` to the same cell, unordered by
    happens-before (the second store is five emitted steps after the first,
    with only the first context's tick and touch and the jump between them). -/
theorem k3m1_nv228_j10 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r10 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 10 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r10, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r10 = [] := by
      show rowsOfText (printTextOf r10D r10S) = []
      rw [rowsOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
      simp only [r10D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r10 = 0 := by
    show osOfText (printTextOf r10D r10S) = 0
    rw [osOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
    rfl
  have hrowsH : M.rowsHold r10 h :=
    rowsHold_printHeader hE r10_declPrintable r10_textOk r10_ne hplat hblind
      hholds hrow hos
  obtain ⟨es1, dC, cellC, wC, visA, dA, cellA, wA, dC3, cellC3, wC3, visSp, dSp, cellSp,
      wSp, dC4, cellC4, wC4, visG, dG, cellG, wG, dC2, cellC2, wC2, a7,
      dP, cellP, wP, visS1, dS1, cellS1, wS1, dJ, cellJ, wJ, visS0, dS0, cellS0, wS0, b,
      hreach1, hes1, hlen17, hreach2, hfull⟩ :=
    r10_run_b hE hpage
  refine ⟨r10, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r10_wellFormed, hrowsH, es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
      visS0 dS0 cellS0 wS0), b, reachesBy_append hreach1 hreach2, ?_⟩
  intro hg
  have h10 : RaceFree (M.start r10)
      (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
        visS0 dS0 cellS0 wS0))) := hg
  have hem1 : emitted CEv.emit es1 =
      [            (.tick 0 (h.dur (.const 0 512) ((M.init r10).uarch (h.timingCell ((M.init r10).ref.dom 0)))
              (ctlView ((M.init r10).ctl 0) (.const 0 512))) false),
            (.touch 0 cellC wC), (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false),
            (.tick 0 dA (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival), (.touch 0 cellA wA),
            (.tick 0 (h.dur (.const 3 1) (a2.uarch (h.timingCell (a2.ref.dom 0)))
              (ctlView (a2.ctl 0) (.const 3 1))) (Instr.const 3 1).readsArrival),
            (.touch 0 (h.timingCell (a2.ref.dom 0)) (h.touch (a2.uarch (h.timingCell (a2.ref.dom 0))) (.const 3 1)
                (touchOf (a2.ctl 0) ((((a2.ctl 0).atJoin (M.code r10)).set 3 1
                      (((a2.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 3 1)))), (.spawn 0 1 0),
            (.tick 0 (h.dur (.spawn 3 0) (a3.uarch (h.timingCell (a3.ref.dom 0)))
              (ctlView (a3.ctl 0) (.spawn 3 0))) (Instr.spawn 3 0).readsArrival),
            (.touch 0 (h.timingCell (a3.ref.dom 0)) (h.touch (a3.uarch (h.timingCell (a3.ref.dom 0))) (.spawn 3 0)
                (touchOf (a3.ctl 0) (((a3.ctl 0).atJoin (M.code r10)).next) (.spawn 3 0)))),
            (.tick 0 (h.dur (.const 4 1) (a4.uarch (h.timingCell (a4.ref.dom 0)))
              (ctlView (a4.ctl 0) (.const 4 1))) (Instr.const 4 1).readsArrival),
            (.touch 0 (h.timingCell (a4.ref.dom 0)) (h.touch (a4.uarch (h.timingCell (a4.ref.dom 0))) (.const 4 1)
                (touchOf (a4.ctl 0) ((((a4.ctl 0).atJoin (M.code r10)).set 4 1
                      (((a4.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 4 1)))), (.grant 0 1 ⟨0, 0, true⟩ none),
            (.tick 0 (h.dur (.grant 1 4 none) (a5.uarch (h.timingCell (a5.ref.dom 0)))
              (ctlView (a5.ctl 0) (.grant 1 4 none))) (Instr.grant 1 4 none).readsArrival),
            (.touch 0 (h.timingCell (a5.ref.dom 0)) (h.touch (a5.uarch (h.timingCell (a5.ref.dom 0))) (.grant 1 4 none)
                (touchOf (a5.ctl 0) (((a5.ctl 0).atJoin (M.code r10)).next) (.grant 1 4 none)))),
            (.tick 0 (h.dur (.const 2 1) (a6.uarch (h.timingCell (a6.ref.dom 0)))
              (ctlView (a6.ctl 0) (.const 2 1))) (Instr.const 2 1).readsArrival),
            (.touch 0 (h.timingCell (a6.ref.dom 0)) (h.touch (a6.uarch (h.timingCell (a6.ref.dom 0))) (.const 2 1)
                (touchOf (a6.ctl 0) ((((a6.ctl 0).atJoin (M.code r10)).set 2 1
                      (((a6.ctl 0).atJoin (M.code r10)).ctlLab)).next) (.const 2 1))))] := by
    rw [hes1]
    rfl
  have hem2 : emitted CEv.emit (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
        visS0 dS0 cellS0 wS0) =
      [(.tick 1 (h.dur (.pick 1 5) (a7.uarch (h.timingCell (a7.ref.dom 1)))
            (ctlView (a7.ctl 1) (.pick 1 5))) (Instr.pick 1 5).readsArrival),
          (.touch 1 (h.timingCell (a7.ref.dom 1))
            (h.touch (a7.uarch (h.timingCell (a7.ref.dom 1))) (.pick 1 5)
              (touchOf (a7.ctl 1)
                ((((a7.ctl 1).atJoin (M.code r10)).withCap 1
                  (((a7.ref.held 1)[((a7.ctl 1).atJoin (M.code r10)).reg 5]?).getD noCap)).withCapLab 1
                  (joinLabel (((a7.ctl 1).atJoin (M.code r10)).lab 5)
                    (((a7.ctl 1).atJoin (M.code r10)).ctlLab))) (.pick 1 5)))),
          (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1),
          (.tick 1 dS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 1 (h.timingCell (b1.ref.dom 1))
            (h.touch (b1.uarch (h.timingCell (b1.ref.dom 1))) (.store 1 6 2 .na 0 1 none)
              (touchOf (b1.ctl 1) (((b1.ctl 1).atJoin (M.code r10)).next)
                (.store 1 6 2 .na 0 1 none)))),
          (.tick 0 (h.dur (.jump 12) (b2.uarch (h.timingCell (b2.ref.dom 0)))
            (ctlView (b2.ctl 0) (.jump 12))) (Instr.jump 12).readsArrival),
          (.touch 0 (h.timingCell (b2.ref.dom 0))
            (h.touch (b2.uarch (h.timingCell (b2.ref.dom 0))) (.jump 12)
              (touchOf (b2.ctl 0) ({ ((b2.ctl 0).atJoin (M.code r10)) with pc := 12 })
                (.jump 12)))),
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0),
          (.tick 0 dS0 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 0 (h.timingCell (b3.ref.dom 0))
            (h.touch (b3.uarch (h.timingCell (b3.ref.dom 0))) (.store 1 6 2 .na 0 1 none)
              (touchOf (b3.ctl 0) (((b3.ctl 0).atJoin (M.code r10)).next)
                (.store 1 6 2 .na 0 1 none))))] := rfl
  have hrun : emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)) =
      emitted CEv.emit es1 ++ emitted CEv.emit
        (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0) :=
    List.flatMap_append ..
  have hmaster : ∀ j s, (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1
        dJ cellJ wJ visS0 dS0 cellS0 wS0)))[j]? = some s →
      (s.ctx = 1 → j ≤ 21) ∧ s ≠ .crash ∧ ∀ c c', s ≠ .preempt c c' := by
    intro j s hj
    rw [hrun, hem1, hem2] at hj
    have hj27 : j < 27 := by
      have hlen := (List.getElem?_eq_some_iff.mp hj).1
      simpa only [List.length_append, List.length_cons, List.length_nil] using hlen
    interval_cases j <;>
      simp_all only [List.length_append, List.length_cons, List.length_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_append,
        Option.some.injEq, Step.ctx, reduceCtorEq] <;>
      first | omega | (intro hc; cases hc) | (intro c c' he; cases he) |
        (refine ⟨fun _ => by omega, by simp, fun c c' he => by cases he⟩)
  sorry
