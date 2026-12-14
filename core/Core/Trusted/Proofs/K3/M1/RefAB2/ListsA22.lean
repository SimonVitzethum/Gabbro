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
  have hrun : emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)) =
      emitted CEv.emit es1 ++ emitted CEv.emit
        (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0) :=
    List.flatMap_append ..
  have hlen2 : (emitted CEv.emit (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
        visS0 dS0 cellS0 wS0)).length = 10 := rfl
  have hmaster : ∀ j s, (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1
        dJ cellJ wJ visS0 dS0 cellS0 wS0)))[j]? = some s →
      (s.ctx = 1 → j ≤ 21) ∧ s ≠ .crash ∧ ∀ c c', s ≠ .preempt c c' := by
    intro j s hj
    rw [hrun, hes1] at hj
    have hj27 : j < 27 := by
      have hlen := (List.getElem?_eq_some_iff.mp hj).1
      rw [hlen17, hlen2] at hlen
      simp only [List.length_append] at hlen
      omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all only [r10Evs1, r10Evs2, emitted, CEv.emit, List.flatMap_cons,
        List.flatMap_nil, List.getElem?_append, List.length_cons, List.length_nil,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Step.ctx, reduceCtorEq] <;>
      first | omega | (intro hc; cases hc) | (intro c c' he; cases he) |
        (refine ⟨fun _ => by omega, by simp, fun c c' he => by cases he⟩)
  sorry
