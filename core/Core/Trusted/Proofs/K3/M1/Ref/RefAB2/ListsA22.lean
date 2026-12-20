module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB2.ListsA21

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
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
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
  obtain ⟨es1, dC, cellC, wC, visA, dA, cellA, wA, visBr, dBr, cellBr, wBr, dC3, cellC3, wC3,
      visSp, dSp, cellSp,
      wSp, dC4, cellC4, wC4, visG, dG, cellG, wG, dC2, cellC2, wC2, a7,
      dP, cellP, wP, visS1, dS1, cellS1, wS1, dJ, cellJ, wJ, visS0, dS0, cellS0, wS0, b,
      hreach1, hes1, hlen17, hreach2, hfull⟩ :=
    r10_run_b hE hpage
  refine ⟨r10, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r10_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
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
  have hrun : emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)) =
      emitted CEv.emit es1 ++ emitted CEv.emit
        (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0) :=
    List.flatMap_append ..
  have hem1 : emitted CEv.emit es1 =
      [(.tick 0 dC false),
          (.touch 0 cellC wC),
          (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false 0),
          (.tick 0 dA (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival),
          (.touch 0 cellA wA),
          (.tick 0 dBr (Instr.branch 7 5).readsArrival),
          (.touch 0 cellBr wBr),
          (.tick 0 dC3 (Instr.const 3 1).readsArrival),
          (.touch 0 cellC3 wC3),
          (.spawn 0 1 0),
          (.tick 0 dSp (Instr.spawn 3 0).readsArrival),
          (.touch 0 cellSp wSp),
          (.tick 0 dC4 (Instr.const 4 1).readsArrival),
          (.touch 0 cellC4 wC4),
          (.grant 0 1 ⟨0, 0, true⟩ none 0),
          (.tick 0 dG (Instr.grant 1 4 none).readsArrival),
          (.touch 0 cellG wG),
          (.tick 0 dC2 (Instr.const 2 1).readsArrival),
          (.touch 0 cellC2 wC2)] := by
    rw [hes1]
    rfl
  have hem2 : emitted CEv.emit (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
        visS0 dS0 cellS0 wS0) =
      [(.tick 1 dP (Instr.pick 1 5).readsArrival),
          (.touch 1 cellP wP),
          (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1),
          (.tick 1 dS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 1 cellS1 wS1),
          (.tick 0 dJ (Instr.jump 14).readsArrival),
          (.touch 0 cellJ wJ),
          (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0),
          (.tick 0 dS0 (Instr.store 1 6 2 .na 0 1 none).readsArrival),
          (.touch 0 cellS0 wS0)] := rfl
  have hlen2 : (emitted CEv.emit (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ wJ
        visS0 dS0 cellS0 wS0)).length = 10 := rfl
  have hctx1 : ∀ (j : Nat) (s : Step), (emitted CEv.emit es1)[j]? = some s → s.ctx = 0 := by
    intro j s hj
    rw [hem1] at hj
    have hj17 : j < 19 := (List.getElem?_eq_some_iff.mp hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j =
      12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 by omega) with rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj <;>
      cases hj <;> rfl
  have hctx2 : ∀ (j : Nat) (s : Step), (emitted CEv.emit (r10Evs2 dP cellP wP visS1 dS1
        cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0))[j]? = some s → s.ctx = 1 → j ≤ 4 := by
    intro j s hj hc
    rw [hem2] at hj
    have hj10 : j < 10 := (List.getElem?_eq_some_iff.mp hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 by omega) with rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hj <;>
      cases hj <;> simp only [Step.ctx] at hc <;> first | omega | cases hc
  have hnoCrash : ∀ (k : Nat), (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1
        cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0)))[k]? ≠ some .crash := by
    intro k hk
    rw [hrun, hem1, hem2] at hk
    have hk27 : k < 29 := by
      have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simpa only [List.length_append, List.length_cons, List.length_nil] using hlen
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k =
      12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
      k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.getElem?_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq, ↓reduceIte] at hk <;> cases hk
  have hnoPreempt : ∀ (k : Nat) c c', (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1
        dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0)))[k]? ≠
      some (.preempt c c') := by
    intro k c c' hk
    rw [hrun, hem1, hem2] at hk
    have hk27 : k < 29 := by
      have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simpa only [List.length_append, List.length_cons, List.length_nil] using hlen
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k =
      12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
      k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.getElem?_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq, ↓reduceIte] at hk <;> cases hk
  have hnoRevoke : ∀ (k : Nat) c hh, (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1
        dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0)))[k]? ≠
      some (.revoke c hh) := by
    intro k c hh hk
    rw [hrun, hem1, hem2] at hk
    have hk27 : k < 29 := by
      have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simpa only [List.length_append, List.length_cons, List.length_nil] using hlen
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k =
      12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨
      k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.length_append, List.length_cons, List.length_nil,
        List.getElem?_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq, ↓reduceIte] at hk <;> cases hk
  have hctxfull : ∀ (j : Nat) (s : Step), (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP
        visS1 dS1 cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0)))[j]? = some s →
      s.ctx = 1 → j ≤ 23 := by
    intro j s hj hc
    rw [hrun] at hj
    rcases lt_or_ge j 19 with hj17 | hj17
    · rw [List.getElem?_append_left (show j < (emitted CEv.emit es1).length by omega)] at hj
      have h0 := hctx1 j s hj
      rw [h0] at hc
      cases hc
    · have hle : (emitted CEv.emit es1).length ≤ j := by omega
      rw [List.getElem?_append_right hle, hlen17] at hj
      have h2 := hctx2 (j - 19) s hj hc
      omega
  have h19 : (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)))[21]? =
      some (.access 1 ⟨0, 0, true⟩ ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩ none dS1) := by
    rw [hrun, hem1, hem2]
    rfl
  have h20 : (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)))[22]? =
      some (.tick 1 dS1 (Instr.store 1 6 2 .na 0 1 none).readsArrival) := by
    rw [hrun, hem1, hem2]
    rfl
  have h21 : (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)))[23]? = some (.touch 1 cellS1 wS1) := by
    rw [hrun, hem1, hem2]
    rfl
  have h24 : (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1 dJ cellJ
        wJ visS0 dS0 cellS0 wS0)))[26]? =
      some (.access 0 ⟨0, 0, true⟩ ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩ none dS0) := by
    rw [hrun, hem1, hem2]
    rfl
  have stepHb_lt' : ∀ i j, StepHb (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1
        cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0))) i j → i < j := by
    intro i j h
    induction h with
    | po hlt _ _ _ _ _ => exact hlt
    | sync hs => exact hs.1
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2
  have hnohb : ∀ i j, StepHb (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1
        cellS1 wS1 dJ cellJ wJ visS0 dS0 cellS0 wS0))) i j →
      21 ≤ i → i ≤ 23 → j ≤ 23 := by
    intro i j hij
    refine StepHb.rec (motive := fun i j _ => 21 ≤ i → i ≤ 23 → j ≤ 23) ?_ ?_ ?_ hij
    · intro i j a b hlt hia hib hctx _ _ hi19 hi21
      rcases (show i = 21 ∨ i = 22 ∨ i = 23 by omega) with rfl | rfl | rfl
      · rw [h19] at hia
        cases hia
        exact hctxfull _ _ hib hctx.symm
      · rw [h20] at hia
        cases hia
        exact hctxfull _ _ hib hctx.symm
      · rw [h21] at hia
        cases hia
        exact hctxfull _ _ hib hctx.symm
    · intro i j hs hi19 hi21
      obtain ⟨hlt, hs⟩ := hs
      rcases hs with
        ⟨c, c', l, r, hi, hj, -⟩ | ⟨c, c', d, s, hi, hj, -⟩ | ⟨c, c', hi, hj, -⟩ |
        ⟨⟨s, hi⟩, hj⟩ | ⟨hi, s, hj⟩ | ⟨c, q, m, hi, hj, -⟩ |
        ⟨c, cap, d, shp, b, s, a, asz, hi, -, -, -, -, -, -⟩ | ⟨c, c', l, hi, hj⟩ |
        ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, -, hrel, -, -, -, -, -⟩ |
        ⟨c, c', s, hj, hi, -, -⟩ | ⟨c, c', c'', hi, hj, -⟩ |
        ⟨c, v, e, a, d, c', hh, hi, hj, -, -, -, -, -⟩ |
        ⟨c, v, e, c', hh, hi, hj, -, -, -, -, -⟩ |
        ⟨c, v, dd, a, shp, c', hh, hi, hj, -, -, -, -, -⟩ |
        ⟨c, v, dd, shp, c', hh, hi, hj, -, -, -, -, -⟩ |
        ⟨c, v, e, l, hi, hj, -, -, -, -⟩ <;>
        first
          | exact absurd hj (hnoRevoke j _ _)
          | exact absurd hj (hnoCrash j)
          | exact absurd hj (hnoPreempt j _ _)
          | exact absurd hi (hnoCrash i)
          | (rcases (show i = 21 ∨ i = 22 ∨ i = 23 by omega) with rfl | rfl | rfl <;>
              first
                | (rw [h19] at hi; cases hi; simp only [Order.releases, reduceCtorEq] at hrel)
                | (rw [h19] at hi; cases hi)
                | (rw [h20] at hi; cases hi)
                | (rw [h21] at hi; cases hi))
    · intro i j k hij1 hij2 ih1 ih2 hi19 hi21
      exact ih2 (le_trans hi19 (Nat.le_of_lt (stepHb_lt' i j hij1))) (ih1 hi19 hi21)
  have hno19 : ¬ StepHb (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1
        dJ cellJ wJ visS0 dS0 cellS0 wS0))) 21 26 := by
    intro hhb
    have hle := hnohb 21 26 hhb le_rfl (by omega)
    omega
  have hno24 : ¬ StepHb (emitted CEv.emit (es1 ++ (r10Evs2 dP cellP wP visS1 dS1 cellS1 wS1
        dJ cellJ wJ visS0 dS0 cellS0 wS0))) 26 21 := by
    intro hhb
    have hlt := stepHb_lt' _ _ hhb
    omega
  exact h10.1 21 26 (Or.inl ⟨1, ⟨0, 0, true⟩, ⟨1, .write, 0, .na, 0, none, 1, 0, 0⟩, none, dS1,
    0, ⟨0, 0, true⟩, ⟨0, .write, 0, .na, 1, none, 1, 0, 0⟩, none, dS0,
    h19, h24, ⟨rfl, show (1 : Nat) ≠ 0 by omega, Or.inl rfl⟩, Or.inl rfl, hno19, hno24⟩)

end Gabbro.Core.Goal.M1.RefAB2
