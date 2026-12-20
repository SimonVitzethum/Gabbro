module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA15

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The erasure refuter over machine A (NV:228 index 5): the labelled store of
  `r5_run` records a secret write of the starting domain, and the following
  domain switch is taken without erasing it.
-/

/-- NV:228 index `5` (`Erasure`): the domain switch at step `18` of the emitted
    run finds the secret write `(0, 7, 0, 0)` of its own domain unerased. -/
theorem k3m1_nv228_j5 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r5 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 5 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r5, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r5 = [] := by
      show rowsOfText (printTextOf r5D r5S) = []
      rw [rowsOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
      simp only [r5D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r5 = 0 := by
    show osOfText (printTextOf r5D r5S) = 0
    rw [osOfText_printTextOf r5_declPrintable r5_textOk r5_ne]
    rfl
  have hrowsH : M.rowsHold r5 h :=
    rowsHold_printHeader hE r5_declPrintable r5_textOk r5_ne hplat hblind
      hholds hrow hos
  obtain ⟨dC, cell1, w1, visA, dA, cell2, w2, visBr, dBr, cellBr, wBr, visAsk, dAsk, cellAsk, wAsk, visTake,
    dTake, cellTake, wTake, visMsg, dMsg, cellMsg, wMsg, visStore, dStore, cellStore,
    wStore, visSw, dSw, cellSw, wSw, shp, u, hreach, hidx, hsw, hdom, -, -, -⟩ :=
    r5_run hE hpage
  refine ⟨r5, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r5_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), _, u, hreach, ?_⟩
  intro hg
  have h5 : Erasure (M.decl r5).outside (M.start r5) (emitted CEv.emit _) := hg
  have h0 := h5 18 (.switchDomain 0 1 shp) hidx
  have h02 : ∀ w ∈ ((M.start r5).after (List.take 18 (emitted CEv.emit
      (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
        cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
        visSw dSw cellSw wSw shp)))).secretWrites,
      w.1 ≠ ((M.start r5).after (List.take 18 (emitted CEv.emit
        (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
          cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
          visSw dSw cellSw wSw shp)))).dom 0 := h0.2
  have hmem : (0, 7, 0, 0) ∈ ((M.start r5).after (List.take 18 (emitted CEv.emit
      (r5Evs dC cell1 w1 visA dA cell2 w2 visBr dBr cellBr wBr visAsk dAsk cellAsk wAsk visTake dTake
        cellTake wTake visMsg dMsg cellMsg wMsg visStore dStore cellStore wStore
        visSw dSw cellSw wSw shp)))).secretWrites := by
    rw [hsw]
    exact List.mem_cons_self
  have hne := h02 (0, 7, 0, 0) hmem
  rw [hdom] at hne
  exact hne rfl

end Gabbro.Core.Goal.M1.RefAB
