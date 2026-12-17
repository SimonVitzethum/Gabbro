module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB2.ListsA19

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-- NV:228 index `24` (`StoresWithinLabelRun`): a store of label-`1` data into
    a cell of label `0` (the empty handle names no cell, so the label join
    is against the empty cell's `0`). -/
theorem k3m1_nv228_j24 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r24 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 24 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r24, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r24 = [] := by
      show rowsOfText (printTextOf r24D r24S) = []
      rw [rowsOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
      simp only [r24D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r24 = 0 := by
    show osOfText (printTextOf r24D r24S) = 0
    rw [osOfText_printTextOf r24_declPrintable r24_textOk r24_ne]
    rfl
  have hrowsH : M.rowsHold r24 h :=
    rowsHold_printHeader hE r24_declPrintable r24_textOk r24_ne hplat hblind
      hholds hrow hos
  obtain ⟨es, d4, u, hreach, hidx, hcells8⟩ := r24_run hE (h := h)
  refine ⟨r24, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r24_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), es, u, hreach, ?_⟩
  intro hg
  have h24 : StoresWithinLabelRun (M.start r24) (emitted CEv.emit _) := hg
  have h0 : Flows 1 ((((M.start r24).after (List.take 8 (emitted CEv.emit es))).cells 0).elim 0 Cell.label) :=
    h24 8 (.access 0 noCap ⟨0, .write, 0, .sc, 7, none, 1, 0, 1⟩ none d4) hidx rfl
  rw [hcells8] at h0
  exact absurd h0 (fun hh => Nat.zero_ne_one hh)

end Gabbro.Core.Goal.M1.RefAB2
