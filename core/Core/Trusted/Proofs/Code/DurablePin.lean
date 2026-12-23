module

public import Core.Trusted.Proofs.Goal.RowPins
import Core.Trusted.Proofs.Platform.S.Whole.Pages

/-
  Satisfiability of the row-11 pin of `CodeModel.NonVacuousTail`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Row 11's pin text: every forced row but it, and two durable words. -/
def pin11Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1, .durable (2 ^ 29) 2]

theorem pin11Ds_wellFormed : WellFormedText (printDeclText pin11Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0), (21, 0)]) rfl)

/-- The last component of `CodeModel.NonVacuousTail` minus `¬M.accepts`: a text with a durable region and every forced
    row but row 11 (`rowsOf` reads the rows of the text). -/
theorem row11Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ durableOfText p ≠ none ∧ durableMappableS p ∧ 8 ∉ rowsOfText p ∧ 11 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧
    26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut11 M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin11Ds) rfl
  have hd : durableOfText (printDeclText pin11Ds) = some (2 ^ 29, 2) := by
    unfold durableOfText
    rw [pin_declLines rfl]
    rfl
  refine ⟨pinModel fun _ => none, printDeclText pin11Ds, pin11Ds_wellFormed, by rw [hd]; exact Option.some_ne_none _,
    fun b n h => ?_, pin_no_row rfl rfl, pin_no_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
        pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl⟩⟩
  have h1 : some (DeclLine.durable b n) ∈ (declLines (printDeclText pin11Ds)).map some := by
    rw [pin_declLines rfl, ← declsOf_printDeclText (pin_printable rfl)]
    exact h
  rw [pin_declLines rfl] at h1
  obtain ⟨d, h2, h3⟩ := List.mem_map.mp h1
  cases h3
  have h4 := List.all_eq_true.mp (rfl : pin11Ds.all pinLine = true) _ h2
  obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h4
  cases beq_iff_eq.mp h5
  cases beq_iff_eq.mp h6
  exact ⟨by omega, by rw [contractOf_page]; omega, by omega, by omega⟩

end Gabbro.Core.Goal
