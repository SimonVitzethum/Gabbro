module

public import Core.Trusted.Proofs.Goal.RowPins

/-
  Satisfiability of the row-24 to row-27 pins of `CodeModel.NonVacuous` minus `¬M.accepts`: each text selects every
  forced row but the pinned one.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Row 24's pin text. -/
def pin24Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1]

theorem pin24Ds_wellFormed : WellFormedText (printDeclText pin24Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the row-24 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row24Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 24 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin24Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin24Ds, pin24Ds_wellFormed, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- Row 25's pin text. -/
def pin25Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1]

theorem pin25Ds_wellFormed : WellFormedText (printDeclText pin25Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the row-25 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row25Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 25 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin25Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin25Ds, pin25Ds_wellFormed, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- Row 26's pin text. -/
def pin26Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 27, .row 31, .row 37,
    .label 0 1, .os 1]

theorem pin26Ds_wellFormed : WellFormedText (printDeclText pin26Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the row-26 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row26Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 26 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin26Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin26Ds, pin26Ds_wellFormed, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- Row 27's pin text. -/
def pin27Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 31, .row 37,
    .label 0 1, .os 1]

theorem pin27Ds_wellFormed : WellFormedText (printDeclText pin27Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the row-27 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row27Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 27 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin27Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin27Ds, pin27Ds_wellFormed, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

end Gabbro.Core.Goal
