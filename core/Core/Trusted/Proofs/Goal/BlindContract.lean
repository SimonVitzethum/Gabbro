module

public import Core.Trusted.Proofs.Goal.RowPins

/-
  Satisfiability of the pins of `CodeModel.NonVacuous` on the blind contract, on row 31 and on the frequency, minus
  `¬M.accepts`: refusal is the concrete model's business.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The text of the blind contract's pin: every forced row, question `0` at label `1`, no `os 1`. -/
def blindDs31 : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1]

theorem blindDs31_wellFormed : WellFormedText (printDeclText blindDs31) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0)]) rfl)

/-- Satisfiable: the full text-side premise bundle of the blind-contract conjunct of `CodeModel.NonVacuous` minus
    `¬M.accepts` — on a model with empty code, a well-formed text declaring rows 3, 5, 7, 12, 15, 18, 19 and 24–27
    and question `0` at label `1` (the secret trigger) satisfies the trigger, `osOfText = 0 ≠ 1`, every forced row
    of the conjunct and `ForcedRowsButOs` whole (row 31 declared, the blind contract the pin's
    own conjunct). Refusal is the concrete model's business. -/
theorem blindContractRefuser_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ SecretTrigger M p ∧
    osOfText p ≠ 1 ∧
    5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOs M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := blindDs31) rfl
  refine ⟨pinModel fun _ => none, printDeclText blindDs31, blindDs31_wellFormed, pin_secret rfl rfl, fun h => ?_,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
        pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩
  exact Nat.zero_ne_one ((pin_os (ds := blindDs31) rfl).symm.trans h)

/-- Satisfiable: the row-31 pin of `CodeModel.NonVacuousRest` minus `¬M.accepts` — on a model
    with empty code, the blind text (declaring rows 3, 5, 7, 12, 15, 18, 19, 24-27, question `0`
    at label `1`, with `os 1` declared) does not select row 31, carries every other forced row
    and `ForcedRows` whole.
    Refusal is the concrete model's business. -/
theorem row31Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 31 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
    27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ ForcedRows M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := blindDsOs) rfl
  exact ⟨pinModel fun _ => none, printDeclText blindDsOs, blindDsOs_wellFormed, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- Row 37's pin text: it holds a secret and states nothing about the clock frequency. -/
def pin37Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31,
    .label 0 1, .os 1]

theorem pin37Ds_wellFormed : WellFormedText (printDeclText pin37Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the pin of the frequency in `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row37Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ SecretTrigger M p ∧ 37 ∉ rowsOfText p ∧ opensFrequency p = false ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut37 M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin37Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin37Ds, pin37Ds_wellFormed, pin_secret rfl rfl, pin_no_row rfl rfl,
    pin_frequency rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

end Gabbro.Core.Goal
