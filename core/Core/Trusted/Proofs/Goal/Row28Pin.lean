module

public import Core.Trusted.Proofs.Goal.RowPins

/-
  Satisfiability of the row-28 pin of `CodeModel.NonVacuousRest`: a text that reads the clock without selecting row 28.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- The row-28 pin text: every forced row but row 28, question `0` at label `1`, `os 1`. -/
def blind28DsOs : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1]

theorem blind28DsOs_wellFormed : WellFormedText (printDeclText blind28DsOs) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Code that reads the clock at address `0`. -/
def clockCode : Nat → Option Instr
  | 0 => some (.clock 0)
  | _ => none

theorem clock_code (pc : Nat) (i : Instr) (h : clockCode pc = some i) : ∃ r, i = .clock r := by
  match pc, h with
  | 0, h => exact ⟨0, (Option.some.inj h).symm⟩
  | _ + 1, h => cases h

/-- Satisfiable: the row-28 pin of `CodeModel.NonVacuousRest` minus `¬M.accepts` — on a model whose
    code reads the clock at address `0`, the text above reads the clock without selecting row 28, carries
    every other forced row and `ForcedRowsBut28` whole. Refusal is the concrete model's business. -/
theorem row28Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    (∃ pc r, (M.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 M p := by
  have hq := pin_quiet clock_code (ds := blind28DsOs) rfl
  exact ⟨pinModel clockCode, printDeclText blind28DsOs, blind28DsOs_wellFormed, ⟨0, 0, by rw [pin_code rfl]; rfl⟩,
    pin_no_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

end Gabbro.Core.Goal
