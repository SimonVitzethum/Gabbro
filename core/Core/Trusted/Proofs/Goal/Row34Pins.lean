module

public import Core.Trusted.Proofs.Goal.RowPins

/-
  Satisfiability of the row-3 and row-4 pins of `CodeModel.NonVacuous` minus `¬M.accepts`: the row-3 text declares no
  fault envelope and misses row 3, the row-4 text declares a budget and misses every `bounded` row.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Row 3's pin text. -/
def pin3Ds : List DeclLine :=
  [.row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1]

theorem pin3Ds_wellFormed : WellFormedText (printDeclText pin3Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the row-3 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row3Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ (M.decl p).faults = none ∧ 3 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut3 M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin3Ds) rfl
  exact ⟨pinModel fun _ => none, printDeclText pin3Ds, pin3Ds_wellFormed, hq.faults, pin_no_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- Row 4's pin text: a declared budget without any `bounded` row. -/
def pin4Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 31, .row 37,
    .label 0 1, .os 1, .budget 0 10]

theorem pin4Ds_wellFormed : WellFormedText (printDeclText pin4Ds) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0), (1, 0)]) rfl)

/-- Satisfiable: the row-4 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row4Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) ∧
    (∀ m, 32 * m + 4 ∉ rowsOfText p) ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut4 M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := pin4Ds) rfl
  refine ⟨pinModel fun _ => none, printDeclText pin4Ds, pin4Ds_wellFormed, Or.inl ⟨0, 10, ?_⟩, fun m h => ?_,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_durable rfl rfl⟩⟩
  · show (declLines (printDeclText pin4Ds)).foldl (fun o d => match d with
      | .budget d' m => if d' = 0 then some m else o | _ => o) none = some 10
    rw [pin_declLines rfl]
    rfl
  · rw [pin_rows rfl] at h
    have h1 : 32 * m + 4 ∈ [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 37, 29, 30] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    have h2 : (32 * m + 4) % 32 = 4 := Nat.mul_add_mod 32 m 4
    rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
      rw [h1] at h2 <;> exact absurd h2 (by decide)

end Gabbro.Core.Goal
