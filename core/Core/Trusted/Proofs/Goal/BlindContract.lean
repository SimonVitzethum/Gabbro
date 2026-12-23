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
    osOfText p ≠ 1 ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOs M p := by
  have hq := pin_quiet (f := fun _ => none) no_code (ds := blindDs31) rfl
  refine ⟨pinModel fun _ => none, printDeclText blindDs31, blindDs31_wellFormed, pin_secret rfl rfl, fun h => ?_,
    pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
        pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_row rfl rfl,
    ⟨pin_clock rfl, hq.session, fun _ => pin_row rfl rfl, hq.random, hq.guess, fun h => (hq.crypto h).elim,
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, pin_stated rfl rfl⟩,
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
      fun _ => ⟨pin_timing rfl rfl, pin_row rfl rfl, pin_row rfl rfl, (pin_os rfl).trans rfl, pin_stated rfl rfl⟩,
      hq.outside, hq.devices, pin_bounded rfl rfl, pin_durable rfl rfl⟩⟩

/-- The pin texts of rows 5 (`t`) and 37: each holds a secret and states nothing about the one. -/
def unstatedDs (t : Bool) : List DeclLine :=
  [.row 3, .row (if t then 37 else 5), .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27,
    .row 31, .label 0 1, .os 1]

theorem unstatedDs_wellFormed (t : Bool) : WellFormedText (printDeclText (unstatedDs t)) := by
  cases t <;> exact printDeclText_wellFormed (List.cons_ne_nil _ _) rfl (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

/-- Satisfiable: the pins of the time of operands and of the frequency in `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem unstatedPin_erfuellbar (t : Bool) : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ SecretTrigger M p ∧
    (if t then 5 else 37) ∉ rowsOfText p ∧ (if t then opensTiming p else opensFrequency p) = false ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧
      ForcedRowsStating M p (if t then FrequencyStated p else TimingStated p) := by
  refine ⟨pinModel fun _ => none, printDeclText (unstatedDs t), unstatedDs_wellFormed t, ?_⟩
  have h : (unstatedDs t).all pinLine = true := by cases t <;> rfl
  have hb : ([3, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31].all fun k => (rowsOfLines (unstatedDs t)).contains k) =
      true := by cases t <;> rfl
  have hr : ∀ k ∈ [3, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31], k ∈ rowsOfText (printDeclText (unstatedDs t)) :=
    fun k hk => pin_row h (List.all_eq_true.mp hb k hk)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  obtain ⟨h3, h7, h12, h15, h18, h19, h24, h25, h26, h27, h29, h31⟩ := hr
  have hq := pin_quiet (f := fun _ => none) no_code (ds := unstatedDs t) h
  refine ⟨pin_secret h (by cases t <;> rfl), ?_, ?_, h7, h18, h19, h24, h25, h26, h27, h29, h31, pin_clock h,
    hq.session, fun _ => h3, hq.random, hq.guess, fun h => (hq.crypto h).elim,
    fun _ => ⟨?_, h12, h15, (pin_os h).trans (by cases t <;> rfl)⟩, hq.outside, hq.devices,
    pin_bounded h (by cases t <;> rfl), pin_durable h (by cases t <;> rfl)⟩
  · cases t <;> exact pin_no_row rfl rfl
  · cases t
    · exact pin_frequency rfl
    · exact pin_openTiming rfl
  · cases t
    · exact pin_timing rfl rfl
    · exact pin_stated rfl rfl

end Gabbro.Core.Goal
