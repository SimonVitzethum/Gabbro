module

public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Goal.Lengths
public import Core.Trusted.Proofs.Goal.PinText

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The blind-contract witness text is well formed, an instance of `printDeclText_wellFormed`. -/
theorem blindWellFormed : WellFormedText (printDeclText blindDs) := by
  apply printDeclText_wellFormed
  · unfold blindDs
    exact List.cons_ne_nil _ _
  · intro d hd
    simp only [blindDs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))
  · simp only [blindDs, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]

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
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText blindDs31 with hPdef
  have hdl : declLines P =
      [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
        .row 26, .row 27, .label 0 1, .row 31] :=
    blindDs31_declLines
  have hlab : labelOfText P 0 = 1 := by
    show (declLines P).foldl (fun n d => match d with
      | .label q' m => if q' = 0 then m else n | _ => n) 0 |||
      ((declLines P).foldl (fun o d => match d with
        | .channel n' p l => if n' = 0 then some (p, l) else o | _ => o) none).elim 0 Prod.snd = 1
    rw [hdl]
    rfl
  have hos : osOfText P = 0 := by
    show (declLines P).foldl (fun b d => match d with | .os n => n | _ => b) 0 = 0
    rw [hdl]
    rfl
  have hdev : devicesOfText P = [] := by
    show ((declLines P).filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
    rw [hdl]
    rfl
  have hcode : (M.code P).instr = fun _ => none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = fun _ => none
    rw [hdev]
    rfl
  have hsession : ∀ ch, (M.decl P).session ch = none := by
    intro ch
    show (declLines P).foldl (fun o d => match d with
      | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
      none
    rw [hdl]
    rfl
  have hrandom : ∀ q, (M.decl P).random q = [] := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .random q' ws => if q' = q then ws else o | _ => o) [] = []
    rw [hdl]
    rfl
  have hguess : ∀ q, (M.decl P).guess q = none := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none = none
    rw [hdl]
    rfl
  have houtside : ∀ c, (M.decl P).outside c = false := by
    intro c
    show (declLines P).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) =
      false
    rw [hdl]
    rfl
  have hbudget : ∀ c, (M.decl P).budget c = none := by
    intro c
    show (declLines P).foldl (fun o d => match d with
      | .budget d' m => if d' = c then some m else o | _ => o) none = none
    rw [hdl]; rfl
  have hhold : ∀ l, (M.decl P).holdLimit l = none := by
    intro l
    show (declLines P).foldl (fun o d => match d with
      | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
    rw [hdl]; rfl
  have h3 : 3 ∈ rowsOfText P := by rw [blindDs31_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h5 : 5 ∈ rowsOfText P := by rw [blindDs31_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h7 : 7 ∈ rowsOfText P := by rw [blindDs31_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h12 : 12 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h15 : 15 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h18 : 18 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h19 : 19 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h24 : 24 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h25 : 25 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h26 : 26 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h27 : 27 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h29 : 29 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h31 : 31 ∈ rowsOfText P := by rw [blindDs31_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => h3
  have hRand : ((∃ q, (M.decl P).random q ≠ []) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, h⟩
    rw [hrandom q] at h
    exact absurd rfl h
  have hGuess : ((∃ q a b k, (M.decl P).guess q = some (a, b, k)) →
      17 ∈ rowsOfText P) := by
    rintro ⟨q, a, b, k, h⟩
    rw [hguess q] at h
    cases h
  have hCrypto : (((∃ pc r k d pu, (M.code P).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code P).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code P).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code P).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code P).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText P ∧ 10 ∈ rowsOfText P ∧ 12 ∈ rowsOfText P ∧ 15 ∈ rowsOfText P ∧
        23 ∈ rowsOfText P) := by
    intro h
    rcases h with ⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩ <;>
      rw [hcode] at hpc <;> cases hpc
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * (c % 2 ^ 64) ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hClock : ((∃ pc r, (M.code P).instr pc = some (.clock r)) → 28 ∈ rowsOfText P) := by
    rintro ⟨pc, r, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      9 ∈ rowsOfText P ∧ 13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧
      30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  have hDevPlain : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  have hBounded : ForcedBounded4 M P := by
    rintro (⟨c, n, hn⟩ | ⟨l, n, hn⟩)
    · rw [hbudget c] at hn; cases hn
    · rw [hhold l] at hn; cases hn
  have hForced : ForcedRowsButOs M P := by
    refine ⟨hClock, hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨h5, h12, h15⟩, hOut, ?_, hBounded,
      fun h => absurd (by unfold durableOfText; rw [hdl]; rfl) h⟩
    exact hDev
  have hWF : WellFormedText P := blindDs31_wellFormed
  refine ⟨M, P, hWF,
    Or.inl ⟨0, by rw [hlab]; omega⟩, by rw [hos]; omega,
    h5, h12, h15, h7, h18, h19, h24, h25, h26, h27, h29, h31,
    hForced⟩

/-- Satisfiable: the row-31 pin of `CodeModel.NonVacuousRest` minus `¬M.accepts` — on a model
    with empty code, the blind text (declaring rows 3, 5, 7, 12, 15, 18, 19, 24-27, question `0`
    at label `1`, with `os 1` declared) does not select row 31, carries every other forced row
    and `ForcedRows` whole.
    Refusal is the concrete model's business. -/
theorem row31Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 31 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
    27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ ForcedRows M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText blindDsOs with hPdef
  have hdl : declLines P =
      [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
        .row 26, .row 27, .label 0 1, .os 1] :=
    blindDsOs_declLines
  have hos : osOfText P = 1 := by
    show (declLines P).foldl (fun b d => match d with | .os n => n | _ => b) 0 = 1
    rw [hdl]
    rfl
  have hdev : devicesOfText P = [] := by
    show ((declLines P).filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
    rw [hdl]
    rfl
  have hcode : (M.code P).instr = fun _ => none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = fun _ => none
    rw [hdev]
    rfl
  have hsession : ∀ ch, (M.decl P).session ch = none := by
    intro ch
    show (declLines P).foldl (fun o d => match d with
      | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
      none
    rw [hdl]
    rfl
  have hrandom : ∀ q, (M.decl P).random q = [] := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .random q' ws => if q' = q then ws else o | _ => o) [] = []
    rw [hdl]
    rfl
  have hguess : ∀ q, (M.decl P).guess q = none := by
    intro q
    show (declLines P).foldl (fun o d => match d with
      | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none = none
    rw [hdl]
    rfl
  have houtside : ∀ c, (M.decl P).outside c = false := by
    intro c
    show (declLines P).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) =
      false
    rw [hdl]
    rfl
  have hbudget : ∀ c, (M.decl P).budget c = none := by
    intro c
    show (declLines P).foldl (fun o d => match d with
      | .budget d' m => if d' = c then some m else o | _ => o) none = none
    rw [hdl]; rfl
  have hhold : ∀ l, (M.decl P).holdLimit l = none := by
    intro l
    show (declLines P).foldl (fun o d => match d with
      | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
    rw [hdl]; rfl
  have h3 : 3 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h5 : 5 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h7 : 7 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                   repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h12 : 12 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h15 : 15 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h18 : 18 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h19 : 19 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h24 : 24 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h25 : 25 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h26 : 26 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h27 : 27 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have h29 : 29 ∈ rowsOfText P := by rw [blindDsOs_rows]
                                     repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hnot31 : 31 ∉ rowsOfText P := by
    rw [blindDsOs_rows]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega
  have hClock : ((∃ pc r, (M.code P).instr pc = some (.clock r)) → 28 ∈ rowsOfText P) := by
    rintro ⟨pc, r, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => h3
  have hRand : ((∃ q, (M.decl P).random q ≠ []) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, h⟩
    rw [hrandom q] at h
    exact absurd rfl h
  have hGuess : ((∃ q a b k, (M.decl P).guess q = some (a, b, k)) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, a, b, k, h⟩
    rw [hguess q] at h
    cases h
  have hCrypto : (((∃ pc r k d pu, (M.code P).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code P).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code P).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code P).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code P).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText P ∧ 10 ∈ rowsOfText P ∧ 12 ∈ rowsOfText P ∧ 15 ∈ rowsOfText P ∧
        23 ∈ rowsOfText P) := by
    intro h
    rcases h with ⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩ <;>
      rw [hcode] at hpc <;> cases hpc
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * (c % 2 ^ 64) ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      9 ∈ rowsOfText P ∧ 13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧
      30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  refine ⟨M, P, blindDsOs_wellFormed, hnot31, h7, h18, h19, h24, h25, h26, h27, h29,
    ⟨hClock, hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨h5, h12, h15, hos⟩, hOut, hDev, (by
      rintro (⟨c, n, hn⟩ | ⟨l, n, hn⟩)
      · rw [hbudget c] at hn; cases hn
      · rw [hhold l] at hn; cases hn),
      fun h => absurd (by unfold durableOfText; rw [hdl]; rfl) h⟩⟩

end Gabbro.Core.Goal
