module

public import Core.Trusted.Proofs.Goal.RowPins

/- Satisfiability of the row-3 and row-4 pins of `CodeModel.NonVacuous` minus `¬M.accepts`:
   the row-3 text declares no fault envelope (`faults = none`) and misses row 3, the row-4
   text declares a budget and misses every `bounded` row; each carries every other forced
   row and its pin bundle (`ForcedRowsBut3` resp. `ForcedRowsBut4`) on the empty-code model.
   Refusal is the concrete model's business. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Row 3's pin text: rows 5, 7, 12, 15, 18, 19, 24–27, 31, question `0` at label `1`, `os 1`. -/
def pin3Ds : List DeclLine :=
  [.row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27,
    .label 0 1, .os 1, .row 31]

theorem pin3Ds_printable : ∀ d ∈ pin3Ds, DeclPrintable d := by
  intro d hd
  simp only [pin3Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin3Ds_declLines : declLines (printDeclText pin3Ds) =
    [.row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27,
      .label 0 1, .os 1, .row 31] :=
  declLines_printDeclText pin3Ds_printable

theorem pin3Ds_rows : rowsOfText (printDeclText pin3Ds) =
    [5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := by
  show (declLines (printDeclText pin3Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2] ++
        (if (declLines (printDeclText pin3Ds)).any (fun e => match e with
          | .domain _ d' => decide (d' ≠ n)
          | _ => false) then [14] else [])
    | _ => []) ++ [29, 30] = _
  rw [pin3Ds_declLines]
  rfl

theorem pin3Ds_mem : ∀ d ∈ pin3Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin3Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-3 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row3Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ (M.decl p).faults = none ∧ 3 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut3 M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText pin3Ds with hPdef
  have hdl : declLines P = pin3Ds := pin3Ds_declLines
  have hcode : (M.code P).instr = fun _ => none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = fun _ => none
    have hdev : devicesOfText P = [] := by
      show ((declLines P).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [hdl]
      rfl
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
      | .outside c' _ => c' == c | _ => false) = false
    rw [hdl]
    rfl
  have hbudget : ∀ c, (M.decl P).budget c = none := by
    intro c
    show (declLines P).foldl (fun o d => match d with
      | .budget d' m => if d' = c then some m else o | _ => o) none = none
    rw [hdl]
    rfl
  have hhold : ∀ l, (M.decl P).holdLimit l = none := by
    intro l
    show (declLines P).foldl (fun o d => match d with
      | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
    rw [hdl]
    rfl
  have hfaults : (M.decl P).faults = none := by
    show (declLines P).foldl (fun o d => match d with | .faults n p => some (n, p) | _ => o) none = none
    rw [hdl]
    rfl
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
  have hrows : rowsOfText P = [5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := pin3Ds_rows
  have hmem : ∀ k ∈ ([5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
      k ∈ rowsOfText P := by
    intro k hk
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hrows] <;>
      repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hClock : ((∃ pc r, (M.code P).instr pc = some (.clock r)) → 28 ∈ rowsOfText P) := by
    rintro ⟨pc, r, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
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
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * c ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDevF : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      9 ∈ rowsOfText P ∧ 13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧
      30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  have hBounded : (((∃ c n, (M.decl P).budget c = some n) ∨
        (∃ l n, (M.decl P).holdLimit l = some n)) → ∃ m, 32 * m + 4 ∈ rowsOfText P) := by
    rintro (⟨c, n, hn⟩ | ⟨l, n, hn⟩)
    · rw [hbudget c] at hn; cases hn
    · rw [hhold l] at hn; cases hn
  refine ⟨M, P, printDeclText_wellFormed (by unfold pin3Ds; exact List.cons_ne_nil _ _)
    pin3Ds_mem ?_, hfaults, ?_,
    hmem 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 24 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 25 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 26 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 27 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    ⟨hClock, hSess, hRand, hGuess, hCrypto,
      fun _ => ⟨hmem 5 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hmem 12 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hmem 15 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hos⟩, hOut, hDevF, hBounded⟩⟩
  · show ([(20, 0), (19, 0)] : List (Nat × Nat)).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_true]⟩
    simp only [List.mem_singleton]
    intro hcon
    simp only [Prod.mk.injEq] at hcon
    omega
  · rw [hrows]
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    omega

/-- Row 4's pin text: every row of the row-24 pin text (row 3 included), `os 1`, and a
    declared budget of `10` for domain `0` — the trigger without any `bounded` row. -/
def pin4Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26,
    .row 27, .label 0 1, .os 1, .row 31, .budget 0 10]

theorem pin4Ds_printable : ∀ d ∈ pin4Ds, DeclPrintable d := by
  intro d hd
  simp only [pin4Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> exact True.intro

theorem pin4Ds_declLines : declLines (printDeclText pin4Ds) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26,
      .row 27, .label 0 1, .os 1, .row 31, .budget 0 10] :=
  declLines_printDeclText pin4Ds_printable

theorem pin4Ds_rows : rowsOfText (printDeclText pin4Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := by
  show (declLines (printDeclText pin4Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2] ++
        (if (declLines (printDeclText pin4Ds)).any (fun e => match e with
          | .domain _ d' => decide (d' ≠ n)
          | _ => false) then [14] else [])
    | _ => []) ++ [29, 30] = _
  rw [pin4Ds_declLines]
  rfl

theorem pin4Ds_mem : ∀ d ∈ pin4Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin4Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-4 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row4Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) ∧
    (∀ m, 32 * m + 4 ∉ rowsOfText p) ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut4 M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText pin4Ds with hPdef
  have hdl : declLines P = pin4Ds := pin4Ds_declLines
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
      | .outside c' _ => c' == c | _ => false) = false
    rw [hdl]
    rfl
  have hbudget0 : (M.decl P).budget 0 = some 10 := by
    show (declLines P).foldl (fun o d => match d with
      | .budget d' m => if d' = 0 then some m else o | _ => o) none = some 10
    rw [hdl]
    rfl
  have hos : osOfText P = 1 := by
    show (declLines P).foldl (fun b d => match d with | .os n => n | _ => b) 0 = 1
    rw [hdl]
    rfl
  have hrows : rowsOfText P = [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := pin4Ds_rows
  have hmem : ∀ k ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
      k ∈ rowsOfText P := by
    intro k hk
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hrows] <;>
      repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hClock : ((∃ pc r, (M.code P).instr pc = some (.clock r)) → 28 ∈ rowsOfText P) := by
    rintro ⟨pc, r, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ =>
    hmem 3 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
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
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * c ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDevF : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      9 ∈ rowsOfText P ∧ 13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧
      30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  refine ⟨M, P, printDeclText_wellFormed (by unfold pin4Ds; exact List.cons_ne_nil _ _)
    pin4Ds_mem ?_, Or.inl ⟨0, 10, hbudget0⟩, ?_,
    hmem 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 24 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 25 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 26 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 27 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    hmem 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
    ⟨hClock, hSess, hFault, hRand, hGuess, hCrypto,
      fun _ => ⟨hmem 5 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hmem 12 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hmem 15 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)),
        hos⟩, hOut, hDevF⟩⟩
  · show ([(20, 0), (19, 0), (1, 0)] : List (Nat × Nat)).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · exact List.not_mem_cons_of_ne_of_not_mem
        (by intro hcon; injection hcon with h1 _h2; omega)
        (by intro hcon; cases hcon; rename_i htail; cases htail)
    · rw [List.nodup_cons]
      refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]⟩
      intro hcon
      cases hcon
      rename_i htail
      cases htail
  · intro m hm
    have hmod : (32 * m + 4) % 32 = 4 := by
      have e : 32 * m + 4 = 4 + 32 * m := by
        rw [Nat.add_comm (32 * m) 4]
      have h4 : (4 : Nat) % 32 = 4 := Nat.mod_eq_of_lt (by decide)
      rw [e, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, h4]
    rw [hrows] at hm
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      rw [hm] at hmod <;> exact absurd hmod (by decide)

end Gabbro.Core.Goal
