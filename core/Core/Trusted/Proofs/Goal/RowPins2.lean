module

public import Core.Trusted.Proofs.Goal.RowPins

/- Satisfiability of the row-26 and row-27 pins of `CodeModel.NonVacuous` minus `¬M.accepts`
   (the generic pin lemma and the row-24/25 pins are in `Goal.RowPins`). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Row 26's pin text. -/
def pin26Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 27,
    .label 0 1, .os 1, .row 31]

/-- Row 27's pin text. -/
def pin27Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26,
    .label 0 1, .os 1, .row 31]

theorem pin26Ds_printable : ∀ d ∈ pin26Ds, DeclPrintable d := by
  intro d hd
  simp only [pin26Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin26Ds_declLines : declLines (printDeclText pin26Ds) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 27,
      .label 0 1, .os 1, .row 31] :=
  declLines_printDeclText pin26Ds_printable

theorem pin26Ds_rows : rowsOfText (printDeclText pin26Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 27, 31, 29, 30] := by
  show (declLines (printDeclText pin26Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2] ++
        (if (declLines (printDeclText pin26Ds)).any (fun e => match e with
          | .domain _ d' => decide (d' ≠ n)
          | _ => false) then [14] else [])
    | _ => []) ++ [29, 30] = _
  rw [pin26Ds_declLines]
  rfl

theorem pin26Ds_mem : ∀ d ∈ pin26Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin26Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-26 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row26Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 26 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  obtain ⟨M, p, hWF, hall, hout, hforced⟩ := pin_erfuellbar (ds := pin26Ds) (missing := 26)
    pin26Ds_mem
    (by
      show ([(20, 0), (19, 0)] : List (Nat × Nat)).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]⟩
      simp only [List.mem_singleton]
      intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega)
    (by unfold pin26Ds; exact List.cons_ne_nil _ _)
    (by
      intro ch
      show (declLines (printDeclText pin26Ds)).foldl (fun o d => match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
        none
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin26Ds)).foldl (fun o d => match d with
        | .random q' ws => if q' = q then ws else o | _ => o) [] = []
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin26Ds)).foldl (fun o d => match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none =
        none
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin26Ds)).any (fun d => match d with
        | .outside c' _ => c' == c | _ => false) = false
      rw [pin26Ds_declLines]
      rfl)
    (by
      show ((declLines (printDeclText pin26Ds)).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin26Ds)).foldl (fun o d => match d with
        | .budget d' m => if d' = c then some m else o | _ => o) none = none
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro l
      show (declLines (printDeclText pin26Ds)).foldl (fun o d => match d with
        | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
      rw [pin26Ds_declLines]
      rfl)
    (by
      show (declLines (printDeclText pin26Ds)).foldl (fun b d => match d with
        | .os n => n | _ => b) 0 = 1
      rw [pin26Ds_declLines]
      rfl)
    (by
      intro k hk hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | (rw [pin26Ds_rows];
              repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (by
      rw [pin26Ds_rows]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega)
    (Or.inr (Or.inr (Or.inl rfl)))
  exact ⟨M, p, hWF, hout,
    hall 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 24 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 25 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 27 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hforced⟩

theorem pin27Ds_printable : ∀ d ∈ pin27Ds, DeclPrintable d := by
  intro d hd
  simp only [pin27Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin27Ds_declLines : declLines (printDeclText pin27Ds) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26,
      .label 0 1, .os 1, .row 31] :=
  declLines_printDeclText pin27Ds_printable

theorem pin27Ds_rows : rowsOfText (printDeclText pin27Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 31, 29, 30] := by
  show (declLines (printDeclText pin27Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2] ++
        (if (declLines (printDeclText pin27Ds)).any (fun e => match e with
          | .domain _ d' => decide (d' ≠ n)
          | _ => false) then [14] else [])
    | _ => []) ++ [29, 30] = _
  rw [pin27Ds_declLines]
  rfl

theorem pin27Ds_mem : ∀ d ∈ pin27Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin27Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-27 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row27Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 27 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  obtain ⟨M, p, hWF, hall, hout, hforced⟩ := pin_erfuellbar (ds := pin27Ds) (missing := 27)
    pin27Ds_mem
    (by
      show ([(20, 0), (19, 0)] : List (Nat × Nat)).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]⟩
      simp only [List.mem_singleton]
      intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega)
    (by unfold pin27Ds; exact List.cons_ne_nil _ _)
    (by
      intro ch
      show (declLines (printDeclText pin27Ds)).foldl (fun o d => match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
        none
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin27Ds)).foldl (fun o d => match d with
        | .random q' ws => if q' = q then ws else o | _ => o) [] = []
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin27Ds)).foldl (fun o d => match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none =
        none
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin27Ds)).any (fun d => match d with
        | .outside c' _ => c' == c | _ => false) = false
      rw [pin27Ds_declLines]
      rfl)
    (by
      show ((declLines (printDeclText pin27Ds)).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin27Ds)).foldl (fun o d => match d with
        | .budget d' m => if d' = c then some m else o | _ => o) none = none
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro l
      show (declLines (printDeclText pin27Ds)).foldl (fun o d => match d with
        | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
      rw [pin27Ds_declLines]
      rfl)
    (by
      show (declLines (printDeclText pin27Ds)).foldl (fun b d => match d with
        | .os n => n | _ => b) 0 = 1
      rw [pin27Ds_declLines]
      rfl)
    (by
      intro k hk hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | (rw [pin27Ds_rows];
              repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (by
      rw [pin27Ds_rows]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega)
    (Or.inr (Or.inr (Or.inr rfl)))
  exact ⟨M, p, hWF, hout,
    hall 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 24 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 25 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 26 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hforced⟩

end Gabbro.Core.Goal
