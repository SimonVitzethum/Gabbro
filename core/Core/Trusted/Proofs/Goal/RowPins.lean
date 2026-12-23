module

public import Core.Trusted.Proofs.Goal.Row28Pin

/- Satisfiability of the row-24–27 pins of `CodeModel.NonVacuous` minus `¬M.accepts`: one generic
   lemma over a pin text (rows 3, 5, 7, 12, 15, 18, 19, 24–27, 29 always and 31 declared, question
   `0` at label `1`, `os 1`, exactly the pinned row `24 ≤ missing ≤ 27` absent), instantiated four
   times. On a model with empty code the text satisfies every forced row except the pinned one
   and `ForcedRows` whole; refusal is the concrete model's business. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Generic pin satisfiability: a well-formed pin text (no session/random/guess/outside/device declaration, `os 1`)
    missing exactly row `missing` among the forced rows satisfies `ForcedRowsBut11` whole on the empty-code model. -/
theorem pin_of_wellFormed {ds : List DeclLine} {missing : Nat}
    (hwf : WellFormedText (printDeclText ds))
    (hsession : ∀ ch, (Decl.ofText (printDeclText ds)).session ch = none)
    (hrandom : ∀ q, (Decl.ofText (printDeclText ds)).random q = [])
    (hguess : ∀ q, (Decl.ofText (printDeclText ds)).guess q = none)
    (houtside : ∀ c, (Decl.ofText (printDeclText ds)).outside c = false)
    (hdev : devicesOfText (printDeclText ds) = [])
    (hbudget : ∀ c, (Decl.ofText (printDeclText ds)).budget c = none)
    (hhold : ∀ l, (Decl.ofText (printDeclText ds)).holdLimit l = none)
    (hos : osOfText (printDeclText ds) = 1)
    (hin : ∀ k ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
      k ≠ missing → k ∈ rowsOfText (printDeclText ds))
    (hout : missing ∉ rowsOfText (printDeclText ds))
    (hmissing : missing = 11 ∨ missing = 24 ∨ missing = 25 ∨ missing = 26 ∨ missing = 27) :
    ∃ (M : CodeModel) (p : String), p = printDeclText ds ∧ WellFormedText p ∧
      (∀ k ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
        k ≠ missing → k ∈ rowsOfText p) ∧
      missing ∉ rowsOfText p ∧ ForcedRowsBut11 M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText ds with hPdef
  have hsessionM : ∀ ch, (M.decl P).session ch = none := hsession
  have hrandomM : ∀ q, (M.decl P).random q = [] := hrandom
  have hguessM : ∀ q, (M.decl P).guess q = none := hguess
  have houtsideM : ∀ c, (M.decl P).outside c = false := houtside
  have hdevM : devicesOfText P = [] := hdev
  have hbudgetM : ∀ c, (M.decl P).budget c = none := hbudget
  have hholdM : ∀ l, (M.decl P).holdLimit l = none := hhold
  have hosM : osOfText P = 1 := hos
  have hcode : (M.code P).instr = fun _ => none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = fun _ => none
    rw [hdevM]
    rfl
  have hmem3 : (3 : Nat) ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat) := by
    exact List.mem_cons_self
  have hmem5 : (5 : Nat) ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat) := by
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hmem12 : (12 : Nat) ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat) := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  have hmem15 : (15 : Nat) ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat) := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have h3 : 3 ∈ rowsOfText P := hin 3 hmem3 (by omega)
  have h5 : 5 ∈ rowsOfText P := hin 5 hmem5 (by omega)
  have h12 : 12 ∈ rowsOfText P := hin 12 hmem12 (by omega)
  have h15 : 15 ∈ rowsOfText P := hin 15 hmem15 (by omega)
  have hClock : ((∃ pc r, (M.code P).instr pc = some (.clock r)) → 28 ∈ rowsOfText P) := by
    rintro ⟨pc, r, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsessionM ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => h3
  have hRand : ((∃ q, (M.decl P).random q ≠ []) → 17 ∈ rowsOfText P) := by
    rintro ⟨q, h⟩
    rw [hrandomM q] at h
    exact absurd rfl h
  have hGuess : ((∃ q a b k, (M.decl P).guess q = some (a, b, k)) →
      17 ∈ rowsOfText P) := by
    rintro ⟨q, a, b, k, h⟩
    rw [hguessM q] at h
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
    rw [houtsideM c] at hc
    cases hc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      9 ∈ rowsOfText P ∧ 13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧
      30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdevM] at h; exact absurd rfl h
    · rw [houtsideM c] at hc; cases hc
  have hBounded : (((∃ c n, (M.decl P).budget c = some n) ∨
        (∃ l n, (M.decl P).holdLimit l = some n)) → ∃ m, 32 * m + 4 ∈ rowsOfText P) := by
    rintro (⟨c, n, hn⟩ | ⟨l, n, hn⟩)
    · rw [hbudgetM c] at hn; cases hn
    · rw [hholdM l] at hn; cases hn
  refine ⟨M, P, rfl, hwf, hin, hout,
    ⟨hClock, hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨h5, h12, h15, hosM⟩, hOut, hDev,
      hBounded⟩⟩

/-- Generic pin satisfiability: a pin text (lines in the pin set, no repeated key, no
    session/random/guess/outside/device declaration, label `0` at `1`, `os 1`) missing exactly
    row `missing` among the forced rows satisfies `ForcedRows` whole on the empty-code model. -/
theorem pin_erfuellbar {ds : List DeclLine} {missing : Nat}
    (hmem : ∀ d ∈ ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨ d = .row 15 ∨
      d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨ d = .row 27 ∨
      d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10)
    (hnd : (ds.filterMap DeclLine.key).Nodup) (hne : ds ≠ [])
    (hsession : ∀ ch, (Decl.ofText (printDeclText ds)).session ch = none)
    (hrandom : ∀ q, (Decl.ofText (printDeclText ds)).random q = [])
    (hguess : ∀ q, (Decl.ofText (printDeclText ds)).guess q = none)
    (houtside : ∀ c, (Decl.ofText (printDeclText ds)).outside c = false)
    (hdev : devicesOfText (printDeclText ds) = [])
    (hbudget : ∀ c, (Decl.ofText (printDeclText ds)).budget c = none)
    (hhold : ∀ l, (Decl.ofText (printDeclText ds)).holdLimit l = none)
    (hdurable : durableOfText (printDeclText ds) = none)
    (hos : osOfText (printDeclText ds) = 1)
    (hin : ∀ k ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
      k ≠ missing → k ∈ rowsOfText (printDeclText ds))
    (hout : missing ∉ rowsOfText (printDeclText ds))
    (hmissing : missing = 24 ∨ missing = 25 ∨ missing = 26 ∨ missing = 27) :
    ∃ (M : CodeModel) (p : String), WellFormedText p ∧
      (∀ k ∈ ([3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 29, 31] : List Nat),
        k ≠ missing → k ∈ rowsOfText p) ∧
      missing ∉ rowsOfText p ∧ ForcedRows M p := by
  obtain ⟨M, p, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := pin_of_wellFormed (printDeclText_wellFormed hne hmem hnd) hsession hrandom hguess houtside
    hdev hbudget hhold hos hin hout (Or.inr hmissing)
  exact ⟨M, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, fun h => absurd hdurable h⟩

/-- Row 24's pin text: rows 3, 5, 7, 12, 15, 18, 19, 25–27, 31, question `0` at label `1`, `os 1`. -/
def pin24Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 25, .row 26, .row 27,
    .label 0 1, .os 1, .row 31]

/-- Row 25's pin text. -/
def pin25Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 26, .row 27,
    .label 0 1, .os 1, .row 31]

theorem pin24Ds_printable : ∀ d ∈ pin24Ds, DeclPrintable d := by
  intro d hd
  simp only [pin24Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin24Ds_declLines : declLines (printDeclText pin24Ds) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 25, .row 26, .row 27,
      .label 0 1, .os 1, .row 31] :=
  declLines_printDeclText pin24Ds_printable

theorem pin24Ds_rows : rowsOfText (printDeclText pin24Ds) =
    [3, 5, 7, 12, 15, 18, 19, 25, 26, 27, 31, 29, 30] := by
  show (declLines (printDeclText pin24Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30] = _
  rw [pin24Ds_declLines]
  rfl

theorem pin24Ds_mem : ∀ d ∈ pin24Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin24Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-24 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row24Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 24 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  obtain ⟨M, p, hWF, hall, hout, hforced⟩ := pin_erfuellbar (ds := pin24Ds) (missing := 24)
    pin24Ds_mem
    (by
      show ([(20, 0), (19, 0)] : List (Nat × Nat)).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true]⟩
      simp only [List.mem_singleton]
      intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega)
    (by unfold pin24Ds; exact List.cons_ne_nil _ _)
    (by
      intro ch
      show (declLines (printDeclText pin24Ds)).foldl (fun o d => match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
        none
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin24Ds)).foldl (fun o d => match d with
        | .random q' ws => if q' = q then ws else o | _ => o) [] = []
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin24Ds)).foldl (fun o d => match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none =
        none
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin24Ds)).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) = false
      rw [pin24Ds_declLines]
      rfl)
    (by
      show ((declLines (printDeclText pin24Ds)).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin24Ds)).foldl (fun o d => match d with
        | .budget d' m => if d' = c then some m else o | _ => o) none = none
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro l
      show (declLines (printDeclText pin24Ds)).foldl (fun o d => match d with
        | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
      rw [pin24Ds_declLines]
      rfl)
    (by
      unfold durableOfText
      rw [pin24Ds_declLines]
      rfl)
    (by
      show (declLines (printDeclText pin24Ds)).foldl (fun b d => match d with
        | .os n => n | _ => b) 0 = 1
      rw [pin24Ds_declLines]
      rfl)
    (by
      intro k hk hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | (rw [pin24Ds_rows];
              repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (by
      rw [pin24Ds_rows]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega)
    (Or.inl rfl)
  exact ⟨M, p, hWF, hout,
    hall 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 25 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 26 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 27 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hforced⟩

theorem pin25Ds_printable : ∀ d ∈ pin25Ds, DeclPrintable d := by
  intro d hd
  simp only [pin25Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin25Ds_declLines : declLines (printDeclText pin25Ds) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 26, .row 27,
      .label 0 1, .os 1, .row 31] :=
  declLines_printDeclText pin25Ds_printable

theorem pin25Ds_rows : rowsOfText (printDeclText pin25Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 26, 27, 31, 29, 30] := by
  show (declLines (printDeclText pin25Ds)).flatMap (fun d => match d with
    | .row i => [i] | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30] = _
  rw [pin25Ds_declLines]
  rfl

theorem pin25Ds_mem : ∀ d ∈ pin25Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 := by
  intro d hd
  simp only [pin25Ds, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

/-- Satisfiable: the row-25 pin of `CodeModel.NonVacuous` minus `¬M.accepts`. -/
theorem row25Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ 25 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p := by
  obtain ⟨M, p, hWF, hall, hout, hforced⟩ := pin_erfuellbar (ds := pin25Ds) (missing := 25)
    pin25Ds_mem
    (by
      show ([(20, 0), (19, 0)] : List (Nat × Nat)).Nodup
      rw [List.nodup_cons]
      refine ⟨?_, by simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
        not_false_eq_true, and_true]⟩
      simp only [List.mem_singleton]
      intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega)
    (by unfold pin25Ds; exact List.cons_ne_nil _ _)
    (by
      intro ch
      show (declLines (printDeclText pin25Ds)).foldl (fun o d => match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none =
        none
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin25Ds)).foldl (fun o d => match d with
        | .random q' ws => if q' = q then ws else o | _ => o) [] = []
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro q
      show (declLines (printDeclText pin25Ds)).foldl (fun o d => match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none =
        none
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin25Ds)).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) = false
      rw [pin25Ds_declLines]
      rfl)
    (by
      show ((declLines (printDeclText pin25Ds)).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro c
      show (declLines (printDeclText pin25Ds)).foldl (fun o d => match d with
        | .budget d' m => if d' = c then some m else o | _ => o) none = none
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro l
      show (declLines (printDeclText pin25Ds)).foldl (fun o d => match d with
        | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
      rw [pin25Ds_declLines]
      rfl)
    (by
      unfold durableOfText
      rw [pin25Ds_declLines]
      rfl)
    (by
      show (declLines (printDeclText pin25Ds)).foldl (fun b d => match d with
        | .os n => n | _ => b) 0 = 1
      rw [pin25Ds_declLines]
      rfl)
    (by
      intro k hk hne
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
          | exact absurd rfl hne
          | (rw [pin25Ds_rows];
              repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)))
    (by
      rw [pin25Ds_rows]
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      omega)
    (Or.inr (Or.inl rfl))
  exact ⟨M, p, hWF, hout,
    hall 7 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 18 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 19 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 24 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 26 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 27 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 29 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hall 31 (by repeat' (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (by omega),
    hforced⟩

end Gabbro.Core.Goal
