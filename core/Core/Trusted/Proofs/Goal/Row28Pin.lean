module

public import Core.Trusted.Proofs.Goal.BlindContract

/- The row-28 pin witness text: the blind-contract text plus a declared row 31 (so every row the
   pin carries is present: 7, 18, 19, 24-27, 29 always and 31 declared), still without row 28. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The blind text with row 31 declared. -/
def blind28Ds : List DeclLine := blindDs ++ [.row 31]

theorem blind28Ds_printable : ∀ d ∈ blind28Ds, DeclPrintable d := by
  intro d hd
  rw [blind28Ds, List.mem_append] at hd
  rcases hd with hd | hd
  · exact blindDs_printable d hd
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    subst hd
    exact True.intro

/-- The row-28 pin text with `os 1` declared (the secret trigger now also forces the blind
    contract, so the pin witness carries it; row 28 stays missing). -/
def blind28DsOs : List DeclLine := blind28Ds ++ [.os 1]

theorem blind28DsOs_printable : ∀ d ∈ blind28DsOs, DeclPrintable d := by
  intro d hd
  rw [blind28DsOs, List.mem_append] at hd
  rcases hd with hd | hd
  · exact blind28Ds_printable d hd
  · simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro

theorem blind28DsOs_declLines : declLines (printDeclText blind28DsOs) =
    [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
      .row 26, .row 27, .label 0 1, .row 31, .os 1] :=
  declLines_printDeclText blind28DsOs_printable

theorem blind28DsOs_mem : ∀ d ∈ blind28DsOs, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨
    d = .row 12 ∨ d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨
    d = .row 26 ∨ d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 := by
  intro d hd
  rw [blind28DsOs, List.mem_append] at hd
  rcases hd with hd | hd
  · rw [blind28Ds, List.mem_append] at hd
    rcases hd with hd | hd
    · simp only [blindDs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · simp only [List.mem_singleton] at hd
      subst hd
      (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))
  · simp only [List.mem_singleton] at hd
    subst hd
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

theorem blind28DsOs_wellFormed : WellFormedText (printDeclText blind28DsOs) := by
  apply printDeclText_wellFormed
  · unfold blind28DsOs blind28Ds blindDs
    exact List.cons_ne_nil _ _
  · exact blind28DsOs_mem
  · show ((blind28Ds ++ [DeclLine.os 1]).filterMap DeclLine.key).Nodup
    simp only [blind28Ds, blindDs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      DeclLine.key, Option.toList_some, List.append_nil, List.nodup_append, List.nodup_cons,
      List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true, List.mem_cons,
      List.mem_singleton, List.disjoint_left]
    refine ⟨True.intro, True.intro, ?_⟩
    rintro a (rfl | ha) b (rfl | hb)
    · intro hcon
      simp only [Prod.mk.injEq] at hcon
      omega
    · exact False.elim hb
    · exact False.elim ha
    · exact False.elim ha

theorem blind28DsOs_rows : rowsOfText (printDeclText blind28DsOs) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29] := by
  show (declLines (printDeclText blind28DsOs)).filterMap (fun d => match d with
    | .row i => some i | .constTime n => some (32 * n + 6) | _ => none) ++ [29] ++
    (if (declLines (printDeclText blind28DsOs)).any (fun d => match d with
      | .device .. => true | .outside .. => true | _ => false) then [30] else []) = _
  rw [blind28DsOs_declLines]
  rfl

/-- Satisfiable: the row-28 pin of `CodeModel.NonVacuousRest` minus `¬M.accepts` — on a model whose
    code reads the clock at address `0`, the text above (declaring rows 3, 5, 7, 12, 15, 18, 19,
    24-27 and 31, question `0` at label `1`) reads the clock without selecting row 28, carries
    every other forced row and `ForcedRowsBut28` whole. Refusal is the concrete model's business. -/
theorem row28Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧
    (∃ pc r, (M.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 M p := by
  set M : CodeModel := {
    elaborate := fun _ => ⟨fun pc => if pc = 0 then some (.clock 0) else none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  set P : String := printDeclText blind28DsOs with hPdef
  have hdl : declLines P =
      [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25,
        .row 26, .row 27, .label 0 1, .row 31, .os 1] :=
    blind28DsOs_declLines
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
  have hcode : (M.code P).instr = fun pc => if pc = 0 then some (.clock 0) else none := by
    show (Gabbro.Core.LibAB.withDevices (M.elaborate P) (deviceBaseOfText P)
      (devicesOfText P)).instr = _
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
    show (declLines P).any (fun d => match d with | .outside c' _ => c' == c | _ => false) =
      false
    rw [hdl]
    rfl
  have h7 : 7 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  have h18 : 18 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))
  have h19 : 19 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))
  have h24 : 24 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))
  have h25 : 25 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))
  have h26 : 26 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))
  have h27 : 27 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))
  have h29 : 29 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))))
  have h31 : 31 ∈ rowsOfText P := by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))))))))))))))))
  have hnot28 : 28 ∉ rowsOfText P := by rw [blind28DsOs_rows]; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]; omega
  have hSess : ((∃ ch q side ts, (M.decl P).session ch = some (q, side, ts)) →
      20 ∈ rowsOfText P) := by
    rintro ⟨ch, q, side, ts, h⟩
    rw [hsession ch] at h
    cases h
  have hFault : ((M.decl P).faults = none → 3 ∈ rowsOfText P) := fun _ => by
    rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inl rfl)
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
      rw [hcode] at hpc <;> by_cases h0 : pc = 0 <;> simp only [h0, ↓reduceIte] at hpc <;> cases hpc
  have hOut : (∀ c, (M.decl P).outside c = true → 32 * c ∈ rowsOfText P) := by
    intro c hc
    rw [houtside c] at hc
    cases hc
  have hDev : ((devicesOfText P ≠ [] ∨ (∃ c, (M.decl P).outside c = true)) →
      13 ∈ rowsOfText P ∧ 21 ∈ rowsOfText P ∧ 22 ∈ rowsOfText P ∧ 30 ∈ rowsOfText P) := by
    intro h
    rcases h with h | ⟨c, hc⟩
    · rw [hdev] at h; exact absurd rfl h
    · rw [houtside c] at hc; cases hc
  refine ⟨M, P, blind28DsOs_wellFormed, ⟨0, 0, by rw [hcode]; exact rfl⟩, hnot28, h7, h18, h19,
    h24, h25, h26, h27, h29, h31,
    ⟨hSess, hFault, hRand, hGuess, hCrypto, fun _ => ⟨by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),
      by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))),       by rw [blind28DsOs_rows]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))))))), hos⟩, hOut, hDev⟩⟩

end Gabbro.Core.Goal
