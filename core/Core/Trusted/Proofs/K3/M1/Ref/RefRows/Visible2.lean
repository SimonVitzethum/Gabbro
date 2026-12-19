module

public import Core.Trusted.Proofs.K3.M1.Ref.RefRows.Visible
public import Core.Trusted.Proofs.K3.M1.Model.Premises
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.WellFormed

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefRows

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The remaining visible-row refuters for `M1` (row `18`, row `17`, the secret rows `5`/`12`/`15`,
  confinement and crypto row `23`), each with the refusal ground pinned as in `Visible`: the refused
  text is well formed and carries every other row the goal forces for it.
-/

/-- The header of `v18`: rows `7` and `3` only. -/
def v18D : List DeclLine := [.row 7, .row 3, .row 19]

/-- The minus-row-`18` text: a stop under rows `7` and `3`. -/
def v18 : String := printTextOf v18D [Stmt.stop]

theorem v18D_declPrintable : ∀ d ∈ v18D, DeclPrintable d := by
  intro d hd
  simp only [v18D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact True.intro

theorem v18_ne : v18D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v18_decl_decls : DeclsWellFormed v18 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v18D_declPrintable stop_textOk v18_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v18D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v18D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v18D, List.filterMap_cons, List.filterMap_nil, DeclLine.key]; exact List.nodup_nil)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v18D, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.row.injEq, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] <;>
      first
        | omega
        | exact Iff.rfl
        | (simp only [domain_eq_nat]; omega)
        | (refine ⟨?_, ?_⟩ <;> (repeat intro) <;> omega)
        | (intro w hw
           simp only [List.mem_cons, List.not_mem_nil, or_false, eq_self_iff_true] at hw
           rcases hw with rfl | rfl <;> omega))

theorem v18_wellFormed : WellFormedText v18 := by
  refine wellFormedText_printTextOf v18D_declPrintable stop_textOk v18_ne v18_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v18D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v18_declLines : declLines v18 = v18D :=
  declLines_printTextOf v18D_declPrintable stop_textOk v18_ne

theorem v18_rows : rowsOfText v18 = [7, 3, 19] := by
  simp only [v18, rowsOfText_printTextOf v18D_declPrintable stop_textOk v18_ne] <;>
    simp only [v18D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v18_devices : devicesOfText v18 = [] := by
  simp only [v18, devicesOfText_printTextOf v18D_declPrintable stop_textOk v18_ne] <;>
    simp only [v18D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v18_random : ∀ q, (M1.decl v18).random q = [] := by
  intro q
  show (Decl.ofText v18).random q = []
  simp only [Decl.ofText, v18_declLines, v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_privacy : ∀ q, (M1.decl v18).privacy q = none := by
  intro q
  show (Decl.ofText v18).privacy q = none
  simp only [Decl.ofText, v18_declLines, v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_guess : ∀ q, (M1.decl v18).guess q = none := by
  intro q
  show (Decl.ofText v18).guess q = none
  simp only [Decl.ofText, v18_declLines, v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_label : ∀ q, labelOfText v18 q = 0 := by
  intro q
  simp only [v18, labelOfText_printTextOf v18D_declPrintable stop_textOk v18_ne] <;>
    simp only [v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_clearance : ∀ c, (M1.decl v18).clearance c = 0 := by
  intro c
  show (Decl.ofText v18).clearance c = 0
  simp only [Decl.ofText, v18_declLines, v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_device : ∀ c, (M1.decl v18).device c = false := by
  intro c
  show (Decl.ofText v18).device c = false
  simp only [Decl.ofText, v18_declLines, v18D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v18_outside : ∀ c, (M1.decl v18).outside c = false := by
  intro c
  show (Decl.ofText v18).outside c = false
  simp only [Decl.ofText, v18_declLines, v18D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v18_session : ∀ ch, (M1.decl v18).session ch = none := by
  intro ch
  show (Decl.ofText v18).session ch = none
  simp only [Decl.ofText, v18_declLines, v18D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v18_not_mem_L : v18 ∉ L := by
  apply not_mem_L_of_declLines v18_declLines
  intro q hq
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ p0_declLines, pDet_text.1, pFault_text.1, pShare_text.1,
       pSecret_text.1, pBlind_text.1, pInout_text.1, pMem_text.1, pBig_text.1, pSpawnJoin_text.1,
       pPreempt_text.1, pSessA_text.1, pSessB_text.1, Session2.pSessC_text.1, pEnds_text.1,
       pTerm_text.1, pPriv_text.1, pGuess_text.1, pOut_text.1]
     intro hd
     cases hd)

/-- A text without row `18` is refused, with every other forced row present: `v18` selects rows
    `7` and `3`, is well formed, and triggers nothing. -/
theorem visible_row18_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧ 18 ∉ rowsOfText p ∧
      7 ∈ rowsOfText p ∧
      19 ∈ rowsOfText p ∧
      ((∃ ch q side ts, (M1.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
      ((M1.decl p).faults = none → 3 ∈ rowsOfText p) ∧
      ((∃ q, (M1.decl p).random q ≠ []) → 17 ∈ rowsOfText p) ∧
      ((∃ q a b k, (M1.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
      (((∃ pc r k d pu, (M1.code p).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M1.code p).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M1.code p).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M1.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M1.code p).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) →
        5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
          23 ∈ rowsOfText p) ∧
      (((∃ q, labelOfText p q ≠ 0) ∨
        (∃ c, (M1.decl p).clearance c ≠ 0) ∨
        (∃ c, (M1.decl p).device c = true ∧ (M1.decl p).level (domainsOfText p c) ≠ 0) ∨
        (∃ q, (M1.decl p).random q ≠ []) ∨
        (∃ q a b, (M1.decl p).privacy q = some (a, b)) ∨
        (∃ q a b k, (M1.decl p).guess q = some (a, b, k)) ∨
        (∃ pc k sz lb kd pu ly ex, (M1.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧
          lb ≠ 0) ∨
        (∃ pc k st sz lb kd pu ly ex, (M1.code p).instr pc =
          some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
        (∃ pc k st pg lb pu, (M1.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
        (∃ pc q pl lb ch rel au, (M1.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
        ∃ pc r a b, (M1.code p).instr pc = some (.ctEq r a b)) →
        5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
      (∀ c, (M1.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
      ((devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) →
        13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) := by
  have hacc : M1.accepts v18 = false := m1_accepts_false_of_not_mem v18_not_mem_L
  refine ⟨v18, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v18_wellFormed, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v18_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h <;> omega
  · rw [v18_rows]
    exact List.mem_cons_self
  · rw [v18_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [v18_session ch] at h
    cases h
  · intro _
    rw [v18_rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [v18_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v18_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v18D) v18_devices hpc
       cases hi)
  · rintro (⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ | ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, -⟩ |
      ⟨pc, r, a, b, hpc⟩)
    · rw [v18_label q] at hq
      exact (hq rfl).elim
    · rw [v18_clearance c] at hc
      exact (hc rfl).elim
    · rw [v18_device c] at hdev
      cases hdev
    · rw [v18_random q] at hq
      exact (hq rfl).elim
    · rw [v18_privacy q] at hq
      cases hq
    · rw [v18_guess q] at hq
      cases hq
    · have hi := stopOnly_instr (ds := v18D) v18_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v18D) v18_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v18D) v18_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v18D) v18_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v18D) v18_devices hpc
      cases hi
  · intro c hc
    rw [v18_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v18_devices] at hdev
      exact (hdev rfl).elim
    · rw [v18_outside c] at hc
      cases hc

/-- The header of `v17`: question `0` random, rows `5`, `12`, `15`, `7`, `3`, `18`. -/
def v17D : List DeclLine :=
  [.random 0 [1, 1], .row 5, .row 12, .row 15, .row 7, .row 3, .row 18, .row 19]

/-- The minus-row-`17` text: a stop under a random declaration and rows `5`, `12`, `15`, `7`, `3`, `18`. -/
def v17 : String := printTextOf v17D [Stmt.stop]

theorem v17D_declPrintable : ∀ d ∈ v17D, DeclPrintable d := by
  intro d hd
  simp only [v17D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact True.intro | exact List.cons_ne_nil _ _

theorem v17_ne : v17D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v17_decl_decls : DeclsWellFormed v17 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v17D_declPrintable stop_textOk v17_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v17D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v17D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v17D, List.filterMap_cons, List.filterMap_nil, DeclLine.key];
        exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v17D, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.row.injEq, DeclLine.random.injEq, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil] <;>
      first
        | omega
        | exact Iff.rfl
        | (simp only [domain_eq_nat]; omega)
        | (refine ⟨?_, ?_⟩ <;> (repeat intro) <;> omega)
        | (intro w hw
           simp only [List.mem_cons, List.not_mem_nil, or_false, eq_self_iff_true] at hw
           rcases hw with rfl | rfl <;> omega))

theorem v17_wellFormed : WellFormedText v17 := by
  refine wellFormedText_printTextOf v17D_declPrintable stop_textOk v17_ne v17_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v17D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v17_declLines : declLines v17 = v17D :=
  declLines_printTextOf v17D_declPrintable stop_textOk v17_ne

theorem v17_rows : rowsOfText v17 = [5, 12, 15, 7, 3, 18, 19] := by
  simp only [v17, rowsOfText_printTextOf v17D_declPrintable stop_textOk v17_ne] <;>
    simp only [v17D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v17_devices : devicesOfText v17 = [] := by
  simp only [v17, devicesOfText_printTextOf v17D_declPrintable stop_textOk v17_ne] <;>
    simp only [v17D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v17_random0 : (M1.decl v17).random 0 = [1, 1] := by
  show (Decl.ofText v17).random 0 = [1, 1]
  simp only [Decl.ofText, v17_declLines, v17D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v17_outside : ∀ c, (M1.decl v17).outside c = false := by
  intro c
  show (Decl.ofText v17).outside c = false
  simp only [Decl.ofText, v17_declLines, v17D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v17_session : ∀ ch, (M1.decl v17).session ch = none := by
  intro ch
  show (Decl.ofText v17).session ch = none
  simp only [Decl.ofText, v17_declLines, v17D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v17_not_mem_L : v17 ∉ L := by
  apply not_mem_L_of_declLines v17_declLines
  intro q hq
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ p0_declLines, pDet_text.1, pFault_text.1, pShare_text.1,
       pSecret_text.1, pBlind_text.1, pInout_text.1, pMem_text.1, pBig_text.1, pSpawnJoin_text.1,
       pPreempt_text.1, pSessA_text.1, pSessB_text.1, Session2.pSessC_text.1, pEnds_text.1,
       pTerm_text.1, pPriv_text.1, pGuess_text.1, pOut_text.1]
     intro hd
     cases hd)

/-- A text with a declared random question but without row `17` is refused, with every other
    forced row present: `v17` declares question `0` random and selects rows `5`, `12`, `15`,
    `7`, `3` and `18`. -/
theorem visible_row17_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧ (∃ q, (M1.decl p).random q ≠ []) ∧
      17 ∉ rowsOfText p ∧
      7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
      19 ∈ rowsOfText p ∧
      ((∃ ch q side ts, (M1.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
      ((M1.decl p).faults = none → 3 ∈ rowsOfText p) ∧
      (((∃ pc r k d pu, (M1.code p).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M1.code p).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M1.code p).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M1.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M1.code p).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) →
        5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
          23 ∈ rowsOfText p) ∧
      (((∃ q, labelOfText p q ≠ 0) ∨
        (∃ c, (M1.decl p).clearance c ≠ 0) ∨
        (∃ c, (M1.decl p).device c = true ∧ (M1.decl p).level (domainsOfText p c) ≠ 0) ∨
        (∃ q, (M1.decl p).random q ≠ []) ∨
        (∃ q a b, (M1.decl p).privacy q = some (a, b)) ∨
        (∃ q a b k, (M1.decl p).guess q = some (a, b, k)) ∨
        (∃ pc k sz lb kd pu ly ex, (M1.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧
          lb ≠ 0) ∨
        (∃ pc k st sz lb kd pu ly ex, (M1.code p).instr pc =
          some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
        (∃ pc k st pg lb pu, (M1.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
        (∃ pc q pl lb ch rel au, (M1.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
        ∃ pc r a b, (M1.code p).instr pc = some (.ctEq r a b)) →
        5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
      (∀ c, (M1.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
      ((devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) →
        13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) := by
  have hacc : M1.accepts v17 = false := m1_accepts_false_of_not_mem v17_not_mem_L
  refine ⟨v17, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v17_wellFormed,
    ⟨0, by rw [v17_random0]; exact List.cons_ne_nil _ _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v17_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h <;> omega
  · rw [v17_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  · rw [v17_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · rw [v17_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [v17_session ch] at h
    cases h
  · intro _
    rw [v17_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v17D) v17_devices hpc
       cases hi)
  · intro _
    rw [v17_rows]
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · intro c hc
    rw [v17_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v17_devices] at hdev
      exact (hdev rfl).elim
    · rw [v17_outside c] at hc
      cases hc

end Gabbro.Core.Goal.M1.RefRows
