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
  The row `19` and row `20` refuters for `M1`, with the refusal ground pinned as in `Visible`:
  well-formed texts carrying every other forced row, refused only for the missing target row.
-/

/-- The header of `v19`: rows `7` and `3` only. -/
def v19D : List DeclLine := [.os 1, .row 7, .row 3, .row 18]

/-- The minus-row-`18` text: a stop under rows `7` and `3`. -/
def v19 : String := printTextOf v19D [Stmt.stop]

theorem v19D_declPrintable : ∀ d ∈ v19D, DeclPrintable d := by
  intro d hd
  simp only [v19D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> exact True.intro

theorem v19_ne : v19D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v19_decl_decls : DeclsWellFormed v19 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v19D_declPrintable stop_textOk v19_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v19D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (Nat.zero_lt_succ _) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v19D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v19D, List.filterMap_cons, List.filterMap_nil, DeclLine.key]; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v19D, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.row.injEq, List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] <;>
      first
        | omega
        | exact Iff.rfl
        | (simp only [domain_eq_nat]; omega)
        | (refine ⟨?_, ?_⟩ <;> (repeat intro) <;> omega)
        | (simp only [DeclLine.os.injEq] at *; omega)
        | (exfalso
           simp_all only [hof, v19D, List.mem_cons, List.mem_singleton,
             List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
             and_false, false_and, reduceCtorEq, eq_self_iff_true,
             DeclLine.row.injEq, DeclLine.outside.injEq, DeclLine.session.injEq, DeclLine.os.injEq,
             List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, List.mem_map,
             Option.some.injEq, exists_eq_left, exists_eq_right])
        | (intro w hw
           simp only [List.mem_cons, List.not_mem_nil, or_false, eq_self_iff_true] at hw
           rcases hw with rfl | rfl <;> omega))

theorem v19_wellFormed : WellFormedText v19 := by
  refine wellFormedText_printTextOf v19D_declPrintable stop_textOk v19_ne v19_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v19D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v19_declLines : declLines v19 = v19D :=
  declLines_printTextOf v19D_declPrintable stop_textOk v19_ne

theorem v19_rows : rowsOfText v19 = [7, 3, 18] := by
  simp only [v19, rowsOfText_printTextOf v19D_declPrintable stop_textOk v19_ne] <;>
    simp only [v19D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v19_devices : devicesOfText v19 = [] := by
  simp only [v19, devicesOfText_printTextOf v19D_declPrintable stop_textOk v19_ne] <;>
    simp only [v19D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v19_random : ∀ q, (M1.decl v19).random q = [] := by
  intro q
  show (Decl.ofText v19).random q = []
  simp only [Decl.ofText, v19_declLines, v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_privacy : ∀ q, (M1.decl v19).privacy q = none := by
  intro q
  show (Decl.ofText v19).privacy q = none
  simp only [Decl.ofText, v19_declLines, v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_guess : ∀ q, (M1.decl v19).guess q = none := by
  intro q
  show (Decl.ofText v19).guess q = none
  simp only [Decl.ofText, v19_declLines, v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_label : ∀ q, labelOfText v19 q = 0 := by
  intro q
  simp only [v19, labelOfText_printTextOf v19D_declPrintable stop_textOk v19_ne] <;>
    simp only [v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_clearance : ∀ c, (M1.decl v19).clearance c = 0 := by
  intro c
  show (Decl.ofText v19).clearance c = 0
  simp only [Decl.ofText, v19_declLines, v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_device : ∀ c, (M1.decl v19).device c = false := by
  intro c
  show (Decl.ofText v19).device c = false
  simp only [Decl.ofText, v19_declLines, v19D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v19_outside : ∀ c, (M1.decl v19).outside c = false := by
  intro c
  show (Decl.ofText v19).outside c = false
  simp only [Decl.ofText, v19_declLines, v19D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v19_session : ∀ ch, (M1.decl v19).session ch = none := by
  intro ch
  show (Decl.ofText v19).session ch = none
  simp only [Decl.ofText, v19_declLines, v19D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v19_not_mem_L : v19 ∉ L := by
  apply not_mem_L_of_declLines v19_declLines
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

/-- A text without row `19` is refused, with every other forced row present: `v19` selects rows
    `7`, `3` and `18`, is well formed, and triggers nothing. -/
theorem visible_row19_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧ 19 ∉ rowsOfText p ∧
      7 ∈ rowsOfText p ∧
      18 ∈ rowsOfText p ∧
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
  have hacc : M1.accepts v19 = false := m1_accepts_false_of_not_mem v19_not_mem_L
  refine ⟨v19, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v19_wellFormed, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v19_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> omega
  · rw [v19_rows]
    exact List.mem_cons_self
  · rw [v19_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [v19_session ch] at h
    cases h
  · intro _
    rw [v19_rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [v19_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v19_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v19D) v19_devices hpc
       cases hi)
  · rintro (⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ | ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, -⟩ |
      ⟨pc, r, a, b, hpc⟩)
    · rw [v19_label q] at hq
      exact (hq rfl).elim
    · rw [v19_clearance c] at hc
      exact (hc rfl).elim
    · rw [v19_device c] at hdev
      cases hdev
    · rw [v19_random q] at hq
      exact (hq rfl).elim
    · rw [v19_privacy q] at hq
      cases hq
    · rw [v19_guess q] at hq
      cases hq
    · have hi := stopOnly_instr (ds := v19D) v19_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v19D) v19_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v19D) v19_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v19D) v19_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v19D) v19_devices hpc
      cases hi
  · intro c hc
    rw [v19_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v19_devices] at hdev
      exact (hdev rfl).elim
    · rw [v19_outside c] at hc
      cases hc


/-- The header of `v20`: rows `7` and `3` only. -/
def v20D : List DeclLine := [.session 0 0 false [(0, false, 0, 0)], .row 7, .row 3, .row 18, .row 19]

/-- The minus-row-`18` text: a stop under rows `7` and `3`. -/
def v20 : String := printTextOf v20D [Stmt.stop]

theorem v20D_declPrintable : ∀ d ∈ v20D, DeclPrintable d := by
  intro d hd
  simp only [v20D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem v20_ne : v20D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v20_decl_decls : DeclsWellFormed v20 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v20D_declPrintable stop_textOk v20_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v20D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (Nat.zero_lt_succ _) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v20D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun ch q side ts hts => by
      simp only [v20D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, DeclLine.session.injEq] at hts
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hts
      exact ⟨lt_of_lt_of_le (Nat.zero_lt_succ _) h512, lt_of_lt_of_le (Nat.zero_lt_succ _) h512, fun t ht => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht
        subst ht
        exact ⟨lt_of_lt_of_le (Nat.zero_lt_succ _) h512, lt_of_lt_of_le (Nat.zero_lt_succ _) h512, lt_of_lt_of_le (Nat.zero_lt_succ _) h512⟩⟩) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v20D, List.filterMap_cons, List.filterMap_nil, DeclLine.key]; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v20D, List.mem_cons, List.mem_singleton,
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

theorem v20_wellFormed : WellFormedText v20 := by
  refine wellFormedText_printTextOf v20D_declPrintable stop_textOk v20_ne v20_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v20D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v20_declLines : declLines v20 = v20D :=
  declLines_printTextOf v20D_declPrintable stop_textOk v20_ne

theorem v20_rows : rowsOfText v20 = [7, 3, 18, 19] := by
  simp only [v20, rowsOfText_printTextOf v20D_declPrintable stop_textOk v20_ne] <;>
    simp only [v20D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v20_devices : devicesOfText v20 = [] := by
  simp only [v20, devicesOfText_printTextOf v20D_declPrintable stop_textOk v20_ne] <;>
    simp only [v20D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v20_random : ∀ q, (M1.decl v20).random q = [] := by
  intro q
  show (Decl.ofText v20).random q = []
  simp only [Decl.ofText, v20_declLines, v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_privacy : ∀ q, (M1.decl v20).privacy q = none := by
  intro q
  show (Decl.ofText v20).privacy q = none
  simp only [Decl.ofText, v20_declLines, v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_guess : ∀ q, (M1.decl v20).guess q = none := by
  intro q
  show (Decl.ofText v20).guess q = none
  simp only [Decl.ofText, v20_declLines, v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_label : ∀ q, labelOfText v20 q = 0 := by
  intro q
  simp only [v20, labelOfText_printTextOf v20D_declPrintable stop_textOk v20_ne] <;>
    simp only [v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_clearance : ∀ c, (M1.decl v20).clearance c = 0 := by
  intro c
  show (Decl.ofText v20).clearance c = 0
  simp only [Decl.ofText, v20_declLines, v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_device : ∀ c, (M1.decl v20).device c = false := by
  intro c
  show (Decl.ofText v20).device c = false
  simp only [Decl.ofText, v20_declLines, v20D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v20_outside : ∀ c, (M1.decl v20).outside c = false := by
  intro c
  show (Decl.ofText v20).outside c = false
  simp only [Decl.ofText, v20_declLines, v20D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v20_session0 : (M1.decl v20).session 0 = some (0, false, [(0, false, 0, 0)]) := by
  show (Decl.ofText v20).session 0 = some (0, false, [(0, false, 0, 0)])
  simp only [Decl.ofText, v20_declLines, v20D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v20_not_mem_L : v20 ∉ L := by
  apply not_mem_L_of_declLines v20_declLines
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

/-- A text declaring a session without row `20` is refused, with every other forced row present:
    `v20` declares a session on channel `0` and selects rows `7`, `3`, `18` and `19`. -/
theorem visible_row20_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧
      (∃ ch q side ts, (M1.decl p).session ch = some (q, side, ts)) ∧
      20 ∉ rowsOfText p ∧
      7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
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
  have hacc : M1.accepts v20 = false := m1_accepts_false_of_not_mem v20_not_mem_L
  refine ⟨v20, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v20_wellFormed,
    ⟨0, 0, false, [(0, false, 0, 0)], v20_session0⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v20_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> omega
  · rw [v20_rows]
    exact List.mem_cons_self
  · rw [v20_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  · rw [v20_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  · intro _
    rw [v20_rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [v20_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v20_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v20D) v20_devices hpc
       cases hi)
  · rintro (⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ | ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, -⟩ |
      ⟨pc, r, a, b, hpc⟩)
    · rw [v20_label q] at hq
      exact (hq rfl).elim
    · rw [v20_clearance c] at hc
      exact (hc rfl).elim
    · rw [v20_device c] at hdev
      cases hdev
    · rw [v20_random q] at hq
      exact (hq rfl).elim
    · rw [v20_privacy q] at hq
      cases hq
    · rw [v20_guess q] at hq
      cases hq
    · have hi := stopOnly_instr (ds := v20D) v20_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v20D) v20_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v20D) v20_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v20D) v20_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v20D) v20_devices hpc
      cases hi
  · intro c hc
    rw [v20_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v20_devices] at hdev
      exact (hdev rfl).elim
    · rw [v20_outside c] at hc
      cases hc


end Gabbro.Core.Goal.M1.RefRows
