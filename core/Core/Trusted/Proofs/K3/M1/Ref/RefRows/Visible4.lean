module

public import Core.Trusted.Proofs.K3.M1.Ref.RefRows.Visible
public import Core.Trusted.Proofs.K3.M1.Model.Premises
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.DeclOf
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.WellFormed
public import Core.Trusted.Proofs.K3.M1.Model.TextOf.TextOfLines

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefRows

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The crypto-row refuter for `M1`, with the refusal ground pinned as in `Visible`: a well-formed
  text with a keyed operation but without row `23`, carrying every other forced row, is refused.
-/

/-- The header of `v23`: rows `5`, `10`, `12`, `15`, `7`, `3`, `18` (no crypto row). -/
def v23D : List DeclLine := [.row 5, .row 10, .row 12, .row 15, .row 7, .row 3, .row 18, .row 19]

/-- The body of `v23`: one `mac` step, then stop. -/
def v23S : List Stmt := [.mac (.num 0) (.num 1) (.num 2) 0, .stop]

/-- The minus-row-`23` text: a `mac` under rows `5`, `10`, `12`, `15`, `7`, `3`, `18`. -/
def v23 : String := printTextOf v23D v23S

theorem v23D_declPrintable : ∀ d ∈ v23D, DeclPrintable d := by
  intro d hd
  simp only [v23D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem v23_textOk : ∀ s ∈ v23S, StmtTextOk s := by
  intro s hs
  simp only [v23S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_mac
  · exact stmtTextOk_stop

theorem v23_ne : v23D.length + v23S.length ≠ 0 := by
  simp only [v23D, v23S, List.length_cons, List.length_nil]
  omega

theorem v23_decl_decls : DeclsWellFormed v23 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v23D_declPrintable v23_textOk v23_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v23D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v23D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v23D, List.filterMap_cons, List.filterMap_nil, DeclLine.key]; exact List.nodup_nil)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (v23_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v23D, List.mem_cons, List.mem_singleton,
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

theorem v23_wellFormed : WellFormedText v23 := by
  refine wellFormedText_printTextOf v23D_declPrintable v23_textOk v23_ne v23_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [v23S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v23D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v23_declLines : declLines v23 = v23D :=
  declLines_printTextOf v23D_declPrintable v23_textOk v23_ne

theorem v23_rows : rowsOfText v23 = [5, 10, 12, 15, 7, 3, 18, 19] := by
  simp only [v23, rowsOfText_printTextOf v23D_declPrintable v23_textOk v23_ne] <;>
    simp only [v23D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v23_devices : devicesOfText v23 = [] := by
  simp only [v23, devicesOfText_printTextOf v23D_declPrintable v23_textOk v23_ne] <;>
    simp only [v23D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v23_random : ∀ q, (M1.decl v23).random q = [] := by
  intro q
  show (Decl.ofText v23).random q = []
  simp only [Decl.ofText, v23_declLines, v23D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v23_guess : ∀ q, (M1.decl v23).guess q = none := by
  intro q
  show (Decl.ofText v23).guess q = none
  simp only [Decl.ofText, v23_declLines, v23D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v23_outside : ∀ c, (M1.decl v23).outside c = false := by
  intro c
  show (Decl.ofText v23).outside c = false
  simp only [Decl.ofText, v23_declLines, v23D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

/-- Every instruction of `v23` is its `mac` step or its stop. -/
theorem v23_instr_cases {pc : Nat} {i : Instr}
    (hi : (M1.code v23).instr pc = some i) :
    i = .stop ∨ ∃ r k d pu, i = .mac r k d pu := by
  have hE : M1.elaborate = elaborateText := funext m1_elaborate_pin
  have hi' : (M1.code (printTextOf v23D v23S)).instr pc = some i := hi
  rw [code_eq_elaborate hE v23_devices] at hi'
  obtain ⟨j, s, hj, -, hsj, rfl⟩ := elaborateText_instr_cases v23_textOk v23_ne hi'
  simp only [v23S, List.length_cons, List.length_nil] at hj
  have hj2 : j < 2 := by omega
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · simp only [v23S, List.getElem?_cons_zero, Option.some.injEq] at hsj
    subst hsj
    exact Or.inr ⟨0, 1, 2, 0, rfl⟩
  · simp only [v23S, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsj
    subst hsj
    exact Or.inl rfl

/-- The `mac` step of `v23` stands in its code. -/
theorem v23_mac_instr :
    (M1.code v23).instr (v23D.length + 0) = some (.mac 0 1 2 0) := by
  have hE : M1.elaborate = elaborateText := funext m1_elaborate_pin
  show (M1.code (printTextOf v23D v23S)).instr (v23D.length + 0) = some (.mac 0 1 2 0)
  rw [code_eq_elaborate hE v23_devices]
  exact elaborateText_printTextOf_instr v23_textOk v23_ne (s := .mac (.num 0) (.num 1) (.num 2) 0)
    (by rfl)

theorem v23_session : ∀ ch, (M1.decl v23).session ch = none := by
  intro ch
  show (Decl.ofText v23).session ch = none
  simp only [Decl.ofText, v23_declLines, v23D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v23_not_mem_L : v23 ∉ L := by
  apply not_mem_L_of_declLines v23_declLines
  intro q hq
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    (simp only [p0_declLines, pDet_text.1, pFault_text.1, pShare_text.1,
       pSecret_text.1, pBlind_text.1, pInout_text.1, pMem_text.1, pBig_text.1, pSpawnJoin_text.1,
       pPreempt_text.1, pSessA_text.1, pSessB_text.1, Session2.pSessC_text.1, pEnds_text.1,
       pTerm_text.1, pPriv_text.1, pGuess_text.1, pOut_text.1]
     intro hd
     cases hd)

/-- A text with a keyed operation but without row `23` is refused, with every other forced
    row present: `v23` computes a `mac` and selects rows `5`, `10`, `12`, `15`, `7`, `3`, `18`. -/
theorem visible_crypto23_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧
      ((∃ pc r k d pu, (M1.code p).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M1.code p).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M1.code p).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M1.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M1.code p).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) ∧
      23 ∉ rowsOfText p ∧
      7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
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
        5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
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
  have hacc : M1.accepts v23 = false := m1_accepts_false_of_not_mem v23_not_mem_L
  refine ⟨v23, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v23_wellFormed,
    Or.inl ⟨v23D.length + 0, 0, 1, 2, 0, v23_mac_instr⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v23_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h | h <;> omega
  · rw [v23_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rw [v23_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
  · rw [v23_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [v23_session ch] at h
    cases h
  · intro _
    rw [v23_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · rintro ⟨q, hq⟩
    rw [v23_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v23_guess q] at hq
    cases hq
  · intro _
    rw [v23_rows]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))⟩
  · intro _
    rw [v23_rows]
    refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))⟩
  · intro c hc
    rw [v23_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v23_devices] at hdev
      exact (hdev rfl).elim
    · rw [v23_outside c] at hc
      cases hc

end Gabbro.Core.Goal.M1.RefRows
