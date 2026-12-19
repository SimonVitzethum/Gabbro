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
  The secret-row and confinement refuters for `M1`, each with the refusal ground pinned as in
  `Visible`: a well-formed text holding a secret without row `12`, and a text declaring an outside
  party without its confinement row, each refused. The crypto refuter is in `Visible4`.
-/

/-- The header of `v12`: question `0` labelled `1`, rows `5`, `15`, `7`, `3`, `18`. -/
def v12D : List DeclLine := [.label 0 1, .row 5, .row 15, .row 7, .row 3, .row 18, .row 19]

/-- The minus-row-`12` text: a stop under a secret label and rows `5`, `15`, `7`, `3`, `18`. -/
def v12 : String := printTextOf v12D [Stmt.stop]

theorem v12D_declPrintable : ∀ d ∈ v12D, DeclPrintable d := by
  intro d hd
  simp only [v12D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem v12_ne : v12D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v12_decl_decls : DeclsWellFormed v12 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v12D_declPrintable stop_textOk v12_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v12D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v12D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v12D, List.filterMap_cons, List.filterMap_nil, DeclLine.key];
        exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v12D, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.row.injEq, DeclLine.label.injEq, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil] <;>
      first
        | omega
        | exact Iff.rfl
        | (simp only [domain_eq_nat]; omega)
        | (refine ⟨?_, ?_⟩ <;> (repeat intro) <;> omega)
        | (intro w hw
           simp only [List.mem_cons, List.not_mem_nil, or_false, eq_self_iff_true] at hw
           rcases hw with rfl | rfl <;> omega))

theorem v12_wellFormed : WellFormedText v12 := by
  refine wellFormedText_printTextOf v12D_declPrintable stop_textOk v12_ne v12_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v12D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v12_declLines : declLines v12 = v12D :=
  declLines_printTextOf v12D_declPrintable stop_textOk v12_ne

theorem v12_rows : rowsOfText v12 = [5, 15, 7, 3, 18, 19] := by
  simp only [v12, rowsOfText_printTextOf v12D_declPrintable stop_textOk v12_ne] <;>
    simp only [v12D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v12_devices : devicesOfText v12 = [] := by
  simp only [v12, devicesOfText_printTextOf v12D_declPrintable stop_textOk v12_ne] <;>
    simp only [v12D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v12_label0 : labelOfText v12 0 = 1 := by
  simp only [v12, labelOfText_printTextOf v12D_declPrintable stop_textOk v12_ne] <;>
    simp only [v12D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v12_random : ∀ q, (M1.decl v12).random q = [] := by
  intro q
  show (Decl.ofText v12).random q = []
  simp only [Decl.ofText, v12_declLines, v12D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v12_guess : ∀ q, (M1.decl v12).guess q = none := by
  intro q
  show (Decl.ofText v12).guess q = none
  simp only [Decl.ofText, v12_declLines, v12D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v12_outside : ∀ c, (M1.decl v12).outside c = false := by
  intro c
  show (Decl.ofText v12).outside c = false
  simp only [Decl.ofText, v12_declLines, v12D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v12_session : ∀ ch, (M1.decl v12).session ch = none := by
  intro ch
  show (Decl.ofText v12).session ch = none
  simp only [Decl.ofText, v12_declLines, v12D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v12_not_mem_L : v12 ∉ L := by
  apply not_mem_L_of_declLines v12_declLines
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

/-- A text holding a secret without row `12` is refused, with every other forced row present:
    `v12` declares label `1` for question `0` and selects rows `5`, `15`, `7`, `3` and `18`. -/
theorem visible_secret12_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧
      ((∃ q, labelOfText p q ≠ 0) ∨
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
        ∃ pc r a b, (M1.code p).instr pc = some (.ctEq r a b)) ∧
      12 ∉ rowsOfText p ∧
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
        5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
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
        5 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
      (∀ c, (M1.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
      ((devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) →
        13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) := by
  have hacc : M1.accepts v12 = false := m1_accepts_false_of_not_mem v12_not_mem_L
  refine ⟨v12, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v12_wellFormed,
    Or.inl ⟨0, by rw [v12_label0]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v12_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h <;> omega
  · rw [v12_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [v12_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · rw [v12_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [v12_session ch] at h
    cases h
  · intro _
    rw [v12_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))
  · rintro ⟨q, hq⟩
    rw [v12_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v12_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v12D) v12_devices hpc
       cases hi)
  · intro _
    rw [v12_rows]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · intro c hc
    rw [v12_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v12_devices] at hdev
      exact (hdev rfl).elim
    · rw [v12_outside c] at hc
      cases hc

/-- The header of `vc`: context `1` outside with clearance `0`, rows `7`, `3`, `18`, `13`,
    `21`, `22` (no confinement row). -/
def vcD : List DeclLine :=
  [.outside 1 0, .row 7, .row 3, .row 18, .row 13, .row 21, .row 22, .row 19]

/-- The minus-confinement text: a stop under outside party `1` and rows `7`, `3`, `18`, `13`, `21`, `22`. -/
def vc : String := printTextOf vcD [Stmt.stop]

theorem vcD_declPrintable : ∀ d ∈ vcD, DeclPrintable d := by
  intro d hd
  simp only [vcD, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact True.intro

theorem vc_ne : vcD.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem vc_declLines : declLines vc = vcD :=
  declLines_printTextOf vcD_declPrintable stop_textOk vc_ne


theorem vc_decl_decls : DeclsWellFormed vc := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hof : declsOf vc = vcD.map some :=
    declsOf_printTextOf vcD_declPrintable stop_textOk vc_ne
  refine ⟨
    (fun d hd => by
      rw [hof] at hd
      obtain ⟨d', -, rfl⟩ := List.mem_map.mp hd
      rfl),
    ?_, ?_, ?_, ?_, ?_, ?_,
    (fun k hk => by
      rw [hof] at hk
      obtain ⟨d', hd', hdd⟩ := List.mem_map.mp hk
      rw [Option.some.injEq] at hdd
      subst hdd
      simp only [vcD, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, DeclLine.outside.injEq] at hd'
      obtain ⟨h1, -⟩ := hd'
      omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_,
    (fun i hi => by
      rw [hof] at hi
      obtain ⟨d', hd', hdd⟩ := List.mem_map.mp hi
      rw [Option.some.injEq] at hdd
      subst hdd
      simp only [vcD, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, DeclLine.row.injEq] at hd'
      rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩),
    ?_,
    (fun i j hi hj => by
      rw [hof] at hi hj
      obtain ⟨d₁, hd₁, hdd₁⟩ := List.mem_map.mp hi
      obtain ⟨d₂, hd₂, hdd₂⟩ := List.mem_map.mp hj
      rw [Option.some.injEq] at hdd₁ hdd₂
      subst hdd₁
      subst hdd₂
      simp only [vcD, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
        reduceCtorEq, false_or, DeclLine.row.injEq] at hd₁ hd₂
      rcases hd₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hd₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_,
    (by
      simp only [vc_declLines, vcD, List.filterMap_cons, List.filterMap_nil, DeclLine.key]
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩),
    ?_, ?_, ?_,
    (fun line hl => by
      simp only [vc] at hl
      rw [splitLines_printTextOf stop_textOk vc_ne, dropWhile_printTextOf_lines stop_textOk] at hl
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
      exact Or.inl (Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs))) ⟩ <;>
    ((repeat intro) <;> simp_all only [hof, vcD, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.row.injEq, DeclLine.outside.injEq, List.length_cons, List.length_nil,
      List.sum_cons, List.sum_nil, List.mem_map, Option.some.injEq, exists_eq_left,
      exists_eq_right] <;>
      first
        | omega
        | exact Iff.rfl
        | (simp only [domain_eq_nat]; omega)
        | (refine ⟨?_, ?_⟩ <;> (repeat intro) <;> omega)
        | (intro w hw
           simp only [List.mem_cons, List.not_mem_nil, or_false, eq_self_iff_true] at hw
           rcases hw with rfl | rfl <;> omega))

theorem vc_wellFormed : WellFormedText vc := by
  refine wellFormedText_printTextOf vcD_declPrintable stop_textOk vc_ne vc_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [vcD, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem vc_rows : rowsOfText vc = [7, 3, 18, 13, 21, 22, 19] := by
  simp only [vc, rowsOfText_printTextOf vcD_declPrintable stop_textOk vc_ne] <;>
    simp only [vcD, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem vc_devices : devicesOfText vc = [] := by
  simp only [vc, devicesOfText_printTextOf vcD_declPrintable stop_textOk vc_ne] <;>
    simp only [vcD, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem vc_clearance : ∀ c, (M1.decl vc).clearance c = 0 := by
  intro c
  show (Decl.ofText vc).clearance c = 0
  simp only [Decl.ofText, vc_declLines, vcD, List.foldl_cons, List.foldl_nil]
  split <;> rfl

theorem vc_label : ∀ q, labelOfText vc q = 0 := by
  intro q
  simp only [vc, labelOfText_printTextOf vcD_declPrintable stop_textOk vc_ne] <;>
    simp only [vcD, List.foldl_cons, List.foldl_nil] <;> rfl

theorem vc_random : ∀ q, (M1.decl vc).random q = [] := by
  intro q
  show (Decl.ofText vc).random q = []
  simp only [Decl.ofText, vc_declLines, vcD, List.foldl_cons, List.foldl_nil] <;> rfl

theorem vc_privacy : ∀ q, (M1.decl vc).privacy q = none := by
  intro q
  show (Decl.ofText vc).privacy q = none
  simp only [Decl.ofText, vc_declLines, vcD, List.foldl_cons, List.foldl_nil] <;> rfl

theorem vc_guess : ∀ q, (M1.decl vc).guess q = none := by
  intro q
  show (Decl.ofText vc).guess q = none
  simp only [Decl.ofText, vc_declLines, vcD, List.foldl_cons, List.foldl_nil] <;> rfl

theorem vc_device : ∀ c, (M1.decl vc).device c = false := by
  intro c
  show (Decl.ofText vc).device c = false
  simp only [Decl.ofText, vc_declLines, vcD, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem vc_outside1 : (M1.decl vc).outside 1 = true := by
  show (Decl.ofText vc).outside 1 = true
  simp only [Decl.ofText, vc_declLines, vcD, List.any_cons, List.any_nil, Bool.false_or,
    Bool.true_or] <;> rfl

theorem vc_session : ∀ ch, (M1.decl vc).session ch = none := by
  intro ch
  show (Decl.ofText vc).session ch = none
  simp only [Decl.ofText, vc_declLines, vcD, List.foldl_cons, List.foldl_nil] <;> rfl

theorem vc_outside_eq {c : Ctx} (hc : (M1.decl vc).outside c = true) : c = 1 := by
  have hc' : (Decl.ofText vc).outside c = true := hc
  simp only [Decl.ofText, vc_declLines, vcD, List.any_cons, List.any_nil, Bool.false_or,
    Bool.or_false, beq_iff_eq] at hc'
  exact hc'.symm

theorem vc_not_mem_L : vc ∉ L := by
  apply not_mem_L_of_declLines vc_declLines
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

/-- A text declaring an outside party without its confinement row is refused, with every other
    forced row present: `vc` declares outside party `1` (clearance `0`) and selects rows `7`,
    `3`, `18`, `13`, `21` and `22`. -/
theorem visible_confinement_refuted :
    ∃ p c, ¬ M1.accepts p ∧ WellFormedText p ∧ (M1.decl p).outside c = true ∧
      32 * c ∉ rowsOfText p ∧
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
      ((devicesOfText p ≠ [] ∨ (∃ c, (M1.decl p).outside c = true)) →
        13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) ∧
      (∀ c', (M1.decl p).outside c' = true → c' ≠ c → 32 * c' ∈ rowsOfText p) := by
  have hacc : M1.accepts vc = false := m1_accepts_false_of_not_mem vc_not_mem_L
  refine ⟨vc, 1, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], vc_wellFormed,
    vc_outside1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (32 : Nat) ∉ rowsOfText vc
    rw [vc_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h | h | h <;> omega
  · rw [vc_rows]
    exact List.mem_cons_self
  · rw [vc_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [vc_rows]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  · rintro ⟨ch, q, side, ts, h⟩
    rw [vc_session ch] at h
    cases h
  · intro _
    rw [vc_rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [vc_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [vc_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := vcD) vc_devices hpc
       cases hi)
  · rintro (⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ | ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, -⟩ |
      ⟨pc, r, a, b, hpc⟩)
    · rw [vc_label q] at hq
      exact (hq rfl).elim
    · rw [vc_clearance c] at hc
      exact (hc rfl).elim
    · rw [vc_device c] at hdev
      cases hdev
    · rw [vc_random q] at hq
      exact (hq rfl).elim
    · rw [vc_privacy q] at hq
      cases hq
    · rw [vc_guess q] at hq
      cases hq
    · have hi := stopOnly_instr (ds := vcD) vc_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := vcD) vc_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := vcD) vc_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := vcD) vc_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := vcD) vc_devices hpc
      cases hi
  · intro _
    rw [vc_rows]
    refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)), List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))⟩
  · intro c' hc' hne
    exact absurd (vc_outside_eq hc') hne

end Gabbro.Core.Goal.M1.RefRows
