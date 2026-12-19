module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Main
public import Core.Trusted.Proofs.K3.M1.Model.Premises
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.R433
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
public import Core.Trusted.Proofs.K3.M1.Model.TextOf.TextOfLines
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.WellFormed

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefRows

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The visible-row conjuncts of `GabbroGoal` are not vacuous for the test model `M1`, each with the
  refusal ground pinned: the refused text is well formed and carries every other row the goal forces
  for it, so only the one missing row can be the ground. Texts without row `7`, row `18` or (with a
  declared random question) row `17` are refused; a hardware choice without row `17` breaks a
  probabilistic leg of a text declaring random weights (the `NV:292` kind-`0` refuter over B, whose
  loop answers are drawn only where the source is fresh). The secret, confinement and crypto rows
  follow in `Visible2`.
-/

theorem domain_eq_nat : Domain = Nat := rfl

theorem ctx_eq_nat : Ctx = Nat := rfl

/-- A stop-only printed text is text-ok at its one body line. -/
theorem stop_textOk : ∀ s ∈ [Stmt.stop], StmtTextOk s := by
  intro s hs
  simp only [List.mem_singleton] at hs
  subst hs
  exact stmtTextOk_stop

/-- A printed text with a stop body is nonempty. -/
theorem stop_ne {ds : List DeclLine} : ds.length + [Stmt.stop].length ≠ 0 := by
  simp only [List.length_cons, List.length_nil]
  omega

/-- No instruction of a stop-only printed text but `.stop` stands in its code under `M1`. -/
theorem stopOnly_instr {ds : List DeclLine}
    (hdev : devicesOfText (printTextOf ds [Stmt.stop]) = [])
    {pc : Nat} {i : Instr}
    (hi : (M1.code (printTextOf ds [Stmt.stop])).instr pc = some i) : i = .stop := by
  have hE : M1.elaborate = elaborateText := funext m1_elaborate_pin
  rw [code_eq_elaborate hE hdev] at hi
  obtain ⟨j, s, hj, -, hsj, rfl⟩ := elaborateText_instr_cases stop_textOk stop_ne hi
  have hj0 : j = 0 := by
    simp only [List.length_cons, List.length_nil] at hj
    omega
  subst hj0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hsj
  subst hsj
  rfl

/-- A text whose declaration lines are `ds` is refused by `M1` when no header of `L` is `ds`. -/
theorem not_mem_L_of_declLines {p : String} {ds : List DeclLine}
    (hp : declLines p = ds) (hne : ∀ q ∈ L, declLines q ≠ ds) : p ∉ L := by
  intro h
  exact hne p h hp

/-- The header of `v7`: rows `3` and `18` only. -/
def v7D : List DeclLine := [.row 3, .row 18]

/-- The minus-row-`7` text: a stop under rows `3` and `18`. -/
def v7 : String := printTextOf v7D [Stmt.stop]

theorem v7D_declPrintable : ∀ d ∈ v7D, DeclPrintable d := by
  intro d hd
  simp only [v7D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem v7_ne : v7D.length + [Stmt.stop].length ≠ 0 := stop_ne

theorem v7_decl_decls : DeclsWellFormed v7 := by
  have h512 : 512 ≤ 2 ^ 64 := by
    have h9 : (2 : Nat) ^ 9 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine declsWellFormed_printTextOf v7D_declPrintable stop_textOk v7_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun i hi => by
      simp only [v7D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi
      rcases hi with rfl | rfl <;>
        exact ⟨lt_of_lt_of_le (by omega) h512, by decide, fun h => absurd h (by decide),
          by decide⟩)
    ?_
    (fun i j hi hj => by
      simp only [v7D, List.mem_cons, List.not_mem_nil, or_false, DeclLine.row.injEq, reduceCtorEq, false_or] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        exact ⟨fun _ _ => by decide, fun _ _ => by decide⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp only [v7D, List.filterMap_cons, List.filterMap_nil, DeclLine.key]; exact List.nodup_nil)
    ?_ ?_ ?_
    (fun s hs => Gabbro.Core.Goal.M1.RefAB.declareLine_printStmt (stop_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [v7D, List.mem_cons, List.mem_singleton,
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

theorem v7_wellFormed : WellFormedText v7 := by
  refine wellFormedText_printTextOf v7D_declPrintable stop_textOk v7_ne v7_decl_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, h⟩ := ht
    simp only [List.mem_singleton] at hs
    subst hs
    rcases h with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [v7D, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hl

theorem v7_declLines : declLines v7 = v7D :=
  declLines_printTextOf v7D_declPrintable stop_textOk v7_ne

theorem v7_rows : rowsOfText v7 = [3, 18] := by
  simp only [v7, rowsOfText_printTextOf v7D_declPrintable stop_textOk v7_ne] <;>
    simp only [v7D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v7_devices : devicesOfText v7 = [] := by
  simp only [v7, devicesOfText_printTextOf v7D_declPrintable stop_textOk v7_ne] <;>
    simp only [v7D, List.filterMap_cons, List.filterMap_nil] <;> rfl

theorem v7_random : ∀ q, (M1.decl v7).random q = [] := by
  intro q
  show (Decl.ofText v7).random q = []
  simp only [Decl.ofText, v7_declLines, v7D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v7_privacy : ∀ q, (M1.decl v7).privacy q = none := by
  intro q
  show (Decl.ofText v7).privacy q = none
  simp only [Decl.ofText, v7_declLines, v7D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v7_guess : ∀ q, (M1.decl v7).guess q = none := by
  intro q
  show (Decl.ofText v7).guess q = none
  simp only [Decl.ofText, v7_declLines, v7D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v7_label : ∀ q, labelOfText v7 q = 0 := by
  intro q
  simp only [v7, labelOfText_printTextOf v7D_declPrintable stop_textOk v7_ne] <;>
    simp only [v7D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v7_clearance : ∀ c, (M1.decl v7).clearance c = 0 := by
  intro c
  show (Decl.ofText v7).clearance c = 0
  simp only [Decl.ofText, v7_declLines, v7D, List.foldl_cons, List.foldl_nil] <;> rfl

theorem v7_device : ∀ c, (M1.decl v7).device c = false := by
  intro c
  show (Decl.ofText v7).device c = false
  simp only [Decl.ofText, v7_declLines, v7D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v7_outside : ∀ c, (M1.decl v7).outside c = false := by
  intro c
  show (Decl.ofText v7).outside c = false
  simp only [Decl.ofText, v7_declLines, v7D, List.any_cons, List.any_nil, Bool.false_or] <;> rfl

theorem v7_not_mem_L : v7 ∉ L := by
  apply not_mem_L_of_declLines v7_declLines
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

/-- A text without row `7` is refused, with every other forced row present: `v7` selects rows
    `3` and `18`, is well formed, and triggers nothing (a stop body, no secret source). -/
theorem visible_row7_refuted :
    ∃ p, ¬ M1.accepts p ∧ WellFormedText p ∧ 7 ∉ rowsOfText p ∧
      18 ∈ rowsOfText p ∧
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
  have hacc : M1.accepts v7 = false := m1_accepts_false_of_not_mem v7_not_mem_L
  refine ⟨v7, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], v7_wellFormed, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [v7_rows]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> omega
  · rw [v7_rows]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro _
    rw [v7_rows]
    exact List.mem_cons_self
  · rintro ⟨q, hq⟩
    rw [v7_random q] at hq
    exact (hq rfl).elim
  · rintro ⟨q, a, b, k, hq⟩
    rw [v7_guess q] at hq
    cases hq
  · rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      (have hi := stopOnly_instr (ds := v7D) v7_devices hpc
       cases hi)
  · rintro (⟨q, hq⟩ | ⟨c, hc⟩ | ⟨c, hdev, -⟩ | ⟨q, hq⟩ | ⟨q, a, b, hq⟩ | ⟨q, a, b, k, hq⟩ |
      ⟨pc, k, sz, lb, kd, pu, ly, ex, hpc, -⟩ | ⟨pc, k, st, sz, lb, kd, pu, ly, ex, hpc, -⟩ |
      ⟨pc, k, st, pg, lb, pu, hpc, -⟩ | ⟨pc, q, pl, lb, ch, rel, au, hpc, -⟩ |
      ⟨pc, r, a, b, hpc⟩)
    · rw [v7_label q] at hq
      exact (hq rfl).elim
    · rw [v7_clearance c] at hc
      exact (hc rfl).elim
    · rw [v7_device c] at hdev
      cases hdev
    · rw [v7_random q] at hq
      exact (hq rfl).elim
    · rw [v7_privacy q] at hq
      cases hq
    · rw [v7_guess q] at hq
      cases hq
    · have hi := stopOnly_instr (ds := v7D) v7_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v7D) v7_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v7D) v7_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v7D) v7_devices hpc
      cases hi
    · have hi := stopOnly_instr (ds := v7D) v7_devices hpc
      cases hi
  · intro c hc
    rw [v7_outside c] at hc
    cases hc
  · rintro (hdev | ⟨c, hc⟩)
    · rw [v7_devices] at hdev
      exact (hdev rfl).elim
    · rw [v7_outside c] at hc
      cases hc

/-- A text without row `19` is refused: the empty-header refuter `r277` selects no row. -/
theorem visible_row19_refuted :
    ∃ p, ¬ M1.accepts p ∧ 19 ∉ rowsOfText p := by
  have hacc : M1.accepts r277 = false := m1_premises_erfuellbar.2.2.1
  have hrows : rowsOfText r277 = [] := by
    show rowsOfText (printTextOf [] r277S) = []
    rw [rowsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  exact ⟨r277, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    by rw [hrows]; exact List.not_mem_nil⟩

/-- A text declaring a session on channel `0` and selecting no row: it is outside `L`
    by its header alone. -/
def rSess20 : String := printTextOf [.session 0 0 false [(0, false, 0, 0)]] [p0Send]

theorem rSess20_declPrintable :
    ∀ d ∈ ([.session 0 0 false [(0, false, 0, 0)]] : List DeclLine), DeclPrintable d := by
  intro d hd
  simp only [List.mem_singleton] at hd
  rw [hd]
  exact True.intro

theorem rSess20_textOk : ∀ s ∈ ([p0Send] : List Stmt), StmtTextOk s := by
  intro s hs
  simp only [List.mem_singleton] at hs
  rw [hs]
  exact stmtTextOk_p0Send

theorem rSess20_ne : ([.session 0 0 false [(0, false, 0, 0)]] : List DeclLine).length +
    ([p0Send] : List Stmt).length ≠ 0 := by
  simp only [List.length_cons, List.length_nil]; omega

theorem declLines_rSess20 :
    declLines rSess20 = [.session 0 0 false [(0, false, 0, 0)]] :=
  declLines_printTextOf rSess20_declPrintable rSess20_textOk rSess20_ne

/-- A text declaring a session but without row `20` is refused. -/
theorem visible_row20_refuted :
    ∃ p, ¬ M1.accepts p ∧ (∃ ch q side ts, (M1.decl p).session ch = some (q, side, ts)) ∧
      20 ∉ rowsOfText p := by
  have hnotmem : rSess20 ∉ L := by
    intro h
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have hd := congrArg declLines h; rw [declLines_rSess20, p0_declLines] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pDet_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pFault_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pShare_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pSecret_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pBlind_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pInout_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pMem_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pBig_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pSpawnJoin_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pPreempt_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pSessA_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pSessB_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, Session2.pSessC_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pEnds_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pTerm_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pPriv_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pGuess_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [declLines_rSess20, pOut_text.1] at hd; cases hd
  have hacc : M1.accepts rSess20 = false := m1_accepts_false_of_not_mem hnotmem
  have hsess : (M1.decl rSess20).session 0 = some (0, false, [(0, false, 0, 0)]) := by
    show (Decl.ofText (printTextOf [.session 0 0 false [(0, false, 0, 0)]] [p0Send])).session 0 =
      some (0, false, [(0, false, 0, 0)])
    simp only [decl_session_printTextOf rSess20_declPrintable rSess20_textOk rSess20_ne]
    rfl
  have h20 : 20 ∉ rowsOfText rSess20 := by
    show 20 ∉ rowsOfText (printTextOf [.session 0 0 false [(0, false, 0, 0)]] [p0Send])
    rw [rowsOfText_printTextOf rSess20_declPrintable rSess20_textOk rSess20_ne]
    simp only [List.filterMap_cons, List.filterMap_nil]
    exact List.not_mem_nil
  exact ⟨rSess20, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    ⟨0, 0, false, [(0, false, 0, 0)], hsess⟩, h20⟩

/-- A hardware choice without row `17` breaks a probabilistic leg: the `NV:292`
    kind-`0` refuter over B, at hardware whose `freshRandom` field is unset. -/
theorem visible_prob_refuted :
    ∃ p h, h.freshRandom = false ∧ (∃ q, (M1.decl p).random q ≠ []) ∧
      ¬ ProbGuaranteesB (M1.execsB p h) (M1.decl p) h.outsideTouches h.wall h.isolated
        h.freshRandom 0 (M1.initDom p) := by
  have hacc : M1.accepts r290e = false := m1_premises_erfuellbar.2.2.2.2.2.1
  obtain ⟨p, h, -, -, -, -, -, hfresh, hrand, hnot⟩ :=
    k3m1_nv292_k0 (M := M1) (funext m1_elaborate_pin) hacc
  exact ⟨p, h, hfresh, ⟨0, by rw [hrand]; exact List.cons_ne_nil _ _⟩, hnot⟩

end Gabbro.Core.Goal.M1.RefRows
