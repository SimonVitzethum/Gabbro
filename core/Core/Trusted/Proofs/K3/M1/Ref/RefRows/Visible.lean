module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Main
public import Core.Trusted.Proofs.K3.M1.Model.Premises
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.R433

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefRows

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The visible-row conjuncts of `GabbroGoal` are not vacuous for the test model `M1`: a
  text without row `7` is refused, a text with a declared random question but without
  row `17` is refused, and a hardware choice without row `17` breaks a probabilistic
  leg of a text declaring random weights (the `NV:292` kind-`0` refuter over B, whose
  loop answers are drawn only where the source is fresh).
-/

/-- A text without row `7` is refused: the empty-header refuter `r277` selects no row. -/
theorem visible_row7_refuted :
    ∃ p, ¬ M1.accepts p ∧ 7 ∉ rowsOfText p := by
  have hacc : M1.accepts r277 = false := m1_premises_erfuellbar.2.2.1
  have hrows : rowsOfText r277 = [] := by
    show rowsOfText (printTextOf [] r277S) = []
    rw [rowsOfText_printTextOf r277_declPrintable r277_textOk r277_ne]
    rfl
  exact ⟨r277, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    by rw [hrows]; exact List.not_mem_nil⟩

/-- A text with a declared random question but without row `17` is refused: `r433`
    declares question `0` random, selects rows `7` and `3` only, and is refused. -/
theorem visible_row17_refuted :
    ∃ p, ¬ M1.accepts p ∧ (∃ q, (M1.decl p).random q ≠ []) ∧ 17 ∉ rowsOfText p := by
  have hnotmem : r433 ∉ L := by
    intro h
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have hd := congrArg declLines h; rw [r433_text.1, p0_declLines] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pDet_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pFault_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pShare_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pSecret_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pBlind_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pInout_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pMem_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pBig_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pSpawnJoin_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pPreempt_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pSessA_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pSessB_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, Session2.pSessC_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pEnds_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pTerm_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pPriv_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pGuess_text.1] at hd; cases hd
    · have hd := congrArg declLines h; rw [r433_text.1, pOut_text.1] at hd; cases hd
  have hacc : M1.accepts r433 = false := m1_accepts_false_of_not_mem hnotmem
  have hrand : (M1.decl r433).random 0 = [1, 1] := by
    show (Decl.ofText (printTextOf r433D r433S)).random 0 = [1, 1]
    rw [decl_random_printTextOf r433_declPrintable r433_textOk r433_ne]
    simp only [r433D, List.foldl_cons, List.foldl_nil]
    rfl
  have h17 : 17 ∉ rowsOfText r433 := by
    rw [r433_text.2.1]
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> omega
  exact ⟨r433, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    ⟨0, by rw [hrand]; exact List.cons_ne_nil _ _⟩, h17⟩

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
