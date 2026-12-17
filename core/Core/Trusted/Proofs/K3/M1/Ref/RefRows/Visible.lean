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
    by rw [hrows]; exact List.not_mem_nil 7⟩

/-- A text with a declared random question but without row `17` is refused: `r433`
    declares question `0` random, selects rows `7` and `3` only, and is refused. -/
theorem visible_row17_refuted :
    ∃ p, ¬ M1.accepts p ∧ (∃ q, (M1.decl p).random q ≠ []) ∧ 17 ∉ rowsOfText p := by
  have hnotmem : r433 ∉ L := by
    intro h
    have hd := congrArg declLines h
    rw [r433_text.1] at hd
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [p0_declLines] at hd; cases hd
    · rw [pDet_text.1] at hd; cases hd
    · rw [pFault_text.1] at hd; cases hd
    · rw [pShare_text.1] at hd; cases hd
    · rw [pSecret_text.1] at hd; cases hd
    · rw [pBlind_text.1] at hd; cases hd
    · rw [pInout_text.1] at hd; cases hd
    · rw [pMem_text.1] at hd; cases hd
    · rw [pBig_text.1] at hd; cases hd
    · rw [pSpawnJoin_text.1] at hd; cases hd
    · rw [pPreempt_text.1] at hd; cases hd
    · rw [pSessA_text.1] at hd; cases hd
    · rw [pSessB_text.1] at hd; cases hd
    · rw [Session2.pSessC_text.1] at hd; cases hd
    · rw [pEnds_text.1] at hd; cases hd
    · rw [pTerm_text.1] at hd; cases hd
    · rw [pPriv_text.1] at hd; cases hd
    · rw [pGuess_text.1] at hd; cases hd
    · rw [pOut_text.1] at hd; cases hd
  have hacc : M1.accepts r433 = false := m1_accepts_false_of_not_mem hnotmem
  have hrand : (M1.decl r433).random 0 = [1, 1] := by
    show (Decl.ofText (printTextOf r433D r433S)).random 0 = [1, 1]
    rw [decl_random_printTextOf r433_declPrintable r433_textOk r433_ne]
    simp only [r433D, List.foldl_cons, List.foldl_nil]
    rfl
  exact ⟨r433, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    ⟨0, by rw [hrand]; exact List.cons_ne_nil _ _⟩,
    by rw [r433_text.2.1]; intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> omega⟩

/-- A hardware choice without row `17` breaks a probabilistic leg: the `NV:292`
    kind-`0` refuter over B, at hardware whose `freshRandom` field is unset. -/
theorem visible_prob_refuted :
    ∃ p h, h.freshRandom = false ∧ (∃ q, (M1.decl p).random q ≠ []) ∧
      ¬ ProbGuaranteesB (M1.execsB p h) (M1.decl p) h.outsideTouches h.wall h.isolated
        h.freshRandom 0 (M1.initDom p) := by
  have hacc : M1.accepts r290e = false := m1_premises_erfuellbar.2.2.2.2.2.1
  obtain ⟨p, h, -, -, -, -, -, hfresh, hrand, hnot⟩ :=
    k3m1_nv292_k0 (M := M1) m1_elaborate_pin hacc
  exact ⟨p, h, hfresh, ⟨0, by rw [hrand]; exact List.cons_ne_nil _ _⟩, hnot⟩

end Gabbro.Core.Goal.M1.RefRows
