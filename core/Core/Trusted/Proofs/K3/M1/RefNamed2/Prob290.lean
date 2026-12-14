module

public import Core.Trusted.Proofs.K3.M1.RefNamed2.Prob290Inv
public import Core.Trusted.Proofs.Code.ProbRefutable
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Against the probabilistic guarantees over A (NV:290, kinds `0` and `1`): the loop texts
  with an `ends` bound (probability at most `1/2` of not having ended after `10` acts)
  or a `terminates` bound can never progress, so the waiting adversary keeps the
  probability of not having ended at one.
-/

/-- Rows `7` and `3` hold of the catalogue hardware, and the blind host matches. -/
theorem rowsHold_r290 {M : CodeModel} {t : String} {h : Hw}
    (hrows : M.rowsOf t = [7, 3]) (hos : osOfText t = 0)
    (hplat : h.PlatformOk)
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15] : List Nat), (catalogue i).holds h)
    (hblind : h.blindHost = false) : M.rowsHold t h := by
  refine ⟨?_, hplat, ?_⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hholds 7 (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 3 List.mem_cons_self
  · rw [hos]
    exact hblind

/-- NV:290, kind `0`: a refused well-formed text with an `ends` bound only, breaking
    the probabilistic guarantees over A. -/
theorem k3m1_nv290_k0 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290e = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 0 ∧
      ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0 := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ := refHwExists
  have hrows : M.rowsHold r290e h0 :=
    rowsHold_r290 (r290e_rowsOf hE) (r290e_os (M := M)) hplat hholds hblindH
  have ht : ∀ c, (M.decl r290e).terminates c = false := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).terminates c = false
    rw [decl_terminates_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
  have hx : ∀ c, (M.decl r290e).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290eD r290S)).expected c = none
    rw [decl_expected_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
  have hpv : ∀ q, (M.decl r290e).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
  have hg : ∀ q, (M.decl r290e).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290eD r290S)).guess q = none
    rw [decl_guess_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
  have hends : (M.decl r290e).ends = [(0, 10, 1, 2)] := by
    show (Decl.ofText (printTextOf r290eD r290S)).ends = [(0, 10, 1, 2)]
    rw [decl_ends_printTextOf r290e_declPrintable r290_textOk r290e_ne]
    simp only [r290eD, List.foldl_cons, List.foldl_nil]
  have honly : ProbOnly (M.decl r290e) 0 :=
    ⟨fun hk => (hk rfl).elim, fun _ => ht, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hnotprog : ¬ ProgressEnabled (M.code r290e) (M.decl r290e) h0 (M.init r290e) 0 :=
    notProgressEnabled_r290 (r290e_code hE) r290e_outside rfl (r290e_entry hE)
  refine ⟨r290e, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290e_wellFormed, hrows, honly, ?_⟩
  intro hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨hendsB, -⟩ := hpos (waitAdversary (M.init r290e))
    (waitAdversary_valid _ _ _ _) (waitAdversary_once _ _)
  have hb := hendsB 0 10 1 2 (by rw [hends]; exact List.mem_singleton_self _) 0
  have hp : probOf (M.decl r290e) (M.init r290e) (waitAdversary (M.init r290e))
      (fun h => StepsWithoutEnd (M.code r290e) (M.decl r290e) h0 (M.init r290e) 0 10
        (beforeHw h)) 0 = 1 := by
    show (if StepsWithoutEnd (M.code r290e) (M.decl r290e) h0 (M.init r290e) 0 10 []
      then (1 : ℚ) else 0) = 1
    rw [if_pos ⟨Or.inr (Or.inr hnotprog), fun _ hh => absurd hh List.not_mem_nil⟩]
  rw [hp] at hb
  norm_num at hb

/-- NV:290, kind `1`: a refused well-formed text with a `terminates` bound only, breaking
    the probabilistic guarantees over A. -/
theorem k3m1_nv290_k1 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r290t = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) 1 ∧
      ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0 := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, -, -, -, -, hholds⟩ := refHwExists
  have hrows : M.rowsHold r290t h0 :=
    rowsHold_r290 (r290t_rowsOf hE) (r290t_os (M := M)) hplat hholds hblindH
  have hends : (M.decl r290t).ends = [] := by
    show (Decl.ofText (printTextOf r290tD r290S)).ends = []
    rw [decl_ends_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.foldl_cons, List.foldl_nil]
  have ht : (M.decl r290t).terminates 0 = true := by
    show (Decl.ofText (printTextOf r290tD r290S)).terminates 0 = true
    rw [decl_terminates_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.foldl_cons, List.foldl_nil]
  have hx : ∀ c, (M.decl r290t).expected c = none := by
    intro c
    show (Decl.ofText (printTextOf r290tD r290S)).expected c = none
    rw [decl_expected_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.foldl_cons, List.foldl_nil]
  have hpv : ∀ q, (M.decl r290t).privacy q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).privacy q = none
    rw [decl_privacy_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.foldl_cons, List.foldl_nil]
  have hg : ∀ q, (M.decl r290t).guess q = none := by
    intro q
    show (Decl.ofText (printTextOf r290tD r290S)).guess q = none
    rw [decl_guess_printTextOf r290t_declPrintable r290_textOk r290t_ne]
    simp only [r290tD, List.foldl_cons, List.foldl_nil]
  have honly : ProbOnly (M.decl r290t) 1 :=
    ⟨fun _ => hends, fun hk => (hk rfl).elim, fun _ => hx, fun _ => hpv, fun _ => hg⟩
  have hnotprog : ¬ ProgressEnabled (M.code r290t) (M.decl r290t) h0 (M.init r290t) 0 :=
    notProgressEnabled_r290 (r290t_code hE) r290t_outside rfl (r290t_entry hE)
  refine ⟨r290t, h0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r290t_wellFormed, hrows, honly, ?_⟩
  intro hPG
  obtain ⟨-, hpos⟩ := hPG
  obtain ⟨-, htermB, -⟩ := hpos (waitAdversary (M.init r290t))
    (waitAdversary_valid _ _ _ _) (waitAdversary_once _ _)
  obtain ⟨n, hn⟩ := htermB 0 ht (1 / 2) (by norm_num)
  have hb := hn 0
  have hp : probOf (M.decl r290t) (M.init r290t) (waitAdversary (M.init r290t))
      (fun h => StepsWithoutEnd (M.code r290t) (M.decl r290t) h0 (M.init r290t) 0 n
        (beforeHw h)) 0 = 1 := by
    show (if StepsWithoutEnd (M.code r290t) (M.decl r290t) h0 (M.init r290t) 0 n []
      then (1 : ℚ) else 0) = 1
    rw [if_pos ⟨Or.inr (Or.inr hnotprog), fun _ hh => absurd hh List.not_mem_nil⟩]
  rw [hp] at hb
  norm_num at hb

end Gabbro.Core.Goal.M1.RefNamed
