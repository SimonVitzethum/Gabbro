module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.Code

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The declarations and catalogue rows of the five family programs, in the shape the `p0`
  facts (`p0_decl`, `p0_rowsOf`) take: every field at its default except the one header line
  each program adds. The rows are `[7, 3]` (reliable compute, reliable), `[7]` for `p_fault`
  (its fault envelope drops row `3`), and `[5, 15, 7, 3]` for `p_blind` (its blind host
  contract adds the data-independence rows).
-/

/-- The answers to question `0` of `p_secret`, and only those, carry label `1` (text form). -/
theorem pSecret_labelOfText : ∀ q, labelOfText p_secret q = if q = 0 then 1 else 0 := by
  intro q
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, labelOfText, pSecret_text.1, pSecretD, m1RowDecls_eq, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  · have hnot : ¬ ((0 : Nat) = q) := by omega
    simp only [hq, ↓reduceIte, labelOfText, pSecret_text.1, pSecretD, m1RowDecls_eq,
      List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_nil, hnot, ↓reduceIte]

/-- The declared answer labels of `p_secret`: question `0` at `1`, every other at `0`. -/
theorem pSecret_qlabelIf : ∀ q, (Decl.ofText p_secret).qlabel q = if q = 0 then 1 else 0 := by
  intro q
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte]
    exact pSecret_decl.1
  · have h0 : (0 : Nat) ≠ q := by omega
    simp only [hq, ↓reduceIte]
    exact pSecret_decl.2 q hq

/-- The declarations of `p_det`: every field at its default except `deterministic`. -/
theorem pDet_declF1 : (∀ c, (Decl.ofText p_det).outside c = false) ∧
    (∀ c, (Decl.ofText p_det).clearance c = 0) ∧ (∀ d, (Decl.ofText p_det).level d = 0) ∧
    (∀ q, (Decl.ofText p_det).qlabel q = 0) ∧ (Decl.ofText p_det).deterministic = true ∧
    (Decl.ofText p_det).faults = none ∧ (∀ q, (Decl.ofText p_det).random q = []) ∧
    (Decl.ofText p_det).ends = [] ∧ (∀ c, (Decl.ofText p_det).terminates c = false) ∧
    (∀ c, (Decl.ofText p_det).expected c = none) ∧ (∀ q, (Decl.ofText p_det).privacy q = none) ∧
    (∀ q, (Decl.ofText p_det).guess q = none) ∧ (∀ ch, (Decl.ofText p_det).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_det).session ch = none) ∧ (∀ c, (Decl.ofText p_det).reach c = none) ∧
    (∀ d, (Decl.ofText p_det).share d = none) ∧
    (∀ d, (Decl.ofText p_det).budget d = none) ∧ (∀ d, (Decl.ofText p_det).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_det).holdLimit l = none) ∧ (Decl.ofText p_det).constDuration = none ∧
    (∀ w, (Decl.ofText p_det).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_det).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_det).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_det).device c = false) ∧ durableOfText p_det = none ∧
    (∀ c, domainsOfText p_det c = 0) ∧ (∀ q, labelOfText p_det q = 0) := by
  have hdl : declLines p_det = pDetD := pDet_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pDetD,
      m1RowDecls_eq, List.cons_append, List.nil_append, List.any_append, List.all_append, List.filterMap_append, List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The declarations of `p_fault`: every field at its default except `faults`. -/
theorem pFault_declF1 : (∀ c, (Decl.ofText p_fault).outside c = false) ∧
    (∀ c, (Decl.ofText p_fault).clearance c = 0) ∧ (∀ d, (Decl.ofText p_fault).level d = 0) ∧
    (∀ q, (Decl.ofText p_fault).qlabel q = 0) ∧ (Decl.ofText p_fault).deterministic = false ∧
    (Decl.ofText p_fault).faults = some (1, none) ∧ (∀ q, (Decl.ofText p_fault).random q = []) ∧
    (Decl.ofText p_fault).ends = [] ∧ (∀ c, (Decl.ofText p_fault).terminates c = false) ∧
    (∀ c, (Decl.ofText p_fault).expected c = none) ∧
    (∀ q, (Decl.ofText p_fault).privacy q = none) ∧ (∀ q, (Decl.ofText p_fault).guess q = none) ∧
    (∀ ch, (Decl.ofText p_fault).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_fault).session ch = none) ∧
    (∀ c, (Decl.ofText p_fault).reach c = none) ∧ (∀ d, (Decl.ofText p_fault).share d = none) ∧
    (∀ d, (Decl.ofText p_fault).budget d = none) ∧ (∀ d, (Decl.ofText p_fault).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_fault).holdLimit l = none) ∧
    (Decl.ofText p_fault).constDuration = none ∧
    (∀ w, (Decl.ofText p_fault).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_fault).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_fault).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_fault).device c = false) ∧ durableOfText p_fault = none ∧
    (∀ c, domainsOfText p_fault c = 0) ∧ (∀ q, labelOfText p_fault q = 0) := by
  have hdl : declLines p_fault = pFaultD := pFault_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pFaultD,
      m1RowDecls_eq, List.cons_append, List.nil_append, List.any_append, List.all_append, List.filterMap_append, List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The declarations of `p_share`: every field at its default except `share`. -/
theorem pShare_declF1 : (∀ c, (Decl.ofText p_share).outside c = false) ∧
    (∀ c, (Decl.ofText p_share).clearance c = 0) ∧ (∀ d, (Decl.ofText p_share).level d = 0) ∧
    (∀ q, (Decl.ofText p_share).qlabel q = 0) ∧ (Decl.ofText p_share).deterministic = false ∧
    (Decl.ofText p_share).faults = none ∧ (∀ q, (Decl.ofText p_share).random q = []) ∧
    (Decl.ofText p_share).ends = [] ∧ (∀ c, (Decl.ofText p_share).terminates c = false) ∧
    (∀ c, (Decl.ofText p_share).expected c = none) ∧
    (∀ q, (Decl.ofText p_share).privacy q = none) ∧ (∀ q, (Decl.ofText p_share).guess q = none) ∧
    (∀ ch, (Decl.ofText p_share).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_share).session ch = none) ∧
    (∀ c, (Decl.ofText p_share).reach c = none) ∧
    ((Decl.ofText p_share).share 0 = some 3 ∧
      ∀ d, d ≠ 0 → (Decl.ofText p_share).share d = none) ∧
    (∀ d, (Decl.ofText p_share).budget d = none) ∧ (∀ d, (Decl.ofText p_share).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_share).holdLimit l = none) ∧
    (Decl.ofText p_share).constDuration = none ∧
    (∀ w, (Decl.ofText p_share).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_share).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_share).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_share).device c = false) ∧ durableOfText p_share = none ∧
    (∀ c, domainsOfText p_share c = 0) ∧ (∀ q, labelOfText p_share q = 0) := by
  have hdl : declLines p_share = pShareD := pShare_text.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pShare_decl, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pShareD,
      m1RowDecls_eq, List.cons_append, List.nil_append, List.any_append, List.all_append, List.filterMap_append, List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The declarations of `p_secret`: every field at its default except the answer labels. -/
theorem pSecret_declF1 : (∀ c, (Decl.ofText p_secret).outside c = false) ∧
    (∀ c, (Decl.ofText p_secret).clearance c = 0) ∧ (∀ d, (Decl.ofText p_secret).level d = 0) ∧
    (∀ q, (Decl.ofText p_secret).qlabel q = if q = 0 then 1 else 0) ∧
    (Decl.ofText p_secret).deterministic = false ∧
    (Decl.ofText p_secret).faults = none ∧ (∀ q, (Decl.ofText p_secret).random q = []) ∧
    (Decl.ofText p_secret).ends = [] ∧ (∀ c, (Decl.ofText p_secret).terminates c = false) ∧
    (∀ c, (Decl.ofText p_secret).expected c = none) ∧
    (∀ q, (Decl.ofText p_secret).privacy q = none) ∧ (∀ q, (Decl.ofText p_secret).guess q = none) ∧
    (∀ ch, (Decl.ofText p_secret).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_secret).session ch = none) ∧
    (∀ c, (Decl.ofText p_secret).reach c = none) ∧ (∀ d, (Decl.ofText p_secret).share d = none) ∧
    (∀ d, (Decl.ofText p_secret).budget d = none) ∧ (∀ d, (Decl.ofText p_secret).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_secret).holdLimit l = none) ∧
    (Decl.ofText p_secret).constDuration = none ∧
    (∀ w, (Decl.ofText p_secret).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_secret).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_secret).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_secret).device c = false) ∧ durableOfText p_secret = none ∧
    (∀ c, domainsOfText p_secret c = 0) ∧
    (∀ q, labelOfText p_secret q = if q = 0 then 1 else 0) := by
  have hdl : declLines p_secret = pSecretD := pSecret_text.1
  refine ⟨?_, ?_, ?_, pSecret_qlabelIf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pSecret_labelOfText⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pSecretD,
      m1RowDecls_eq, List.cons_append, List.nil_append, List.any_append, List.all_append, List.filterMap_append, List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The declarations of `p_blind`: every field at its default except the domain level. -/
theorem pBlind_declF1 : (∀ c, (Decl.ofText p_blind).outside c = false) ∧
    (∀ c, (Decl.ofText p_blind).clearance c = 0) ∧
    ((Decl.ofText p_blind).level 0 = 1 ∧ ∀ d, d ≠ 0 → (Decl.ofText p_blind).level d = 0) ∧
    (∀ q, (Decl.ofText p_blind).qlabel q = 0) ∧ (Decl.ofText p_blind).deterministic = false ∧
    (Decl.ofText p_blind).faults = none ∧ (∀ q, (Decl.ofText p_blind).random q = []) ∧
    (Decl.ofText p_blind).ends = [] ∧ (∀ c, (Decl.ofText p_blind).terminates c = false) ∧
    (∀ c, (Decl.ofText p_blind).expected c = none) ∧
    (∀ q, (Decl.ofText p_blind).privacy q = none) ∧ (∀ q, (Decl.ofText p_blind).guess q = none) ∧
    (∀ ch, (Decl.ofText p_blind).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p_blind).session ch = none) ∧
    (∀ c, (Decl.ofText p_blind).reach c = none) ∧ (∀ d, (Decl.ofText p_blind).share d = none) ∧
    (∀ d, (Decl.ofText p_blind).budget d = none) ∧ (∀ d, (Decl.ofText p_blind).memLimit d = none) ∧
    (∀ l, (Decl.ofText p_blind).holdLimit l = none) ∧
    (Decl.ofText p_blind).constDuration = none ∧
    (∀ w, (Decl.ofText p_blind).recover w = true) ∧
    (∀ c ch, (Decl.ofText p_blind).release c ch = false) ∧
    (∀ d e, (Decl.ofText p_blind).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p_blind).device c = false) ∧ durableOfText p_blind = none ∧
    (∀ c, domainsOfText p_blind c = 0) ∧ (∀ q, labelOfText p_blind q = 0) := by
  have hdl : declLines p_blind = pBlindD := pBlind_text.1
  refine ⟨?_, ?_, pBlind_decl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, pBlindD,
      m1RowDecls_eq, List.cons_append, List.nil_append, List.any_append, List.all_append, List.filterMap_append, List.foldl_cons, List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil,
      List.filterMap_cons, List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true,
      ite_false] <;>
    first
      | exact True.intro
      | rfl
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

end Gabbro.Core.Goal.M1.FamB
