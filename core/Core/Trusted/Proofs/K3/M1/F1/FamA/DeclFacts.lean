module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.Facts

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The declaration fields of the five F1 programs (assignment K3-W1a): each field is the
  fold the transport computes over the program's header, from `M1/DeclOf.lean`.
-/

/-- The declaration facts of `p_det`. -/
theorem pDet_declFacts : F1DeclFacts (Decl.ofText p_det) (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_det, decl_outside_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro q
    simp only [p_det, decl_qlabel_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro ch
    simp only [p_det, decl_protocol_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro c
    simp only [p_det, decl_reach_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro d
    simp only [p_det, decl_budget_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro d
    simp only [p_det, decl_memLimit_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro l
    simp only [p_det, decl_holdLimit_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro w
    simp only [p_det, decl_recover_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · simp only [p_det, decl_constDuration_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro q
    simp only [p_det, decl_random_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · simp only [p_det, decl_ends_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro c
    simp only [p_det, decl_terminates_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro c
    simp only [p_det, decl_expected_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro q
    simp only [p_det, decl_privacy_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro q
    simp only [p_det, decl_guess_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro d
    simp only [p_det, decl_level_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro c
    simp only [p_det, decl_clearance_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl
  · intro c ch
    simp only [p_det, decl_release_printTextOf pDet_declPrintable pDet_textOk pDet_ne]
    simp only [pDetD]
    rfl

/-- The declaration facts of `p_fault`. -/
theorem pFault_declFacts : F1DeclFacts (Decl.ofText p_fault) (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_fault, decl_outside_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro q
    simp only [p_fault, decl_qlabel_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro ch
    simp only [p_fault, decl_protocol_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro c
    simp only [p_fault, decl_reach_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro d
    simp only [p_fault, decl_budget_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro d
    simp only [p_fault, decl_memLimit_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro l
    simp only [p_fault, decl_holdLimit_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro w
    simp only [p_fault, decl_recover_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · simp only [p_fault, decl_constDuration_printTextOf pFault_declPrintable pFault_textOk
      pFault_ne]
    simp only [pFaultD]
    rfl
  · intro q
    simp only [p_fault, decl_random_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · simp only [p_fault, decl_ends_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro c
    simp only [p_fault, decl_terminates_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro c
    simp only [p_fault, decl_expected_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro q
    simp only [p_fault, decl_privacy_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro q
    simp only [p_fault, decl_guess_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro d
    simp only [p_fault, decl_level_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro c
    simp only [p_fault, decl_clearance_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl
  · intro c ch
    simp only [p_fault, decl_release_printTextOf pFault_declPrintable pFault_textOk pFault_ne]
    simp only [pFaultD]
    rfl

/-- The declaration facts of `p_share`. -/
theorem pShare_declFacts : F1DeclFacts (Decl.ofText p_share) (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_share, decl_outside_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro q
    simp only [p_share, decl_qlabel_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro ch
    simp only [p_share, decl_protocol_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro c
    simp only [p_share, decl_reach_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro d
    simp only [p_share, decl_budget_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro d
    simp only [p_share, decl_memLimit_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro l
    simp only [p_share, decl_holdLimit_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro w
    simp only [p_share, decl_recover_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · simp only [p_share, decl_constDuration_printTextOf pShare_declPrintable pShare_textOk
      pShare_ne]
    simp only [pShareD]
    rfl
  · intro q
    simp only [p_share, decl_random_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · simp only [p_share, decl_ends_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro c
    simp only [p_share, decl_terminates_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro c
    simp only [p_share, decl_expected_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro q
    simp only [p_share, decl_privacy_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro q
    simp only [p_share, decl_guess_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro d
    simp only [p_share, decl_level_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro c
    simp only [p_share, decl_clearance_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl
  · intro c ch
    simp only [p_share, decl_release_printTextOf pShare_declPrintable pShare_textOk pShare_ne]
    simp only [pShareD]
    rfl

/-- The declaration facts of `p_secret`. -/
theorem pSecret_declFacts :
    F1DeclFacts (Decl.ofText p_secret) (fun q => if q = 0 then 1 else 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_secret, decl_outside_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro q
    by_cases hq : q = 0
    · subst hq
      simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
        pSecret_ne]
      simp only [pSecretD]
      rfl
    · have hnot : ¬ ((0 : Nat) = q) := by omega
      simp only [p_secret, decl_qlabel_printTextOf pSecret_declPrintable pSecret_textOk
        pSecret_ne]
      simp only [pSecretD, List.foldl_cons, List.foldl_nil, hnot, ite_false, if_neg hq]
  · intro ch
    simp only [p_secret, decl_protocol_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro c
    simp only [p_secret, decl_reach_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro d
    simp only [p_secret, decl_budget_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro d
    simp only [p_secret, decl_memLimit_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro l
    simp only [p_secret, decl_holdLimit_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro w
    simp only [p_secret, decl_recover_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · simp only [p_secret, decl_constDuration_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro q
    simp only [p_secret, decl_random_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · simp only [p_secret, decl_ends_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro c
    simp only [p_secret, decl_terminates_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro c
    simp only [p_secret, decl_expected_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro q
    simp only [p_secret, decl_privacy_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro q
    simp only [p_secret, decl_guess_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro d
    simp only [p_secret, decl_level_printTextOf pSecret_declPrintable pSecret_textOk pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro c
    simp only [p_secret, decl_clearance_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl
  · intro c ch
    simp only [p_secret, decl_release_printTextOf pSecret_declPrintable pSecret_textOk
      pSecret_ne]
    simp only [pSecretD]
    rfl

/-- The declaration facts of `p_blind`. -/
theorem pBlind_declFacts :
    F1DeclFacts (Decl.ofText p_blind) (fun _ => 0) (fun d => if d = 0 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    simp only [p_blind, decl_outside_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro q
    simp only [p_blind, decl_qlabel_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro ch
    simp only [p_blind, decl_protocol_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro c
    simp only [p_blind, decl_reach_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro d
    simp only [p_blind, decl_budget_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro d
    simp only [p_blind, decl_memLimit_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro l
    simp only [p_blind, decl_holdLimit_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro w
    simp only [p_blind, decl_recover_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · simp only [p_blind, decl_constDuration_printTextOf pBlind_declPrintable pBlind_textOk
      pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro q
    simp only [p_blind, decl_random_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · simp only [p_blind, decl_ends_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro c
    simp only [p_blind, decl_terminates_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro c
    simp only [p_blind, decl_expected_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro q
    simp only [p_blind, decl_privacy_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro q
    simp only [p_blind, decl_guess_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro d
    by_cases hd : d = 0
    · subst hd
      simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
      simp only [pBlindD]
      rfl
    · have hnot : ¬ ((0 : Nat) = d) := fun hh => hd hh.symm
      simp only [p_blind, decl_level_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
      simp only [pBlindD, List.foldl_cons, List.foldl_nil, hnot, ite_false, if_neg hd]
  · intro c
    simp only [p_blind, decl_clearance_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl
  · intro c ch
    simp only [p_blind, decl_release_printTextOf pBlind_declPrintable pBlind_textOk pBlind_ne]
    simp only [pBlindD]
    rfl


end Gabbro.Core.Goal.M1.FamA
