module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The privacy adversary at `p_priv` answers each ask once and is blind: at
  view-equal reached histories the address, the started and ended flags and
  the due receive agree, by the history facts of `PrivHist2.lean`.
-/

/-- The privacy adversary at `p_priv` lets each random answer arrive once
    per ask. -/
theorem privAdv_once {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) :
    Adversary.OncePerAskF true (M.decl p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) := by
  show Adversary.OncePerAskF true (Decl.ofText p_priv) (M.init p_priv)
    (schedAdv (elaborateText p_priv) hw (M.init p_priv) 0 (recvAtPriv a))
  apply schedAdv_once_gen
  intro h hr m hm hrq
  obtain ⟨-, -, hb3, hb4, -, hb6, hb7⟩ := priv_hist_facts hE hf hc ha hr
  obtain (⟨hpc, hnew, rfl⟩ | ⟨hpc, hnew, rfl⟩ | ⟨hpc, hnew, rfl⟩) := recvAtPriv_eq_some hm
  · have hr0 : (Decl.ofText p_priv).random (privMsg 0 a).qid = [] := pPriv_decl.2.2.2
    rw [hr0] at hrq
    exact absurd rfl hrq
  · have hrec : recvsBy 0 (privMsg 1 0).qid h = 0 := by
      rw [(recvsBy_eq_recvEvCount hb4).1]
      exact (hb3 1).mp hnew
    have hask : 1 ≤ asksBy 0 (privMsg 1 0).qid h := hb6 (by omega)
    rw [hrec]
    omega
  · have hrec : recvsBy 0 (privMsg 2 0).qid h = 0 := by
      rw [(recvsBy_eq_recvEvCount hb4).1]
      exact (hb3 2).mp hnew
    have hask : 1 ≤ asksBy 0 (privMsg 2 0).qid h := hb7 (by omega)
    rw [hrec]
    omega

/-- The view determines the address, the started and ended flags and the due
    receive at reached histories of the privacy adversary at `p_priv`. -/
theorem privAdv_det {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {ℓ : Nat} :
    ∀ h h', ReachedF true (Decl.ofText p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) h →
      ReachedF true (Decl.ofText p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) h' →
      advView (Decl.ofText p_priv) hw h = advView (Decl.ofText p_priv) hw h' →
      enabledChanges (elaborateText p_priv) (Decl.ofText p_priv) hw (M.init p_priv) ℓ h =
        enabledChanges (elaborateText p_priv) (Decl.ofText p_priv) hw (M.init p_priv) ℓ h' →
      ((lastState (M.init p_priv) h).ctl 0).pc =
          ((lastState (M.init p_priv) h').ctl 0).pc ∧
        (lastState (M.init p_priv) h).ref.started 0 =
          (lastState (M.init p_priv) h').ref.started 0 ∧
        (lastState (M.init p_priv) h).ref.ended 0 =
          (lastState (M.init p_priv) h').ref.ended 0 ∧
        recvAtPriv a (lastState (M.init p_priv) h) =
          recvAtPriv a (lastState (M.init p_priv) h') := by
  intro h h' hr hr' hview _
  obtain ⟨hb1, hb2, hb3, -, -, -, -⟩ := priv_hist_facts hE hf hc ha hr
  obtain ⟨hb1', hb2', hb3', -, -, -, -⟩ := priv_hist_facts hE hf hc ha hr'
  have hmap : h.map (viewOf (Decl.ofText p_priv)) =
      h'.map (viewOf (Decl.ofText p_priv)) := congrArg Prod.fst hview
  have hacts : actsCount 0 h = actsCount 0 h' := by
    rw [actsCount_eq_filter_view, actsCount_eq_filter_view, hmap]
  have hrecEq : ∀ q, recvEvCount (Decl.ofText p_priv) 0 q h =
      recvEvCount (Decl.ofText p_priv) 0 q h' := by
    intro q
    simp only [recvEvCount, hmap]
  have hpc29 : ((lastState (M.init p_priv) h).ctl 0).pc ≤ 35 := priv_pc_le_29 hb1
  have hpc29' : ((lastState (M.init p_priv) h').ctl 0).pc ≤ 35 := priv_pc_le_29 hb1'
  have hpcEq : ((lastState (M.init p_priv) h).ctl 0).pc =
      ((lastState (M.init p_priv) h').ctl 0).pc := by
    rcases hb2 with ⟨hpc, -⟩ | ⟨hpc, -, hact⟩ <;> rcases hb2' with ⟨hpc', -⟩ | ⟨hpc', -, hact'⟩
    · omega
    · omega
    · omega
    · rw [hpc, hpc']
  have hendEq : (lastState (M.init p_priv) h).ref.ended 0 =
      (lastState (M.init p_priv) h').ref.ended 0 := by
    rcases hb2 with ⟨hpc, hend⟩ | ⟨hpc, hend, hact⟩ <;>
      rcases hb2' with ⟨hpc', hend'⟩ | ⟨hpc', hend', hact'⟩
    · rw [hend, hend']
    · omega
    · omega
    · rw [hend, hend']
  refine ⟨hpcEq, ?_, hendEq, ?_⟩
  · rw [priv_started0 hb1, priv_started0 hb1']
  · have hn0 : (newestReceived (lastState (M.init p_priv) h).ref 0 0 = none) ↔
        (newestReceived (lastState (M.init p_priv) h').ref 0 0 = none) := by
      rw [hb3 0, hb3' 0, hrecEq 0]
    have hn1 : (newestReceived (lastState (M.init p_priv) h).ref 0 1 = none) ↔
        (newestReceived (lastState (M.init p_priv) h').ref 0 1 = none) := by
      rw [hb3 1, hb3' 1, hrecEq 1]
    have hn2 : (newestReceived (lastState (M.init p_priv) h).ref 0 2 = none) ↔
        (newestReceived (lastState (M.init p_priv) h').ref 0 2 = none) := by
      rw [hb3 2, hb3' 2, hrecEq 2]
    simp only [recvAtPriv, hpcEq, hn0, hn1, hn2]

/-- The privacy adversary at `p_priv` is blind. -/
theorem privAdv_blind {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {ℓ : Nat} :
    Adversary.BlindF true (M.code p_priv) (M.decl p_priv) hw (M.init p_priv) ℓ
      (privAdv hw (M.init p_priv) a) := by
  rw [priv_code_eq hE]
  show Adversary.BlindF true (elaborateText p_priv) (Decl.ofText p_priv) hw (M.init p_priv) ℓ
    (schedAdv (elaborateText p_priv) hw (M.init p_priv) 0 (recvAtPriv a))
  exact schedAdv_blind_of_det (privAdv_det hE hf hc ha)

end Gabbro.Core.Goal.M1
