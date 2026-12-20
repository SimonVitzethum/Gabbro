module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivHist2Step

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-- History facts at `p_priv` under the privacy adversary: the invariant, the
    address and ended flag by the acting count, the newest answers by the
    view-receive counts, the form of the choices, and the asks made. -/
theorem priv_hist_facts {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false)
    {a : Nat} (ha : a < 2 ^ 64) {h : List Choice}
    (hr : Reached (Decl.ofText p_priv) (M.init p_priv) (privAdv hw (M.init p_priv) a) h) :
    InvPriv (lastState (M.init p_priv) h) ∧
    ((((lastState (M.init p_priv) h).ctl 0).pc = pPrivD.length + actsCount 0 h ∧
        (lastState (M.init p_priv) h).ref.ended 0 = false) ∨
      (((lastState (M.init p_priv) h).ctl 0).pc = pPrivD.length + 25 ∧
        (lastState (M.init p_priv) h).ref.ended 0 = true ∧ actsCount 0 h = 26)) ∧
    (∀ q, newestReceived (lastState (M.init p_priv) h).ref 0 q = none ↔
      recvEvCount (Decl.ofText p_priv) 0 q h = 0) ∧
    (∀ ch ∈ h, (∀ c1 r vv dd cell w rd, ch.1 = some (.act c1 r vv dd cell w rd) →
        ∀ c2 m, r ≠ some (.recv c2 m)) ∧
      (∀ c2 m, ch.1 = some (.env (.recv c2 m)) → c2 = 0)) ∧
    (pPrivD.length + 4 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 0 h) ∧
    (pPrivD.length + 7 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 1 h) ∧
    (pPrivD.length + 10 ≤ ((lastState (M.init p_priv) h).ctl 0).pc → 1 ≤ asksBy 0 2 h) := by
  induction hr with
  | nil =>
    have hpc0 : ((M.init p_priv).ctl 0).pc = pPrivD.length := priv_pc_init hE
    have hpc0' : ((lastState (M.init p_priv) ([] : List Choice)).ctl 0).pc = pPrivD.length := hpc0
    have hinit : M.init p_priv =
        codeInit (elaborateText p_priv) (fun _ => 0) none := by
      simp only [CodeModel.init, CodeModel.initDom, priv_code_eq hE, pPriv_text.2.2.2.2]
      have hdom : domainsOfText p_priv = fun _ => 0 := by
        funext c
        simp only [p_priv, domainsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
        simp only [pPrivD]
        rfl
      rw [hdom]
    have hend0 : (M.init p_priv).ref.ended 0 = false := by
      rw [hinit]
      exact codeInit_ended_gen
    have hnew0 : ∀ q, newestReceived (M.init p_priv).ref 0 q = none := by
      intro q
      rw [hinit]
      exact newestReceived_codeInit_gen
    refine ⟨invPriv_init hE, Or.inl ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [lastState_nil_gen]; simp only [actsCount, List.filter_nil, List.length_nil]
      omega
    · rw [lastState_nil_gen]
      exact hend0
    · intro q
      rw [lastState_nil_gen]; simp only [recvEvCount, List.map_nil, List.filter_nil, List.length_nil]
      exact ⟨fun _ => True.intro, fun _ => hnew0 q⟩
    · intro ch hch
      cases hch
    · intro hle
      omega
    · intro hle
      omega
    · intro hle
      omega
  | @step h0 d hd hr0 ih =>
    obtain ⟨hinv, hpcEnd, hnewest, hform, hask0, hask1, hask2⟩ := ih
    exact priv_hist_facts_step hE hf hc ha hinv hpcEnd hnewest hform hask0 hask1 hask2 hd

end Gabbro.Core.Goal.M1
