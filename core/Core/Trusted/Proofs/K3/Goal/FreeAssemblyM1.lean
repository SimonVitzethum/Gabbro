module

public import Core.Trusted.Proofs.K3.Goal.FreeSessA
public import Core.Trusted.Proofs.K3.Goal.FreeMem.FreeMemGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.FreeSessC.FreeSessCGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.GuessGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.Ac.EndsGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.Ac.TermGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutRaceB
public import Core.Trusted.Proofs.K3.Goal.FreeGuaranteesA
public import Core.Trusted.Proofs.K3.Goal.FreeF1GuaranteesA
public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreeSjMainA
public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmMainA
public import Core.Trusted.Proofs.K3.M1.Model.Model

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free-start A guarantees conjunct of `GabbroGoal` for `M1`, assembled over the
  texts whose free-start classification is proved: `p0` (by transfer from the `M0`
  free-start theorem, the code and declaration of `p0` being the same under both
  models), the five F1 texts, `p_inout`, `p_mem`, `p_spawnjoin`, `p_preempt`,
  `p_sessA`, `p_sessB` and `p_out`. The remaining text of `L` is not discharged here:
  `p_big`'s A guarantees are conditional on facts not yet discharged. The dispatch
  is per text, so a further text is discharged by extending
  `freeDoneTexts` and adding one dispatch case.
-/

/-- The texts of `L` whose free-start A guarantees are proved in this branch, in the
    order of `L`. -/
def freeDoneTexts : List String :=
  [p0, p_det, p_fault, p_share, p_secret, p_blind, p_inout, p_mem, p_spawnjoin, p_preempt,
    p_sessA, p_sessB, Session2.p_sessC, p_priv, p_guess, p_ends, p_term, p_out]

/-- The free-start A guarantees conjunct at a text of `freeDoneTexts`. -/
theorem k3m1_aGuaranteesFree_of_mem_done :
    ∀ p ∈ freeDoneTexts, ∀ h, M1.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M1.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M1.code p) ctl →
    ∀ {es u}, ReachesBy (M1.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M1.AGuaranteesFrom p h s es := by
  intro p hp h hrows hf hc s ctl hs hdom hdurr hctl es u hr
  have hE : M1.elaborate = elaborateText := rfl
  have hEf : ∀ q, M1.elaborate q = elaborateText q := fun _ => rfl
  simp only [freeDoneTexts, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact k3_aGuaranteesFree p0 h m0_accepts_p0 hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact FamA.k3m1_p_det_aGuaranteesFree hEf hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact FamA.k3m1_p_fault_aGuaranteesFree hEf hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact FamA.k3m1_p_share_aGuaranteesFree hEf hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact FamA.k3m1_p_secret_aGuaranteesFree hEf hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact FamA.k3m1_p_blind_aGuaranteesFree hEf hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Inout.k3m1_inout_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Inout.k3m1_mem_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact k3m1_spawnjoin_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact k3m1_preempt_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Session.k3m1_sessA_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Session.k3m1_sessB_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Session2.k3m1_sessC_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Ac.k3m1_priv_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Ac.k3m1_guess_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Ac.k3m1_ends_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Ac.k3m1_term_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr
  · exact Ac.k3m1_out_aGuaranteesFree hE h hrows hf hc s ctl hs hdom hdurr hctl hr

/-- Every text of `L` outside `freeDoneTexts`, named: the cases the assembled conjunct
    still needs. -/
def freeOpenTexts : List String :=
  [p_big]

/-- `L` is the disjoint union of the discharged and the open texts. -/
theorem freeDone_union_open : ∀ p ∈ L, p ∈ freeDoneTexts ∨ p ∈ freeOpenTexts := by
  intro p hp
  simp only [L, freeDoneTexts, freeOpenTexts, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false] at hp ⊢
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr rfl
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))
end Gabbro.Core.Goal.M1
