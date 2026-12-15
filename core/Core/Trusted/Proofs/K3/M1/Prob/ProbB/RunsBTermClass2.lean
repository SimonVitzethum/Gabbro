module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbB.RunsBTermClass

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The touch transfer of the invariant of `p_term` (assignment K3-W8), split out of
  `RunsBTermClass.lean` for file size.
-/


/-- Touching a pending instruction of a `p_term` thread keeps the invariant, in the
    idle phase after the instruction. -/
theorem termInv_unticked {t : TCtl} {p : Pending} (ht : termInv t)
    (hown : t.owed = some p) :
    termInv { t with owed := none } := by
  obtain ⟨pc, reg, cap, msg, lab, capLab, msgLab, ctl, rel, owed⟩ := t
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hreg4, hph⟩ := ht
  refine ⟨fun r => hcap r, fun r => hcapLab r, fun r => hrel r,
    fun r hr => hmsg r hr, hregout, hreg4, ?_⟩
  rcases hph with (⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr3, hr4, hr5, hr2, hr6, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr2, hr3, hr4, hr5, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hr6ne, hr3lt, hr6eq2, hr4, hr5, hr2, hmsg1⟩ |
    ⟨q, ho, -, hpc, hr6z, hr3z, hr4, hr5, hr2, hmsg1⟩ | ⟨ho, hpc⟩)
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · refine Or.inr ?_; refine Or.inr ?_
    exact Or.inl ⟨rfl, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_; refine Or.inr ?_
    exact Or.inl ⟨rfl, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3, hr4, hr2, hr5, hr6, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc,
      show reg 3 < 10 from by have h0 : reg 3 = 0 := hr3; omega, hr4, hr5, hr2,
      Or.inl hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr2, hr3, hr4, hr5, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr6, hr3, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨rfl, hpc, hr3lt, hr4, hr5, hr2, hmsg1⟩
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact ⟨rfl, hpc, hr6z, hr3z, hr4, hr5, hr2, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim

end Gabbro.Core.Goal.M1.ProbB
