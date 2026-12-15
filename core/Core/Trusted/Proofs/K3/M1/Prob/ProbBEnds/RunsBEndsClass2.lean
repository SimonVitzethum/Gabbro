module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.RunsBEndsClass

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The tick and touch transfers of the invariant of `p_ends` (assignment K3-W8,
  continuation r4): ticking a pending instruction keeps its phase, and touching it
  lands in the idle phase after it (the loop jump's touch lands at the loop head).
-/

/-- Ticking a pending instruction of a `p_ends` thread keeps the invariant in the
    same phase. -/
theorem endsInvX_ticked {x : Execution} {t : TCtl} {p : Pending} (ht : endsInvX x t)
    (hown : t.owed = some p) :
    endsInvX x { t with owed := some { p with ticked := true } } := by
  obtain ⟨pc, reg, cap, msg, lab, capLab, msgLab, ctl, rel, owed⟩ := t
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  refine ⟨fun r => hcap r, fun r => hcapLab r, fun r => hrel r,
    fun r hr => hmsg r hr, hregout, hlink, ?_⟩
  rcases hph with (⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, hinsq, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc⟩ |
    ⟨q, ho, hinsq, hpc, hreg, hmsg1⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, hinsq, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, hinsq, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, hinsq, hpc, hreg, hmsg1, hbad⟩)
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
    apply Or.inr
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hregpay, hmsg1, hbad⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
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
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1, hbad⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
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
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1, hbad⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · have hqp : q = p := Option.some.inj (ho.symm.trans hown)
    subst hqp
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
    apply Or.inl
    exact ⟨{ q with ticked := true }, rfl, hinsq, hpc, hreg, hmsg1, hbad⟩

/-- Touching a pending instruction of a `p_ends` thread keeps the invariant, in the
    idle phase after the instruction. -/
theorem endsInvX_unticked {x : Execution} {t : TCtl} {p : Pending} (ht : endsInvX x t)
    (hown : t.owed = some p) :
    endsInvX x { t with owed := none } := by
  obtain ⟨pc, reg, cap, msg, lab, capLab, msgLab, ctl, rel, owed⟩ := t
  obtain ⟨hcap, hcapLab, hrel, hmsg, hregout, hlink, hph⟩ := ht
  refine ⟨fun r => hcap r, fun r => hcapLab r, fun r => hrel r,
    fun r hr => hmsg r hr, hregout, hlink, ?_⟩
  rcases hph with (⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hmsg1⟩ |
    ⟨ho, hpc⟩ | ⟨q, ho, -, hpc, hreg, hregpay, hmsg1, hbad⟩ |
    ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, hreg, hmsg1⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, hreg, hmsg1, hbad⟩ | ⟨ho, hpc⟩ |
    ⟨q, ho, -, hpc, hreg, hmsg1, hbad⟩)
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1, hbad⟩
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
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1⟩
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
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1, hbad⟩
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
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1, hbad⟩
  · exact (Option.some_ne_none p (hown.symm.trans ho)).elim
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    exact ⟨rfl, hpc, hreg, hmsg1, hbad⟩

end Gabbro.Core.Goal.M1.ProbB
