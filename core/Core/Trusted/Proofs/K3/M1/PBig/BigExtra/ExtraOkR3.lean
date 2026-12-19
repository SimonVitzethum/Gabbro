module

public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraOkR1
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.ExtraOkR2
public import Core.Trusted.Proofs.K3.M1.PBig.BigExtra.InvRStep2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The residual extra hypothesis of `p_big` over reachable states,
  assembled: an act step's reference step by the act classification of
  `ExtraOkR1.lean`, its tick and touch trivially, and outside, transient
  and noise steps trivially (no handle is used and the extra predicate is
  `True` on those kinds).
-/

/-- The residual extra hypothesis of `p_big` over reachable states. -/
theorem pBigExtraOkR_proof {M : CodeModel} (hM : M.elaborate = elaborateText)
    {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hpw : (∃ k, h.pageWords = 2 ^ k) ∧ h.pageWords ≤ 512) :
    PBigExtraOkR (M := M) h := by
  intro u e v hu hstep st hst
  obtain ⟨-, -, hform⟩ := cstep_pBigInvR hM hc hf hpw hu hstep
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    have hc0 := pBig_ctx_eq_zero hu.inv hstarted
    subst hc0
    rename_i iS rS lS
    cases rS with
    | none =>
      simp only [CEv.emit, Option.toList_none, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact ⟨True.intro, pBigExtraCap_none rfl⟩
      · exact ⟨True.intro, pBigExtraCap_none rfl⟩
    | some st0 =>
      have hf0 : ∀ st', some st0 = some st' → PBigForm u.ref st' := by
        intro st' hr'
        apply hform
        simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
          List.append_assoc, List.mem_cons, List.not_mem_nil, or_false]
        left
        injection hr' with hr'
        exact hr'.symm
      simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append,
        List.append_assoc, List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · exact pBigExtraR_act hM hu hinstr hexec hf0 st0 rfl
      · exact ⟨True.intro, pBigExtraCap_none rfl⟩
      · exact ⟨True.intro, pBigExtraCap_none rfl⟩
  | env houtStep =>
    rcases outsideStep_pBig_class hf hu.inv.started hu.inv.devPending houtStep with
      (⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩)
    · simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      exact ⟨True.intro, pBigExtraCap_none rfl⟩
    · simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      exact ⟨True.intro, pBigExtraCap_none rfl⟩
    · simp only [CEv.emit, List.mem_singleton] at hst
      subst hst
      exact ⟨True.intro, pBigExtraCap_none rfl⟩
  | spec hfin hout hstarted hended hpcEq hwin htrans =>
    simp only [CEv.emit, List.mem_singleton] at hst
    subst hst
    exact ⟨True.intro, pBigExtraCap_none rfl⟩
  | noise htouches =>
    simp only [CEv.emit, List.mem_singleton] at hst
    subst hst
    exact ⟨True.intro, pBigExtraCap_none rfl⟩
  | glitch hfin hcpu hout hstarted hended =>
    rw [hc] at hcpu
    cases hcpu

end Gabbro.Core.Goal.M1
