module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreeSjRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Register classification at `p_spawnjoin` from a free start: the canonical register part of
  `SjInv` with the number/handle values freed except context `0`'s register `0` after the
  opening `const` (the only register the text reads, after writing it). The label, message
  and taken parts are the canonical ones.
-/

/-- In a free-start invariant state past address `4`, context `0`'s register `0` is `1`. -/
theorem sj_reg_one_free {u : CSys} (hu : SjInvFree u) (hpc : (u.ctl 0).pc ≠ 4) :
    (u.ctl 0).reg 0 = 1 :=
  (hu.2.2.2.2.2.2.2 0 0).1 ⟨rfl, rfl, hpc⟩

/-- The register part of the free invariant after a `next` step of context `0` from an
    address other than `4`. -/
theorem sjRegs_next_free {u : CSys} (hu : SjInvFree u) (hold : (u.ctl 0).pc ≠ 4) :
    ∀ c r, (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) 0).pc ≠ 4 →
      ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).reg r = 1) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).lab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).rel r = false ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).msg r = none ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).capLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).taken r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).next) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun hcond => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1
      rw [haj.2.1 0]
      exact (hctlInv 0 0).1 ⟨rfl, rfl, hold⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj.2.2.1 r]
      exact (hctlInv 0 r).2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj.2.2.2.1 r]
      exact (hctlInv 0 r).2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    exact ⟨fun hcond => (hc0 hcond.1).elim, (hctlInv c r).2⟩

/-- The register part of the free invariant after a jump of context `0` to an other address. -/
theorem sjRegs_jump_free {u : CSys} (hu : SjInvFree u) {t : Nat} (ht : t ≠ 4)
    (hold : (u.ctl 0).pc ≠ 4) :
    ∀ c r, (c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) 0).pc ≠ 4 →
      (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).reg r = 1) ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).lab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).rel r = false ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).msg r = none ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).capLab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).msgLab r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).taken r = 0 ∧
    (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin)) with pc := t }) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpcnew : (upd u.ctl 0 ({ ((u.ctl 0).atJoin (elaborateText p_spawnjoin))
      with pc := t }) 0).pc ≠ 4 := by
    rw [updAtSelf]
    exact ht
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun hcond => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 = 1
      rw [haj.2.1 0]
      exact (hctlInv 0 0).1 ⟨rfl, rfl, hold⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj.2.2.1 r]
      exact (hctlInv 0 r).2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj.2.2.2.1 r]
      exact (hctlInv 0 r).2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    exact ⟨fun hcond => (hc0 hcond.1).elim, (hctlInv c r).2⟩

/-- The register part of the free invariant after context `1`'s stop. -/
theorem sjRegs_stop_free {u : CSys} (hu : SjInvFree u) :
    ∀ c r, (c = 0 ∧ r = 0 ∧
        (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc ≠ 4 →
      (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).reg r = 1) ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).lab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).rel r = false ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).msg r = none ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).capLab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).msgLab r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).taken r = 0 ∧
    (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctlInv⟩ := hu
  have haj1 := ctl_atJoin_fields (hctlInv 1 0).2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hpc0eq : (upd u.ctl 1 ((u.ctl 1).atJoin (elaborateText p_spawnjoin)) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 1 from Nat.zero_ne_one)]
  intro c r
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨fun hcond => (Nat.one_ne_zero hcond.1).elim, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).lab r = 0
      rw [haj1.2.2.1 r]
      exact (hctlInv 1 r).2.1
    · rw [updAtSelf]
      show ((u.ctl 1).atJoin (elaborateText p_spawnjoin)).rel r = false
      rw [haj1.2.2.2.1 r]
      exact (hctlInv 1 r).2.2.1
    · rw [updAtSelf]
      exact (hctlInv 1 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 1 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 1 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 1 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj1.2.2.2.2.2.2
  · rw [updAtOther _ _ hc1]
    refine ⟨fun hcond => ?_, (hctlInv c r).2⟩
    apply (hctlInv c r).1
    refine ⟨hcond.1, hcond.2.1, ?_⟩
    rw [← hpc0eq]
    exact hcond.2.2

/-- The register part of the free invariant after the opening `const` of context `0`:
    register `0` becomes `1`; the previous free values of the other registers persist. -/
theorem sjRegs_const_free {u : CSys} (hu : SjInvFree u) (hpc : (u.ctl 0).pc = 4) :
    ∀ c r, (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0
          (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
            ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) 0).pc ≠ 4 →
      ((upd u.ctl 0
        (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).reg r = 1) ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).lab r = 0 ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).rel r = false ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).msg r = none ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).capLab r = 0 ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).taken r = 0 ∧
    ((upd u.ctl 0
      (((u.ctl 0).atJoin (elaborateText p_spawnjoin)).set 0 1
        ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab).next) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, hctlInv⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2 (elaborateText p_spawnjoin)
  have hctlLabA : ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab = 0 := by
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hmod1 : 1 % 2 ^ 64 = 1 := by omega
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun hcond => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).reg 0 (1 % 2 ^ 64) 0 = 1
      rw [updAtSelf, hmod1]
    · rw [updAtSelf]
      show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).lab 0
          ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).ctlLab r = 0
      by_cases hr0 : r = 0
      · subst hr0
        rw [updAtSelf, hctlLabA]
      · rw [updAtOther _ _ hr0, haj.2.2.1 r]
        exact (hctlInv 0 r).2.1
    · rw [updAtSelf]
      show upd ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).rel 0 false r = false
      by_cases hr0 : r = 0
      · subst hr0
        rw [updAtSelf]
      · rw [updAtOther _ _ hr0, haj.2.2.2.1 r]
        exact (hctlInv 0 r).2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    exact ⟨fun hcond => (hc0 hcond.1).elim, (hctlInv c r).2⟩

end Gabbro.Core.Goal.M1
