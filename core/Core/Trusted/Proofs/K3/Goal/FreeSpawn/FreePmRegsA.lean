module

public import Core.Trusted.Proofs.K3.Goal.FreeSpawn.FreePmRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Register classification at `p_preempt` from a free start: context `0`'s register `0` is
  `2` at addresses `5`, `6`, `7` and `0` at addresses `8`, `9`, `10`, its label is the
  phantom `1 <<< 64` at address `8` and `0` elsewhere; every other register value (and
  every handle) is free. The remaining control fields are canonical. Preservation under
  the control shapes the instructions produce: `next` of either context, the jump and stop.
-/

/-- In a free-start invariant state at addresses `5`, `6` or `7`, register `0` of
    context `0` is `2`. -/
theorem pm_reg_two_free {u : CSys} (hu : PmInvFree u)
    (hpc : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7) :
    (u.ctl 0).reg 0 = 2 :=
  (hu.2.2.2.2.2.2.2.2.2.1 0 0).1 ⟨rfl, rfl, hpc⟩

/-- In a free-start invariant state at addresses `8`, `9` or `10`, register `0` of
    context `0` is `0`. -/
theorem pm_reg_zero_free {u : CSys} (hu : PmInvFree u)
    (hpc : (u.ctl 0).pc = 8 ∨ (u.ctl 0).pc = 9 ∨ (u.ctl 0).pc = 10) :
    (u.ctl 0).reg 0 = 0 :=
  (hu.2.2.2.2.2.2.2.2.2.1 0 0).2.1 ⟨rfl, rfl, hpc⟩

/-- In a free-start invariant state, context `0`'s label of register `0` is
    `1 <<< 64` exactly at address `8`, and `0` elsewhere. -/
theorem pm_lab_zero_free {u : CSys} (hu : PmInvFree u) :
    (u.ctl 0).lab 0 = if (u.ctl 0).pc = 8 then 1 <<< 64 else 0 := by
  have h := (hu.2.2.2.2.2.2.2.2.2.1 0 0).2.2.1
  rw [h]
  by_cases h8 : (u.ctl 0).pc = 8
  · rw [if_pos ⟨rfl, rfl, h8⟩, if_pos h8]
  · rw [if_neg (fun hh => h8 hh.2.2), if_neg h8]

/-- The register part of the free invariant after a `next` step of context `0` from
    address `5`, `6` or `9`. -/
theorem pmRegs_next0_free {u : CSys} (hu : PmInvFree u)
    (hpcmem : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 9) :
    ∀ c r, ((c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7) →
      ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).reg r = 2) ∧
    (c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 9 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 10) →
      ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).reg r = 0) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).rel r = false ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).msg r = none ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).capLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).taken r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).ctl = []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpcnext : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc =
      (u.ctl 0).pc + 1 := by
    rw [updAtSelf]
    show ((u.ctl 0).atJoin (elaborateText p_preempt)).pc + 1 = (u.ctl 0).pc + 1
    rw [haj.1]
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2
      rw [haj.2.1 0]
      rcases hpcmem with h1 | h1 | h1
      · exact (hctlInv 0 0).1 ⟨rfl, rfl, Or.inl h1⟩
      · exact (hctlInv 0 0).1 ⟨rfl, rfl, Or.inr (Or.inl h1)⟩
      · exfalso
        rw [hpcnext, h1] at hcond
        rcases hcond.2.2 with h2 | h2 | h2 <;> omega
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0
      rw [haj.2.1 0]
      rcases hpcmem with h1 | h1 | h1
      · exfalso
        rw [hpcnext, h1] at hcond
        rcases hcond.2.2 with h2 | h2 | h2 <;> omega
      · exfalso
        rw [hpcnext, h1] at hcond
        rcases hcond.2.2 with h2 | h2 | h2 <;> omega
      · exact (hctlInv 0 0).2.1 ⟨rfl, rfl, Or.inr (Or.inl h1)⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [haj.2.2.1 r, (hctlInv 0 r).2.2.1]
      by_cases hr0 : r = 0
      · subst hr0
        have hnewne : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc ≠ 8 := by
          rw [hpcnext]
          rcases hpcmem with h1 | h1 | h1 <;> omega
        have holdne : (u.ctl 0).pc ≠ 8 := by
          rcases hpcmem with h1 | h1 | h1 <;> omega
        rw [if_neg (by intro hh; exact holdne hh.2.2), if_neg (by intro hh; exact hnewne hh.2.2)]
      · have hcond1 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) :=
          fun hh => hr0 hh.2.1
        have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond1, if_neg hcond2]
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).rel r = false
      rw [haj.2.2.2.1 r]
      exact (hctlInv 0 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    refine ⟨fun hcond => (hc0 hcond.1).elim, fun hcond => (hc0 hcond.1).elim, ?_,
      (hctlInv c r).2.2.2⟩
    rw [if_neg (fun hh => hc0 hh.1)]
    have hlabold := (hctlInv c r).2.2.1
    rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) from fun hh => hc0 hh.1)] at hlabold
    exact hlabold

/-- The register part of the free invariant after a `next` step of context `2`:
    context `0` is untouched. -/
theorem pmRegs_next2_free {u : CSys} (hu : PmInvFree u) :
    ∀ c r, ((c = 0 ∧ r = 0 ∧
        (((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 7) →
      ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).reg r = 2) ∧
    (c = 0 ∧ r = 0 ∧
        (((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 9 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 10) →
      ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).reg r = 0) ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).rel r = false ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).msg r = none ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).capLab r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).taken r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).ctl = []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
  intro c r
  by_cases hc2 : c = 2
  · subst hc2
    refine ⟨fun hcond => absurd hcond.1 (by decide : (2 : Ctx) ≠ 0),
      fun hcond => absurd hcond.1 (by decide : (2 : Ctx) ≠ 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).lab r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0)), haj2.2.2.1 r]
      have hold1 := (hctlInv 2 r).2.2.1
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
      exact hold1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).rel r = false
      rw [haj2.2.2.2.1 r]
      exact (hctlInv 2 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj2.2.2.2.2.2.2
  · rw [updAtOther _ _ hc2]
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, (hctlInv c r).2.2.2⟩
    · exact (hctlInv c r).1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · exact (hctlInv c r).2.1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · rw [hpc0eq]
      exact (hctlInv c r).2.2.1

/-- The register part of the free invariant after the jump of context `2`. -/
theorem pmRegs_jump2_free {u : CSys} (hu : PmInvFree u) :
    ∀ c r, ((c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 5 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 6 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 7) →
      (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).reg r = 2) ∧
    (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 9 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 10) →
      (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).reg r = 0) ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).rel r = false ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).msg r = none ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).capLab r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).msgLab r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).taken r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).ctl = []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt))
      with pc := 11 }) 0).pc = (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
  intro c r
  by_cases hc2 : c = 2
  · subst hc2
    refine ⟨fun hcond => absurd hcond.1 (by decide : (2 : Ctx) ≠ 0),
      fun hcond => absurd hcond.1 (by decide : (2 : Ctx) ≠ 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).lab r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).lab r = 0
      rw [haj2.2.2.1 r]
      have hold1 := (hctlInv 2 r).2.2.1
      rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).rel r = false
      exact (hctlInv 2 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 2 r).2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj2.2.2.2.2.2.2
  · rw [updAtOther _ _ hc2]
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, (hctlInv c r).2.2.2⟩
    · exact (hctlInv c r).1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · exact (hctlInv c r).2.1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · rw [hpc0eq]
      exact (hctlInv c r).2.2.1

/-- The register part of the free invariant after the `stop` of context `0`. -/
theorem pmRegs_stop0_free {u : CSys} (hu : PmInvFree u) :
    ∀ c r, ((c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 5 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 6 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 7) →
      (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).reg r = 2) ∧
    (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 9 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 10) →
      (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).reg r = 0) ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).rel r = false ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).msg r = none ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).capLab r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).msgLab r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).taken r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).ctl = []) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtSelf, haj.1]
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2
      rw [haj.2.1 0]
      exact (hctlInv 0 0).1 ⟨rfl, rfl, by rw [← hpc0eq]; exact hcond.2.2⟩
    · obtain ⟨-, hr0, -⟩ := hcond
      subst hr0
      rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 0
      rw [haj.2.1 0]
      exact (hctlInv 0 0).2.1 ⟨rfl, rfl, by rw [← hpc0eq]; exact hcond.2.2⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [hpc0eq, haj.2.2.1 r]
      exact (hctlInv 0 r).2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).rel r = false
      rw [haj.2.2.2.1 r]
      exact (hctlInv 0 r).2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact (hctlInv 0 r).2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    refine ⟨fun hcond => ?_, fun hcond => ?_, ?_, (hctlInv c r).2.2.2⟩
    · exact (hctlInv c r).1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · exact (hctlInv c r).2.1 ⟨hcond.1, hcond.2.1, by rw [← hpc0eq]; exact hcond.2.2⟩
    · rw [hpc0eq]
      exact (hctlInv c r).2.2.1

end Gabbro.Core.Goal.M1
