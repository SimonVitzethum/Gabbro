module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Machine-A register classification at `p_preempt` (assignment K3-W6): the register, label and
  remaining control fields of an invariant state, and their preservation or update under the
  control shapes the program's instructions produce (`next` of either context, the jump of
  context `2`, the `stop` of context `0`, the two `const`s and the `preempt`, which writes
  register `0` with the label `1 <<< 64`).
-/

/-- In an invariant state, context `0`'s register `0` is `2` exactly at addresses `5`, `6`, `7`. -/
theorem pm_reg_zero {u : CSys} (hu : PmInv u) :
    (u.ctl 0).reg 0 = if (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7 then 2 else 0 := by
  have h := (hu.2.2.2.2.2.2.2.2.2.1 0 0).1
  rw [h]
  by_cases hcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧
      ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)
  · rw [if_pos hcond, if_pos hcond.2.2]
  · have h1 : ¬ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7) := by
      intro hh
      exact hcond ⟨rfl, rfl, hh⟩
    rw [if_neg hcond, if_neg h1]

/-- In an invariant state, context `0`'s label of register `0` is `1 <<< 64` exactly at
    address `8` (just after the preempt), and `0` elsewhere. -/
theorem pm_lab_zero {u : CSys} (hu : PmInv u) :
    (u.ctl 0).lab 0 = if (u.ctl 0).pc = 8 then 1 <<< 64 else 0 := by
  have h := (hu.2.2.2.2.2.2.2.2.2.1 0 0).2.1
  rw [h]
  by_cases hcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧ (u.ctl 0).pc = 8
  · rw [if_pos hcond, if_pos hcond.2.2]
  · have h1 : ¬ (u.ctl 0).pc = 8 := by
      intro hh
      exact hcond ⟨rfl, rfl, hh⟩
    rw [if_neg hcond, if_neg h1]

/-- The register part of the invariant after a `next` step of context `0` from address `2`,
    `3` or `6`: the successor register and label values match the formula at the successor
    address (`3`, `4`, `7`). -/
theorem pmRegs_next0 {u : CSys} (hu : PmInv u)
    (hpcmem : (u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 9) :
    ∀ c r, ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7)
        then 2 else 0) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).rel r = false ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).cap r = noCap ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).msg r = none ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).capLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).taken r = 0 ∧
    ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) c).ctl = [] := by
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
    have holdr := hctlInv 0 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
            ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
            ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7)
          then 2 else 0)
      rw [haj.2.1 r, holdr.1]
      by_cases hr0 : r = 0
      · subst hr0
        rcases hpcmem with h1 | h1 | h1
        · have hnew : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 := by
            rw [hpcnext, h1]
          rw [if_pos ⟨rfl, rfl, Or.inl h1⟩, if_pos ⟨rfl, rfl, Or.inr (Or.inl hnew)⟩]
        · have hnew : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7 := by
            rw [hpcnext, h1]
          rw [if_pos ⟨rfl, rfl, Or.inr (Or.inl h1)⟩, if_pos ⟨rfl, rfl, Or.inr (Or.inr hnew)⟩]
        · have hnew : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 10 := by
            rw [hpcnext, h1]
          rw [if_neg (by intro hh; rcases hh.2.2 with hh | hh | hh <;> omega),
            if_neg (by intro hh; rcases hh.2.2 with hh | hh | hh <;> omega)]
      · have hcond1 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) :=
          fun hh => hr0 hh.2.1
        have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
              ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
              ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7)) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond1, if_neg hcond2]
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [haj.2.2.1 r, holdr.2.1]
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
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).cap r = noCap
      rw [haj.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).ctl = []
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    have hpc0eq : ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc =
        (u.ctl 0).pc + 1 := hpcnext
    have hregnew : ¬ (c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 7)) :=
      fun hh => hc0 hh.1
    have hlabnew : ¬ (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)).next) 0).pc = 8) :=
      fun hh => hc0 hh.1
    refine ⟨?_, ?_, (hctlInv c r).2.2⟩
    · rw [if_neg hregnew]
      have hregold := (hctlInv c r).1
      rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧
        ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) from fun hh => hc0 hh.1)] at hregold
      exact hregold
    · rw [if_neg hlabnew]
      have hlabold := (hctlInv c r).2.1
      rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) from fun hh => hc0 hh.1)] at hlabold
      exact hlabold

/-- The register part after a `next` step of context `2`: context `0` is untouched, so the
    formula at its (unchanged) address still applies, and context `2`'s registers are `0`. -/
theorem pmRegs_next2 {u : CSys} (hu : PmInv u) :
    ∀ c r, ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        (((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 7)
        then 2 else 0) ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).rel r = false ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).cap r = noCap ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).msg r = none ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).capLab r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).msgLab r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).taken r = 0 ∧
    ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
  intro c r
  by_cases hc2 : c = 2
  · subst hc2
    have holdr := hctlInv 2 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).reg r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          (((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
            ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
            ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 7)
          then 2 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0)), haj2.2.1 r]
      have hold1 := holdr.1
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
      exact hold1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).lab r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0)), haj2.2.2.1 r]
      have hold1 := holdr.2.1
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
      exact hold1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).rel r = false
      rw [haj2.2.2.2.1 r]
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).cap r = noCap
      rw [haj2.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).ctl = []
      exact haj2.2.2.2.2.2.2
  · rw [updAtOther _ _ hc2]
    have hcond : (c = 0 ∧ r = 0 ∧
        (((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 5 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 6 ∨
          ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 7)) ↔
        (c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) := by
      rw [hpc0eq]
    have hcondL : (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ((u.ctl 2).atJoin (elaborateText p_preempt)).next) 0).pc = 8) ↔
        (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) := by
      rw [hpc0eq]
    simp only [hcond, hcondL]
    exact hctlInv c r

/-- The register part after the jump of context `2` to address `8`: as for its `next` step. -/
theorem pmRegs_jump2 {u : CSys} (hu : PmInv u) :
    ∀ c r, (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 5 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 6 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 7)
        then 2 else 0) ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).rel r = false ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).cap r = noCap ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).msg r = none ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).capLab r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).msgLab r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).taken r = 0 ∧
    (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj2 := ctl_atJoin_fields (hctlInv 2 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtOther _ _ (show (0 : Ctx) ≠ 2 from by decide)]
  intro c r
  by_cases hc2 : c = 2
  · subst hc2
    have holdr := hctlInv 2 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).reg r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 5 ∨
            (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 6 ∨
            (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 7)
          then 2 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).reg r = 0
      rw [haj2.2.1 r]
      have hold1 := holdr.1
      rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).lab r =
        (if (2 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))]
      show ((u.ctl 2).atJoin (elaborateText p_preempt)).lab r = 0
      rw [haj2.2.2.1 r]
      have hold1 := holdr.2.1
      rwa [if_neg (by intro hh; exact absurd hh.1 (by decide : (2 : Ctx) ≠ 0))] at hold1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).rel r = false
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).cap r = noCap
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }).ctl = []
      exact haj2.2.2.2.2.2.2
  · rw [updAtOther _ _ hc2]
    have hcond : (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 5 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 6 ∨
          (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 7)) ↔
        (c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) := by
      rw [hpc0eq]
    have hcondL : (c = 0 ∧ r = 0 ∧
        (upd u.ctl 2 ({ ((u.ctl 2).atJoin (elaborateText p_preempt)) with pc := 11 }) 0).pc = 8) ↔
        (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) := by
      rw [hpc0eq]
    simp only [hcond, hcondL]
    exact hctlInv c r

/-- The register part after the `stop` of context `0`: its control is unchanged. -/
theorem pmRegs_stop0 {u : CSys} (hu : PmInv u) :
    ∀ c r, (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 5 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 6 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 7)
        then 2 else 0) ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).rel r = false ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).cap r = noCap ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).msg r = none ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).capLab r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).msgLab r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).taken r = 0 ∧
    (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0eq : (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc =
      (u.ctl 0).pc := by
    rw [updAtSelf, haj.1]
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    have holdr := hctlInv 0 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 5 ∨
            (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 6 ∨
            (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 7)
          then 2 else 0)
      rw [hpc0eq, haj.2.1 r]
      exact holdr.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).lab r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8
          then 1 <<< 64 else 0)
      rw [hpc0eq, haj.2.2.1 r]
      exact holdr.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).rel r = false
      rw [haj.2.2.2.1 r]
      exact holdr.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).cap r = noCap
      rw [haj.2.2.2.2.1 r]
      exact holdr.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).msg r = none
      exact holdr.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).capLab r = 0
      exact holdr.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).msgLab r = 0
      exact holdr.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).taken r = 0
      exact holdr.2.2.2.2.2.2.2.1
    · rw [updAtSelf]
      show ((u.ctl 0).atJoin (elaborateText p_preempt)).ctl = []
      exact haj.2.2.2.2.2.2
  · rw [updAtOther _ _ hc0]
    have hcond : (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 5 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 6 ∨
          (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 7)) ↔
        (c = 0 ∧ r = 0 ∧ ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) := by
      rw [hpc0eq]
    have hcondL : (c = 0 ∧ r = 0 ∧
        (upd u.ctl 0 ((u.ctl 0).atJoin (elaborateText p_preempt)) 0).pc = 8) ↔
        (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) := by
      rw [hpc0eq]
    simp only [hcond, hcondL]
    exact hctlInv c r

end Gabbro.Core.Goal.M1
