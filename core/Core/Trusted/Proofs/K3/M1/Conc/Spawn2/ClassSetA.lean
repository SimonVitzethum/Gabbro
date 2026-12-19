module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The `set`-then-`next` register update, the outside-step classification and the crash
  successor at `p_preempt` (assignment K3-W6).
-/

/-- An outside step at `p_preempt` is a receive for context `0` or `2`, a crash, a
    write-back, or a drain. -/
theorem pm_outside_class {h : Hw} (hf : h.faults = false) {u : CSys} (hu : PmInv u) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_preempt) h h.confined h.faults h.crashes u.ref r) :
    (∃ c m, r = .recv c m ∧ (c = 0 ∨ c = 2) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
    (∃ l, r = .writeBack l) ∨ ∃ l, r = .drainDev l := by
  have hout : ∀ c, (Decl.ofText p_preempt).outside c = false := pPreempt_declAt.1
  have hq : ∀ q, (Decl.ofText p_preempt).qlabel q = 0 := pPreempt_declAt.2.1
  cases r <;> simp only [OutsideStep, hout, hf, Bool.false_eq_true, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · exact pm_ctx_started hu hOut.1
    · have hl := hOut.2.1
      rw [hq] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

/-- The register part after a `set`-then-`next` step of context `0` writing value `v` with
    label `l` into register `0`, from address `pcold` to `pcnew`: the successor formula applies
    when the written value and label match the formula at `pcnew` and the old formula at
    `pcold` gives `0` for registers other than `0`. This is the common shape of the two
    `const`s (values `2` and `0`, label the control label `0`) and of the `preempt` (value the
    number of held handles of context `2`, here `0`, label `1 <<< 64`). -/
theorem pmRegs_set_next {u : CSys} (hu : PmInv u) {v l : Nat}
    (hpcnew : (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next.pc =
      (u.ctl 0).pc + 1)
    (hregv : (if ((u.ctl 0).pc + 1) = 5 ∨ ((u.ctl 0).pc + 1) = 6 ∨ ((u.ctl 0).pc + 1) = 7
        then 2 else 0) = v % 2 ^ 64)
    (hlabv : (if ((u.ctl 0).pc + 1) = 8 then 1 <<< 64 else 0) = l) :
    ∀ c r, ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).reg r =
      (if c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 5 ∨
          ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 6 ∨
          ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 7)
        then 2 else 0) ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).lab r =
      (if c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 8
        then 1 <<< 64 else 0) ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).rel r = false ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).cap r = noCap ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).msg r = none ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).capLab r = 0 ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).msgLab r = 0 ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).taken r = 0 ∧
    ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) c).ctl = [] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hctlInv, -⟩ := hu
  have haj := ctl_atJoin_fields (hctlInv 0 0).2.2.2.2.2.2.2.2 (elaborateText p_preempt)
  have hpc0new : ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc =
      (u.ctl 0).pc + 1 := by
    rw [updAtSelf]
    exact hpcnew
  intro c r
  by_cases hc0 : c = 0
  · subst hc0
    have holdr := hctlInv 0 r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).reg r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          (((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 5 ∨
            ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 6 ∨
            ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 7)
          then 2 else 0)
      by_cases hr0 : r = 0
      · subst hr0
        rw [hpc0new]
        show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 (v % 2 ^ 64) 0 = _
        rw [updAtSelf]
        by_cases hnewcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧
            (((u.ctl 0).pc + 1) = 5 ∨ ((u.ctl 0).pc + 1) = 6 ∨ ((u.ctl 0).pc + 1) = 7)
        · rw [if_pos hnewcond.2.2] at hregv
          rw [if_pos hnewcond]
          exact hregv.symm
        · rw [if_neg hnewcond]
          have hnv : ¬ (((u.ctl 0).pc + 1) = 5 ∨ ((u.ctl 0).pc + 1) = 6 ∨
              ((u.ctl 0).pc + 1) = 7) := fun hh => hnewcond ⟨rfl, rfl, hh⟩
          rw [if_neg hnv] at hregv
          exact hregv.symm
      · have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            (((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 5 ∨
              ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 6 ∨
              ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 7)) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond2]
        show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).reg 0 (v % 2 ^ 64) r = 0
        rw [updAtOther _ _ hr0, haj.2.1 r]
        have hold0 := holdr.1
        have hcond' : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond'] at hold0
        exact hold0
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).lab r =
        (if (0 : Ctx) = 0 ∧ r = 0 ∧
          ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 8
          then 1 <<< 64 else 0)
      by_cases hr0 : r = 0
      · subst hr0
        rw [hpc0new]
        show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 l 0 = _
        rw [updAtSelf]
        by_cases hnewcond : (0 : Ctx) = 0 ∧ (0 : Reg) = 0 ∧ ((u.ctl 0).pc + 1) = 8
        · rw [if_pos hnewcond.2.2] at hlabv
          rw [if_pos hnewcond]
          exact hlabv.symm
        · rw [if_neg hnewcond]
          have hnv : ¬ ((u.ctl 0).pc + 1) = 8 := fun hh => hnewcond ⟨rfl, rfl, hh⟩
          rw [if_neg hnv] at hlabv
          exact hlabv.symm
      · have hcond2 : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧
            ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 8) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond2]
        show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).lab 0 l r = 0
        rw [updAtOther _ _ hr0, haj.2.2.1 r]
        have hold0 := holdr.2.1
        have hcond' : ¬ ((0 : Ctx) = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) :=
          fun hh => hr0 hh.2.1
        rw [if_neg hcond'] at hold0
        exact hold0
    · rw [updAtSelf]
      show (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).rel r = false
      show upd ((u.ctl 0).atJoin (elaborateText p_preempt)).rel 0 false r = false
      by_cases hr0 : r = 0
      · subst hr0
        rw [updAtSelf]
      · rw [updAtOther _ _ hr0]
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
    have hcond : ¬ (c = 0 ∧ r = 0 ∧
        (((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 5 ∨
          ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 6 ∨
          ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 7)) :=
      fun hh => hc0 hh.1
    have hcondL : ¬ (c = 0 ∧ r = 0 ∧
        ((upd u.ctl 0 (((u.ctl 0).atJoin (elaborateText p_preempt)).set 0 v l).next) 0).pc = 8) :=
      fun hh => hc0 hh.1
    refine ⟨?_, ?_, (hctlInv c r).2.2⟩
    · rw [if_neg hcond]
      have hregold := (hctlInv c r).1
      rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧
        ((u.ctl 0).pc = 5 ∨ (u.ctl 0).pc = 6 ∨ (u.ctl 0).pc = 7)) from fun hh => hc0 hh.1)] at hregold
      exact hregold
    · rw [if_neg hcondL]
      have hlabold := (hctlInv c r).2.1
      rw [if_neg (show ¬ (c = 0 ∧ r = 0 ∧ (u.ctl 0).pc = 8) from fun hh => hc0 hh.1)] at hlabold
      exact hlabold

/-- The invariant after a crash: the reference state restarts and every control is at its entry. -/
theorem pmInv_after_crash {u : CSys} (hu : PmInv u) :
    PmInv (⟨Step.apply u.ref .crash, Ctl.init (elaborateText p_preempt), u.uarch,
      u.timeline⟩ : CSys) := by
  refine ⟨pmRefInv_crash hu.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Or.inl ?_
    show (Ctl.init (elaborateText p_preempt) 0).pc = 4
    simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
  · intro _
    show decide ((2 : Ctx) = 0) = false
    rfl
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
      simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h <;> omega
  · intro _
    rfl
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
      simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega
  · exact Or.inl rfl
  · refine Or.inl ?_
    show (Ctl.init (elaborateText p_preempt) 2).pc = 11
    simp only [Ctl.init, pPreempt_entry_all, ↓reduceIte]
  · intro c hc
    show (Ctl.init (elaborateText p_preempt) c).pc = 4
    simp only [Ctl.init, pPreempt_entry_all, hc.2, ↓reduceIte]
  · intro c r
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · show (0 : Nat) = if c = 0 ∧ r = 0 ∧ ((Ctl.init (elaborateText p_preempt) 0).pc = 5 ∨
          (Ctl.init (elaborateText p_preempt) 0).pc = 6 ∨ (Ctl.init (elaborateText p_preempt) 0).pc = 7)
        then 2 else 0
      by_cases hcond : c = 0 ∧ r = 0 ∧ ((Ctl.init (elaborateText p_preempt) 0).pc = 5 ∨
          (Ctl.init (elaborateText p_preempt) 0).pc = 6 ∨ (Ctl.init (elaborateText p_preempt) 0).pc = 7)
      · exfalso
        have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
          simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
        rw [hpc0] at hcond
        rcases hcond.2.2 with hh | hh | hh <;> omega
      · rw [if_neg hcond]
    · show (0 : Nat) = if c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_preempt) 0).pc = 8
        then 1 <<< 64 else 0
      by_cases hcond : c = 0 ∧ r = 0 ∧ (Ctl.init (elaborateText p_preempt) 0).pc = 8
      · exfalso
        have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
          simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
        rw [hpc0] at hcond
        omega
      · rw [if_neg hcond]
  · intro h
    exfalso
    have hpc0 : (Ctl.init (elaborateText p_preempt) 0).pc = 4 := by
      simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
    rw [hpc0] at h
    rcases h with h | h | h | h <;> omega

/-- The preempt of the context named by a register holding `2` keeps the reference
    invariant. -/
theorem pmRefInv_preempt_gen {s : State} (hs : PMRefInv s) {t : Nat} (ht : t = 2) :
    PMRefInv (Step.apply s (.preempt 0 t shp)) := by
  subst ht
  exact pmRefInv_preempt hs

end Gabbro.Core.Goal.M1
